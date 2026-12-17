# -*- coding: utf-8 -*-
"""
종가 수급 스캐너 (내 컴퓨터에서만 도는 개인용 프로그램)

설치   pip install -U "finance-datareader>=0.9.208"
실행   python scanner.py            -> 브라우저에서 http://127.0.0.1:8787
점검   python scanner.py --check    -> 데이터가 정상으로 들어오는지 확인
체험   python scanner.py --demo     -> 가상 종목으로 화면만 보기
웹앱   python scanner.py --export site -> 설치 없이 여는 웹페이지 파일 만들기 (GitHub Pages 용)
휴대폰 python scanner.py --lan      -> 같은 와이파이의 휴대폰에서도 접속

신호 조건은 아래 DEFAULTS 와 evaluate() 에 모두 있습니다. 마음대로 고쳐 쓰세요.
투자 추천이 아니며, 신호가 수익을 보장하지 않습니다.
"""
import argparse, datetime as dt, ipaddress, json, os, random, re, socket, sys, threading, time
import urllib.parse, webbrowser
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = os.path.dirname(os.path.abspath(__file__))
KST = dt.timezone(dt.timedelta(hours=9))

DEFAULTS = {
    "min_pass": 6,        # 7개 조건 중 몇 개 이상이면 신호로 볼지
    "vol_ratio": 1.5,     # 거래량: 직전 20일 평균의 몇 배 이상
    "min_value": 100,     # 거래대금: 최소 억원 (이 조건은 항상 필수)
    "tp1": 10, "tp2": 20, # 1차/2차 익절 %
    "stop": 5,            # 손절 %
    "hold": 10,           # 최대 보유 거래일
    "cost": 0.25,         # 왕복 거래비용 % (세금+수수료+미끄러짐, 가정값)
}
LIMITS = {"min_pass": (1, 7), "vol_ratio": (0.1, 20), "min_value": (0, 100000), "tp1": (1, 100),
          "tp2": (1, 200), "stop": (1, 50), "hold": (1, 60), "cost": (0, 5)}
N_KOSPI, N_KOSDAQ = 300, 250   # 시가총액 상위 몇 종목을 볼지
BARS, FLOW_DAYS = 600, 200     # 저장할 일봉 수 / 수급 일수
WARMUP = 25                    # 지표 계산에 필요한 최소 일수
CHECKS = ["거래량", "거래대금", "기관", "외국인", "OBV", "CVD", "+가격"]
FUND = ["현재가", "등락률", "시가총액", "매출액", "영업이익", "당기순이익", "ROE", "PER", "PBR"]


def now():
    return dt.datetime.now(KST)


# ───────────────────────── 데이터 수집 ─────────────────────────
def load_source():
    """FinanceDataReader 를 불러오고, 모든 요청에 시간제한·재시도·속도제한을 건다."""
    try:
        import requests
        from FinanceDataReader.naver import snap
        snap.investors, snap.marcap, snap.stock_price_day
    except (ImportError, AttributeError):
        raise RuntimeError('필요한 패키지가 없거나 오래됐습니다. 설치: pip install -U "finance-datareader>=0.9.208"')
    if not getattr(requests.Session, "_scanner", False):
        orig, gate, last = requests.Session.request, threading.Lock(), [0.0]

        def request(self, method, url, **kw):
            if kw.get("timeout") is None:
                kw["timeout"] = 15
            for attempt in range(3):
                with gate:                      # 초당 약 12회로 제한 (데이터 제공처 배려)
                    wait = last[0] + 0.08 - time.time()
                    if wait > 0:
                        time.sleep(wait)
                    last[0] = time.time()
                try:
                    r = orig(self, method, url, **kw)
                    if r.status_code not in (429, 500, 502, 503, 504) or attempt == 2:
                        return r
                except (requests.ConnectionError, requests.Timeout):
                    if attempt == 2:
                        raise
                time.sleep(1.5 * (attempt + 1))
        requests.Session.request, requests.Session._scanner = request, True
    return snap


def num(x):
    try:
        x = float(x)
        return x if x == x and abs(x) != float("inf") else None
    except (TypeError, ValueError):
        return None


ETF = re.compile(r"^(KODEX|TIGER|RISE|ACE|SOL|PLUS|HANARO|KOSEF|KIWOOM|KBSTAR|ARIRANG|TIMEFOLIO|TIME|KoAct|WON|1Q|BNK|"
                 r"FOCUS|히어로즈|마이티|파워|TREX|에셋플러스) |ETN|스팩")


def fetch_listing(snap):
    """시가총액 상위 종목과 현재 시세·재무 요약. 우선주·스팩·ETF 는 뺀다."""
    out = {}
    for market, limit in (("KOSPI", N_KOSPI), ("KOSDAQ", N_KOSDAQ)):
        n = 0
        for r in snap.marcap(market, verbose=0).to_dict("records"):
            code, name = str(r["종목코드"]), str(r["종목명"])
            if n >= limit:
                break
            if not re.fullmatch(r"[0-9A-Z]{6}", code) or code[-1] != "0" or ETF.search(name):
                continue
            s = {"code": code, "name": name, "market": market}
            s.update({k: num(r.get(k)) for k in FUND})
            s["live"] = [num(r.get(k)) for k in ("시가", "고가", "저가", "현재가", "거래량")]
            out[code] = s
            n += 1
    if len(out) < 50:
        raise RuntimeError("종목 목록을 제대로 받지 못했습니다. --check 로 점검해 주세요.")
    return out


def clean_bar(d, o, h, l, c, v):
    c = c or 0
    if not o or not h or not l:         # 거래정지일은 시/고/저가가 0으로 온다
        o = h = l = c
    return [d, o, h, l, c, v or 0]


def fetch_bars(snap, code):
    df = snap.stock_price_day(code, end=now().strftime("%Y-%m-%d"))   # 한국 날짜 기준
    if not len(df):
        raise ValueError("일봉 없음")
    df = df.tail(BARS)
    return [clean_bar(i.strftime("%Y%m%d"), *(num(x) for x in t)) for i, t in
            zip(df.index, df[["Open", "High", "Low", "Close", "Volume"]].itertuples(index=False))]


def fetch_flows(snap, code, count):
    df = snap.investors(code, count)
    out = {}
    for i, a, b in zip(df.index, df["기관순매매량"], df["외국인순매매량"]):
        try:
            out[i.strftime("%Y%m%d")] = [int(a), int(b)]
        except (TypeError, ValueError):   # 아직 집계되지 않은 날
            pass
    return out


def fetch_news(name):
    import requests
    q = urllib.parse.quote(f'"{name}" 주식 when:14d')
    r = requests.get(f"https://news.google.com/rss/search?q={q}&hl=ko&gl=KR&ceid=KR:ko")
    r.raise_for_status()
    items = []
    for it in ET.fromstring(r.content).iter("item"):
        link = it.findtext("link") or ""
        if link.startswith("https://"):
            items.append({"title": it.findtext("title") or "", "link": link, "date": (it.findtext("pubDate") or "")[5:16]})
    return items[:6]


# ───────────────────────── 지표와 신호 ─────────────────────────
def tick(price):
    for lim, t in ((2000, 1), (5000, 5), (20000, 10), (50000, 50), (200000, 100), (500000, 500)):
        if price < lim:
            return t
    return 1000


def target(price, pct):
    """가격에 pct% 를 더한 뒤 호가단위로 내림."""
    p = price * (100 + pct) / 100 + 1e-6
    t = tick(p)
    return int(p // t * t)


def roll(xs, n):
    """i 번째까지 n 개 평균 (부족하면 None)"""
    out, s = [], 0.0
    for i, x in enumerate(xs):
        s += x
        if i >= n:
            s -= xs[i - n]
        out.append(s / n if i >= n - 1 else None)
    return out


def indicators(bars):
    C, V = [b[4] for b in bars], [b[5] for b in bars]
    obv, cvd, clv = [0.0], [0.0], [0.0]
    for i in range(1, len(bars)):
        _, o, h, l, c, v = bars[i]
        obv.append(obv[-1] + (v if c > C[i - 1] else -v if c < C[i - 1] else 0))
        # CVD 는 원래 체결 틱이 필요하다. 여기서는 일봉 종가가 고가에 가까울수록 매수 우위로 보는 근사치.
        x = (2 * c - h - l) / (h - l) if h > l else 0.0
        clv.append(x)
        cvd.append(cvd[-1] + x * v)
    return {"ma20": roll(C, 20), "v20": roll(V, 20), "obv": obv, "obv20": roll(obv, 20),
            "cvd": cvd, "cvd20": roll(cvd, 20), "clv": clv}


def evaluate(bars, ind, flows, i, cfg, live=False):
    """i 번째 날의 7개 조건을 판정한다. 그날까지의 데이터만 쓴다."""
    if i < WARMUP or not bars[i][5] or not bars[i - 1][4] or not ind["v20"][i - 1]:
        return None
    d, o, h, l, c, v = bars[i]
    stale = d not in flows
    if stale and not live:
        return None
    days = [x for x in (b[0] for b in bars[max(0, i - 9):i + 1]) if x in flows][-5:]
    # 오늘 수급이 아직 집계 전이면 직전 거래일까지의 수급으로 판정
    if len(days) < 5 or (stale and days[-1] != bars[i - 1][0]):
        return None
    inst, frgn = [flows[x][0] for x in days], [flows[x][1] for x in days]
    vr, value = v / ind["v20"][i - 1], c * v / 1e8
    chg = (c / bars[i - 1][4] - 1) * 100
    ok = [
        vr >= cfg["vol_ratio"],
        value >= cfg["min_value"],
        inst[-1] > 0 and sum(inst) > 0,                                    # 당일·5일 합계 모두 순매수
        frgn[-1] > 0 and sum(frgn) > 0,
        ind["obv"][i] > ind["obv20"][i] and ind["obv"][i] > ind["obv"][i - 5],
        ind["cvd"][i] > ind["cvd20"][i] and ind["cvd"][i] > ind["cvd"][i - 5],
        c > ind["ma20"][i] and ind["clv"][i] >= 0 and -3 <= chg <= 15,     # 20일선 위, 당일 고가권 마감, 과열 제외
    ]
    return {"ok": ok, "n": sum(ok), "vr": vr, "value": value, "chg": chg, "inst5": sum(inst), "frgn5": sum(frgn),
            "stale": stale, "signal": ok[1] and sum(ok) >= cfg["min_pass"]}


def simulate(bars, i, cfg):
    """신호 다음날 시가에 사서 1차·2차 익절로 반씩 팔고, 손절 또는 보유기한에 정리. 수익률(%) 반환."""
    if i + 1 >= len(bars) or not bars[i + 1][5] or not bars[i + 1][1]:
        return None
    base, entry = bars[i][4], bars[i + 1][1]
    t1, t2, stop = target(base, cfg["tp1"]), target(base, cfg["tp2"]), base * (1 - cfg["stop"] / 100)
    left, got = 1.0, 0.0
    end = i + int(cfg["hold"])
    for j in range(i + 1, min(end, len(bars) - 1) + 1):
        _, o, h, l, c, _v = bars[j]
        if l <= stop:                       # 같은 날 익절·손절이 겹치면 손절이 먼저라고 본다
            got += left * min(o, stop)
            left = 0
        else:
            if left == 1 and h >= t1:
                got += 0.5 * max(o, t1)
                left = 0.5
            if left == 0.5 and h >= t2:
                got += 0.5 * max(o, t2)
                left = 0
        if left and j == end:
            got += left * c
            left = 0
        if not left:
            return (got / entry - 1) * 100 - cfg["cost"]
    return None                             # 아직 끝나지 않은 거래


def summarize(rs):
    if not rs:
        return {"n": 0}
    s, win = sorted(rs), [r for r in rs if r > 0]
    loss = -sum(r for r in rs if r < 0)
    return {"n": len(rs), "win": len(win) / len(rs) * 100, "avg": sum(rs) / len(rs), "med": s[len(s) // 2],
            "pf": sum(win) / loss if loss else None, "worst": s[0]}


# ───────────────────────── 상태 ─────────────────────────
class App:
    def __init__(self, demo=False):
        self.demo, self.lock, self.job_lock = demo, threading.RLock(), threading.Lock()
        self.dir = os.path.join(HERE, "scanner_data")
        self.path = os.path.join(self.dir, "cache.json")
        self.cfg_path = os.path.join(self.dir, "settings.json")
        self.stocks, self.bars, self.flows, self.sectors = {}, {}, {}, {}
        self.updated, self.ind, self.cfg = None, {}, dict(DEFAULTS)
        self.job = {"running": False, "text": "", "done": 0, "total": 0, "error": ""}
        if demo:
            self.make_demo()
            return
        try:
            with open(self.cfg_path, encoding="utf-8") as f:
                self.set_cfg(json.load(f), save=False)
        except (OSError, ValueError):
            pass
        try:
            with open(self.path, encoding="utf-8") as f:
                d = json.load(f)
            self.stocks, self.bars, self.flows = d["stocks"], d["bars"], d["flows"]
            self.sectors, self.updated = d.get("sectors", {}), d.get("updated")
        except (OSError, ValueError, KeyError):
            pass

    @staticmethod
    def write(path, obj):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path + ".tmp", "w", encoding="utf-8") as f:
            json.dump(obj, f, ensure_ascii=False, separators=(",", ":"))
        os.replace(path + ".tmp", path)

    def save(self):
        if not self.demo:
            with self.lock:
                self.write(self.path, {"stocks": self.stocks, "bars": self.bars, "flows": self.flows,
                                       "sectors": self.sectors, "updated": self.updated})

    def set_cfg(self, d, save=True):
        new = dict(self.cfg)
        for k, (lo, hi) in LIMITS.items():
            v = num(d.get(k)) if k in d else None
            if v is not None:
                v = min(hi, max(lo, v))
                new[k] = int(v) if k in ("min_pass", "hold") else v
        if new["tp2"] < new["tp1"]:
            raise ValueError("2차 익절은 1차 익절보다 커야 합니다.")
        self.cfg = new
        if save and not self.demo:
            self.write(self.cfg_path, new)

    # 작업 실행
    def start(self, kind):
        if not self.job_lock.acquire(blocking=False):
            return False
        self.job = {"running": True, "text": "준비 중", "done": 0, "total": 0, "error": ""}

        def run():
            try:
                if self.demo:
                    raise RuntimeError("체험 모드에서는 실제 데이터를 받지 않습니다. --demo 없이 실행해 주세요.")
                (self.full if kind == "full" else self.quick)(load_source())
                self.save()
            except Exception as e:
                self.job["error"] = f"{e}" if isinstance(e, RuntimeError) else f"데이터를 받지 못했습니다 ({type(e).__name__}: {e})"[:300]
            finally:
                self.job["running"] = False
                self.job_lock.release()
        threading.Thread(target=run, daemon=True).start()
        return True

    def full(self, snap):
        self.job["text"] = "종목 목록 받는 중"
        stocks = fetch_listing(snap)
        self.job.update(text="일봉·수급 받는 중", total=len(stocks))
        bars, flows, fail = {}, {}, 0

        def one(code):
            old = self.flows.get(code, {})
            b = fetch_bars(snap, code)
            recent = {x[0] for x in b[-15:-1]}
            # 처음이거나 오래 비었으면 전체, 아니면 최근분만 (잠정치가 확정치로 바뀔 수 있어 최근 20일은 다시 받는다)
            f = dict(old) if len(old) > 100 and recent & set(old) else {}
            f.update(fetch_flows(snap, code, 20 if f else FLOW_DAYS))
            return code, b, {k: f[k] for k in sorted(f)[-BARS:]}

        with ThreadPoolExecutor(4) as ex:
            for fu in as_completed([ex.submit(one, c) for c in stocks]):
                try:
                    code, b, f = fu.result()
                    bars[code], flows[code] = b, f
                except Exception:
                    fail += 1
                self.job["done"] += 1
                if self.job["done"] == 30 and fail > 25:
                    ex.shutdown(wait=False, cancel_futures=True)
                    raise RuntimeError("종목 데이터가 계속 실패합니다. --check 로 점검해 주세요.")
        sectors = self.sectors
        if not sectors:
            self.job["text"] = "업종 정보 받는 중"
            try:
                for r in snap.sector_stock_list().to_dict("records"):
                    if r["업종명"] != "기타":
                        sectors[str(r["종목코드"])] = str(r["업종명"])
            except Exception:
                sectors = {}                 # 업종은 없어도 스캔에는 지장 없음
        with self.lock:
            for c in stocks:                 # 실패한 종목은 이전 데이터를 유지
                if c not in bars and c in self.bars:
                    bars[c], flows[c] = self.bars[c], self.flows.get(c, {})
            self.stocks = {c: s for c, s in stocks.items() if c in bars}
            self.bars, self.flows, self.sectors, self.ind = bars, flows, sectors, {}
            self.updated = now().strftime("%m/%d %H:%M")
        self.job["text"] = f"완료 · {len(bars)}종목" + (f" (실패 {fail})" if fail else "")

    def quick(self, snap):
        """현재가만 빠르게 갱신. 오늘 봉을 새로 붙이거나 덮어쓴다."""
        if not self.bars:
            raise RuntimeError("먼저 [데이터 받기]를 눌러 주세요.")
        self.job["text"] = "현재가 받는 중"
        ref = [b[0] for b in fetch_bars(snap, "005930")]   # 삼성전자 일봉으로 실제 거래일을 확인
        day, prev = ref[-1], ref[-2]
        if self.base_date() < prev:
            raise RuntimeError("빠진 거래일이 있습니다. [데이터 받기]를 눌러 주세요.")
        live = fetch_listing(snap)
        with self.lock:
            for code, s in live.items():
                b = self.bars.get(code)
                if not b or code not in self.stocks or b[-1][0] not in (day, prev) or not s["live"][3]:
                    continue
                bar = clean_bar(day, *s["live"])
                b = b[:-1] + [bar] if b[-1][0] == day else b + [bar]
                self.bars[code] = b[-BARS:]
                self.stocks[code] = s
                self.ind.pop(code, None)
            self.updated = now().strftime("%m/%d %H:%M")
        self.job["text"] = "현재가 갱신 완료"

    # 조회
    def base_date(self):
        cnt = {}
        for b in self.bars.values():
            cnt[b[-1][0]] = cnt.get(b[-1][0], 0) + 1
        return max(cnt, key=lambda d: (cnt[d], d)) if cnt else ""

    def get_ind(self, code):
        if code not in self.ind:
            self.ind[code] = indicators(self.bars[code])
        return self.ind[code]

    def scan(self, back):
        with self.lock:
            base = self.base_date()
            days = sorted({b[0] for bs in self.bars.values() for b in bs[-12:] if b[0] <= base})
            if len(days) <= back:
                return {"date": "", "rows": [], "total": len(self.bars)}
            day, rows = days[-1 - back], []
            for code, s in self.stocks.items():
                bars = self.bars[code]
                i = next((k for k in range(len(bars) - 1, max(-1, len(bars) - 14), -1) if bars[k][0] == day), None)
                if i is None:
                    continue
                r = evaluate(bars, self.get_ind(code), self.flows.get(code, {}), i, self.cfg, live=back == 0)
                if not r or not r["signal"]:
                    continue
                c = bars[i][4]
                rows.append({**{k: r[k] for k in ("ok", "n", "vr", "value", "chg", "stale")}, "code": code,
                             "name": s["name"], "market": s["market"], "price": c, "now": bars[-1][4],
                             "since": (bars[-1][4] / c - 1) * 100 if back else None,
                             **{k: target(c, self.cfg[k]) for k in ("tp1", "tp2")}, "stop": target(c, -self.cfg["stop"])})
            rows.sort(key=lambda r: (-r["n"], -r["value"]))
            return {"date": day, "rows": rows, "total": len(self.bars)}

    def backtest(self):
        with self.lock:
            sig, allr, months, first, last = [], [], {}, "9", ""
            for code in self.stocks:
                bars, fl, ind = self.bars[code], self.flows.get(code, {}), self.get_ind(code)
                for i in range(WARMUP, len(bars) - 1):
                    if bars[i][0] not in fl:
                        continue
                    r = evaluate(bars, ind, fl, i, self.cfg)
                    if not r or not r["ok"][1]:
                        continue
                    p = simulate(bars, i, self.cfg)
                    if p is None:
                        continue
                    first, last = min(first, bars[i][0]), max(last, bars[i][0])
                    allr.append(p)
                    if r["signal"]:
                        sig.append(p)
                        months.setdefault(bars[i][0][:6], []).append(p)
            return {"signal": summarize(sig), "all": summarize(allr), "first": first if last else "", "last": last,
                    "months": [{"m": m, **summarize(v)} for m, v in sorted(months.items())]}

    def report(self, code, news=True):
        with self.lock:
            s, bars, fl, ind = self.stocks[code], self.bars[code], self.flows.get(code, {}), self.get_ind(code)
            r = evaluate(bars, ind, fl, len(bars) - 1, self.cfg, live=True)
            days = sorted(fl)[-20:]
            sec = self.sectors.get(code)
            peers = sorted((x for c, x in self.stocks.items() if sec and c != code and self.sectors.get(c) == sec),
                           key=lambda x: -(x["시가총액"] or 0))[:6]
            k = min(60, len(bars))
            out = {"code": code, "name": s["name"], "market": s["market"], "fund": {x: s.get(x) for x in FUND},
                   "date": bars[-1][0], "eval": r, "sector": sec,
                   "peers": [{"name": p["name"], "chg": p["등락률"]} for p in peers],
                   "flow": [[d, *fl[d]] for d in days], "bars": bars[-k:], "obv": ind["obv"][-k:], "ma20": ind["ma20"][-k:]}
        out["news"], out["news_error"] = [], ""
        if self.demo:
            out["news_error"] = "체험 모드에서는 뉴스를 불러오지 않습니다."
        elif not news:
            out["news_error"] = "이 종목은 뉴스를 모으지 않았습니다."
        else:
            try:
                load_source()
                out["news"] = fetch_news(s["name"])
            except Exception:
                out["news_error"] = "뉴스를 불러오지 못했습니다."
        return out

    def state(self):
        t = now()
        hm = t.hour * 100 + t.minute
        opened = t.weekday() < 5 and 900 <= hm < 1530
        return {"cfg": self.cfg, "job": self.job, "base": self.base_date(), "total": len(self.bars), "demo": self.demo,
                "updated": self.updated, "open": opened, "clock": t.strftime("%H:%M"), "checks": CHECKS}

    # 체험용 가상 데이터
    def make_demo(self):
        rnd = random.Random(7)
        days, d = [], now().date()
        while len(days) < 300:
            if d.weekday() < 5:
                days.append(d.strftime("%Y%m%d"))
            d -= dt.timedelta(1)
        days.reverse()
        a, b = ["한빛", "누리", "가온", "다온", "미르", "새론", "아라", "온새", "해솔", "나래"], ["전자", "화학", "건설", "바이오", "소재", "로봇", "에너지", "반도체"]
        for n in range(80):
            code, name, sec = f"9{n:04d}0", a[n // 8] + b[n % 8], b[n % 8]
            p, basev, bars, fl = rnd.choice([8000, 24000, 61000, 150000, 420000]), rnd.uniform(1, 9) * 1e10, [], {}
            for x in days:
                ch = max(-.2, min(.2, rnd.gauss(0, .025)))
                o = p * (1 + rnd.gauss(0, .005))
                c = p * (1 + ch)
                h, l = max(o, c) * (1 + abs(rnd.gauss(0, .008))), min(o, c) * (1 - abs(rnd.gauss(0, .008)))
                v = int(basev / p * (1 + 18 * abs(ch)) * rnd.uniform(.6, 1.5))
                q = [int(y // tick(y) * tick(y)) for y in (o, h, l, c)]
                bars.append([x, *q, v])
                fl[x] = [int(v * (ch * 1.5 + rnd.gauss(0, .05))), int(v * (ch * 1.5 + rnd.gauss(0, .05)))]
                p = max(1000, c)
            sales = rnd.uniform(2000, 90000)
            op = sales * rnd.uniform(-.03, .18)
            self.stocks[code] = {"code": code, "name": name, "market": "KOSPI" if n % 2 else "KOSDAQ", "현재가": bars[-1][4],
                                 "등락률": bars[-1][4] / bars[-2][4] - 1, "시가총액": sales * rnd.uniform(.4, 3), "매출액": sales,
                                 "영업이익": op, "당기순이익": op * .8, "ROE": op / sales, "PER": rnd.uniform(5, 45), "PBR": rnd.uniform(.4, 5)}
            self.bars[code], self.flows[code], self.sectors[code] = bars, fl, sec
        self.updated = "체험"


# ───────────────────────── 화면 ─────────────────────────
PAGE = r"""<!doctype html><html lang="ko"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>종가 수급 스캐너</title><style>
:root{color-scheme:light;--ink:#16191f;--sub:#5d6573;--line:#e2e5ea;--bg:#f3f4f7;--up:#c2182b;--down:#1a56c4;--tint:#f8f9fb}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:14px/1.5 "Pretendard","Apple SD Gothic Neo","Malgun Gothic","Noto Sans KR","Noto Sans CJK KR",sans-serif;font-variant-numeric:tabular-nums}
button,input{font:inherit;color:inherit}button{background:#fff;border:1px solid #c9ced6;border-radius:3px;padding:6px 12px;cursor:pointer}
button:hover{border-color:var(--ink)}button:disabled{opacity:.5;cursor:default}:focus-visible{outline:2px solid var(--down);outline-offset:1px}
header{background:#fff;border-bottom:1px solid var(--line);padding:12px 20px;display:flex;flex-wrap:wrap;gap:8px 12px;align-items:center}
h1{font-size:18px;margin:0}h2{font-size:16px;margin:0}.sub{color:var(--sub)}.badge{border:1px solid var(--line);padding:5px 10px;border-radius:3px;background:var(--tint)}
.badge.on{border-color:#e5a3ab;background:#fdeff1;color:var(--up)}main{max-width:1240px;margin:0 auto;padding:16px}
.card{background:#fff;border:1px solid var(--line);border-radius:4px;margin-bottom:16px}.head{display:flex;flex-wrap:wrap;gap:8px 16px;align-items:center;justify-content:space-between;padding:12px 16px;border-bottom:1px solid var(--line)}
.tabs{display:flex;flex-wrap:wrap}.tabs button{border-radius:0;margin-left:-1px;padding:5px 12px}.tabs button[aria-pressed=true]{background:var(--ink);color:#fff;border-color:var(--ink)}
.scroll{overflow-x:auto}table{border-collapse:collapse;width:100%}th{background:var(--tint);font-weight:600;color:var(--sub);white-space:nowrap}th,td{padding:8px 12px;border-bottom:1px solid var(--line);text-align:right;white-space:nowrap}
th.l,td.l{text-align:left}td b{font-weight:700}.up{color:var(--up)}.down{color:var(--down)}small{color:inherit;opacity:.8}
.dots{display:inline-flex;gap:3px}.dots i{font-style:normal;font-size:12px;padding:1px 5px;border-radius:2px;background:#eef0f3;color:#6b7280;text-decoration:line-through}.dots i.y{background:#16191f;color:#fff;text-decoration:none}
.msg{padding:28px 16px;text-align:center;color:var(--sub)}.note{padding:10px 16px;color:var(--sub);font-size:13px}.err{color:var(--up)}
#bar{height:3px;background:var(--up);width:0}form{display:flex;flex-wrap:wrap;gap:10px 16px;padding:12px 16px;align-items:end}label{font-size:13px;color:var(--sub)}label input{display:block;width:96px;padding:5px 8px;border:1px solid #c9ced6;border-radius:3px;color:var(--ink)}label.ck input{display:inline;width:auto;vertical-align:-2px}
.rep{padding:4px 16px 16px}.rep h3{font-size:14px;margin:20px 0 6px;padding-bottom:6px;border-bottom:1px solid var(--line)}.rep ul{margin:0;padding-left:20px}.rep p{margin:8px 0 0}.rep a{color:var(--down)}
svg{width:100%;height:auto;display:block}summary{padding:12px 16px;cursor:pointer;font-weight:600}
@media(max-width:700px){main{padding:8px}header{padding:10px 12px}.card .head{padding:10px 12px}th,td{padding:8px}
#list thead{display:none}#list table,#list tbody{display:block}#list tr{display:grid;grid-template-columns:1fr 1fr 1fr;gap:8px 10px;padding:14px 12px;border-bottom:1px solid var(--line)}#list td{display:block;padding:0;border:0;text-align:left;white-space:normal}#list td[data-l]::before{content:attr(data-l);display:block;font-size:12px;color:var(--sub)}#list td small{display:block}#list .m{display:none}#list .nm{font-size:17px;grid-column:span 2}#list .go{order:-1;grid-column:3;grid-row:1;text-align:right}#list .ck{grid-column:1/-1}#list .dots{flex-wrap:wrap}button{min-height:44px}.tabs{width:100%}.tabs button{flex:1;padding:5px 2px}}
[hidden]{display:none!important}select{font:inherit;padding:6px 10px;border:1px solid #c9ced6;border-radius:3px;background:#fff;min-height:36px}
</style></head><body><header><h1>종가 수급 스캐너</h1><span class="sub" id="base"></span>
<button id="quick">가격 갱신</button><label class="ck"><input type="checkbox" id="auto"> 장중 5분마다 자동갱신</label>
<button id="full">데이터 받기</button><span class="badge" id="mkt"></span><span class="sub" id="job" role="status"></span><label id="mpl" hidden>신호 기준 <select id="mp"><option value="7">7개 모두 충족</option><option value="6">6개 이상</option><option value="5">5개 이상</option><option value="4">4개 이상</option></select></label></header><div id="bar"></div>
<main><section class="card"><div class="note"><b class="up">이 신호는 검증을 통과하지 못했습니다.</b> 2024.8~2026.11 550종목으로 시험한 결과, 신호 종목은 무작위로 고른 종목보다 낫지 않았습니다. 매수 근거가 아니라 뉴스와 재무를 살펴볼 종목을 찾는 용도로만 쓰세요.</div></section><section class="card"><div class="head"><h2 id="title">신호 종목</h2><div class="tabs" id="tabs"></div></div><div class="scroll" id="list"></div><div class="note" id="note"></div></section>
<section class="card" id="repcard" hidden><div class="head"><h2 id="reptitle"></h2><button id="repclose">닫기</button></div><div class="rep" id="rep"></div></section>
<details class="card" id="cfgbox"><summary>조건 설정</summary><form id="cfg"></form></details>
<section class="card"><div class="head"><h2>이 조건의 과거 성과</h2><button id="bt">계산하기</button></div><div id="btout"><div class="note">조건을 바꿀 때마다 다시 계산해 보세요. 신호가 실제로 효과가 있었는지, 아무 종목이나 샀을 때와 비교합니다.</div></div></section></main>
<script>
const STATIC=/*STATIC*/null;
const $=i=>document.getElementById(i),esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const N=(x,d=0)=>x==null?'-':Number(x).toLocaleString('ko-KR',{minimumFractionDigits:d,maximumFractionDigits:d}),P=(x,d=1)=>x==null?'-':(x>0?'+':'')+N(x,d)+'%',cl=x=>x>0?'up':x<0?'down':'';
const D=d=>d?d.slice(0,4)+'.'+d.slice(4,6)+'.'+d.slice(6):'';let back=0,S=null,was=false,lastAuto=Date.now();
let DATA=null;async function sapi(p){const g=async f=>{const r=await fetch(f+'?v='+STATIC);if(!r.ok)throw Error('데이터를 불러오지 못했습니다');return r.json()};DATA=DATA||await g('data.json');const q=new URLSearchParams(p.split('?')[1]),m=$('mp').value;
 if(p.startsWith('/api/state'))return DATA.state;if(p.startsWith('/api/scan'))return DATA.scan[m][q.get('back')];if(p.startsWith('/api/backtest'))return DATA.backtest[m];return g('r'+q.get('code')+'.json')}
async function api(p,body){if(STATIC)return sapi(p);const r=await fetch(p,body===undefined?{}:{method:'POST',headers:{'Content-Type':'application/json','X-Scanner':'1'},body:JSON.stringify(body)});const j=await r.json();if(!r.ok)throw Error(j.error||'오류가 났습니다');return j}
const F=[['min_pass','최소 충족 수 (7개 중)',1],['vol_ratio','거래량 배수',.1],['min_value','거래대금 (억원)',10],['tp1','1차 익절 %',.5],['tp2','2차 익절 %',.5],['stop','손절 %',.5],['hold','최대 보유일',1],['cost','왕복 비용 %',.05]];
function tabs(){$('tabs').innerHTML=['오늘','전일','2일전','3일전','4일전','5일전'].map((t,i)=>`<button data-i="${i}" aria-pressed="${i==back}">${t}</button>`).join('')}
$('tabs').onclick=e=>{const i=e.target.dataset.i;if(i!=null){back=+i;tabs();list()}};
async function state(){try{S=await api('/api/state')}catch(e){$('job').textContent=STATIC?e.message:'프로그램이 꺼져 있습니다. 다시 실행해 주세요.';return}
 $('base').textContent=S.total?`기준일 ${D(S.base)} · ${S.total}종목 · ${S.updated} 갱신`:'아직 데이터가 없습니다';if(S.demo)$('base').textContent='체험 모드 · 가상 종목과 가상 가격';$('mkt').textContent=(S.open?'정규장 ':'장 마감 ')+S.clock;$('mkt').className='badge'+(S.open?' on':'');
 const j=S.job;$('job').innerHTML=j.error?`<span class="err">${esc(j.error)}</span>`:esc(j.text)+(j.running&&j.total?` ${j.done}/${j.total}`:'');$('bar').style.width=j.running&&j.total?100*j.done/j.total+'%':0;$('quick').disabled=$('full').disabled=j.running;
 if(was&&!j.running)list();was=j.running;
 if($('auto').checked&&S.open&&!j.running&&Date.now()-lastAuto>3e5){lastAuto=Date.now();run('quick')}}
async function run(k){try{await api('/api/update',{kind:k});was=true;state()}catch(e){$('job').textContent=e.message}}
$('quick').onclick=()=>run('quick');$('full').onclick=()=>run('full');
async function list(){const r=await api('/api/scan?back='+back);$('title').textContent=r.date?`${back?'':'오늘 '}신호 ${D(r.date)} · ${r.rows.length}종목`:'신호 종목';
 if(!r.total){$('list').innerHTML='<div class="msg">[데이터 받기]를 누르면 시작합니다. 처음에는 몇 분 걸립니다.</div>';$('note').textContent='';return}
 if(!r.rows.length){$('list').innerHTML='<div class="msg">조건을 만족한 종목이 없습니다. 신호 기준(최소 충족 수)을 낮춰 볼 수 있습니다.</div>';$('note').textContent='';return}
 $('list').innerHTML=`<table><thead><tr><th class="l m">코드</th><th class="l">종목명</th><th>${back?'신호일 종가':'현재가'}</th>${back?'<th>이후 등락</th>':''}<th>손절</th><th class="l">충족 조건</th><th>거래량</th><th>거래대금</th><th></th></tr></thead><tbody>`+r.rows.map(x=>`<tr><td class="l m">${esc(x.code)}</td><td class="l nm"><b>${esc(x.name)}</b></td><td data-l="${back?'신호일 종가':'현재가'}"><b>${N(x.price)}</b> <small class="${cl(x.chg)}">${P(x.chg)}</small></td>${back?`<td data-l="이후 등락" class="${cl(x.since)}">${P(x.since)}</td>`:''}${['stop'].map(k=>`<td data-l="손절" class="${k=='stop'?'down':'up'}"><b>${N(x[k])}</b> <small>(${P((x[k]/x.price-1)*100)})</small></td>`).join('')}<td class="l ck"><span class="dots">${x.ok.map((o,i)=>`<i class="${o?'y':''}" title="${o?'충족':'미충족'}">${S.checks[i]}</i>`).join('')}</span></td><td data-l="거래량">${N(x.vr,1)}배</td><td data-l="거래대금">${N(x.value)}억</td><td class="go"><button data-c="${esc(x.code)}">리포트</button></td></tr>`).join('')+'</tbody></table>';
 $('note').textContent=(r.rows.some(x=>x.stale)?'오늘 기관·외국인 수급이 아직 집계되지 않아 직전 거래일 수급으로 판정했습니다. ':'')+'가격은 한국거래소 정규장 기준입니다. 신호는 매수 추천이 아닙니다.'}
$('list').onclick=e=>{if(e.target.dataset.c)rep(e.target.dataset.c)};$('repclose').onclick=()=>$('repcard').hidden=true;
function chart(r){const W=800,b=r.bars,n=b.length,w=W/n,hi=Math.max(...b.map(x=>x[2])),lo=Math.min(...b.map(x=>x[3])),y=v=>10+190*(hi-v)/(hi-lo||1),mv=Math.max(...b.map(x=>x[5]))||1,oh=Math.max(...r.obv),ol=Math.min(...r.obv);let s='';
 b.forEach((x,i)=>{const[,o,h,l,c,v]=x,k=c>=o?'#c2182b':'#1a56c4',X=i*w+w/2;s+=`<path d="M${X} ${y(h)}V${y(l)}" stroke="${k}"/><rect x="${X-w*.35}" y="${y(Math.max(o,c))}" width="${w*.7}" height="${Math.max(1,Math.abs(y(o)-y(c)))}" fill="${k}"/><rect x="${X-w*.35}" y="${260-45*v/mv}" width="${w*.7}" height="${45*v/mv}" fill="${k}" opacity=".45"/>`});
 const L=(a,f)=>a.map((v,i)=>v==null?null:`${i*w+w/2},${f(v)}`).filter(Boolean).join(' ');
 s+=`<polyline points="${L(r.ma20.map(v=>v!=null&&v<=hi&&v>=lo?v:null),y)}" fill="none" stroke="#d08700" stroke-width="1.5"/><polyline points="${L(r.obv,v=>275+50*(oh-v)/(oh-ol||1))}" fill="none" stroke="#0f7b5f" stroke-width="2"/>`;
 return `<svg viewBox="0 0 800 330" role="img" aria-label="최근 ${n}일 일봉, 거래량, OBV">${s}</svg><div class="sub">최근 ${n}거래일 · 위 일봉과 20일선(주황) · 가운데 거래량 · 아래 OBV(초록)</div>`}
async function rep(c){$('repcard').hidden=false;$('reptitle').textContent='종목 리포트';$('rep').innerHTML='<div class="msg">불러오는 중</div>';$('repcard').scrollIntoView({behavior:'smooth'});let r;try{r=await api('/api/report?code='+c)}catch(e){$('rep').innerHTML=`<div class="msg err">${esc(e.message)}</div>`;return}
 const f=r.fund,m=f['매출액']>0&&f['영업이익']!=null?f['영업이익']/f['매출액']*100:null,e=r.eval,roe=f.ROE==null?null:f.ROE*100,fi=r.flow.reduce((a,x)=>a+x[1],0),ff=r.flow.reduce((a,x)=>a+x[2],0);
 const w=[];if(f['영업이익']<0)w.push('영업적자');else if(m!=null&&m<3)w.push('낮은 영업이익률');if(roe!=null&&roe<5)w.push('낮은 ROE');if(f.PER>30)w.push('높은 PER');if(f.PBR>5)w.push('높은 PBR');
 $('reptitle').textContent=`종목 리포트 ${r.name} (${r.code})`;const li=a=>'<ul>'+a.map(x=>`<li>${x}</li>`).join('')+'</ul>',q=v=>`<span class="${cl(v)}">${v>0?'+':''}${N(v)}주</span>`;
 $('rep').innerHTML=`<h3>1. 기본 정보</h3>`+li([`시장 ${r.market} · 업종 ${esc(r.sector||'정보 없음')}`,`시가총액 ${N(f['시가총액'])}억원`,`매출액 ${N(f['매출액'])}억원 · 영업이익 ${N(f['영업이익'])}억원 · 당기순이익 ${N(f['당기순이익'])}억원`,`영업이익률 ${m==null?'-':N(m,1)+'%'} · ROE ${roe==null?'-':N(roe,1)+'%'} · PER ${N(f.PER,1)} · PBR ${N(f.PBR,2)}`])+`<p>→ ${w.length?'살펴볼 점: '+w.join(', '):'이익률·ROE·PER·PBR 기준으로 눈에 띄는 부담은 없습니다.'}</p>`
 +`<h3>2. 최근 뉴스</h3>`+(r.news.length?li(r.news.map(x=>`<a href="${esc(x.link)}" target="_blank" rel="noopener noreferrer">${esc(x.title)}</a> <span class="sub">${esc(x.date)}</span>`)):`<p class="sub">${esc(r.news_error||'최근 2주 뉴스가 없습니다.')}</p>`)
 +`<h3>3. 동종업계</h3>`+(r.peers.length?`<p>${r.peers.map(p=>`${esc(p.name)} <span class="${cl(p.chg)}">${P(p.chg==null?null:p.chg*100)}</span>`).join(' · ')}</p>`:'<p class="sub">정보 없음</p>')
 +`<h3>4. 외국인·기관 수급</h3>`+li([`최근 ${r.flow.length}거래일 외국인 순매수 ${q(ff)}`,`최근 ${r.flow.length}거래일 기관 순매수 ${q(fi)}`])+`<p>→ ${ff>0&&fi>0?'외국인과 기관이 함께 샀습니다.':ff<=0&&fi<=0?'외국인과 기관 모두 순매수가 아닙니다.':ff>0?'외국인은 샀고 기관은 팔았습니다.':'기관은 샀고 외국인은 팔았습니다.'}</p>`
 +`<h3>5. 신호 판정 ${e?`(${e.n}/7)`:''}</h3>`+(e?`<span class="dots">${e.ok.map((o,i)=>`<i class="${o?'y':''}">${S.checks[i]}</i>`).join('')}</span>`:'<p class="sub">판정에 필요한 데이터가 부족합니다.</p>')+`<h3>6. 차트</h3>`+chart(r)}
function form(){$('cfg').innerHTML=F.map(([k,t,s])=>`<label>${t}<input name="${k}" type="number" step="${s}" value="${S.cfg[k]}"></label>`).join('')+'<button>적용</button><span class="err" id="cfgerr"></span>'}
$('cfg').onsubmit=async e=>{e.preventDefault();try{await api('/api/config',Object.fromEntries(new FormData(e.target)));await state();form();list();$('btout').innerHTML='<div class="note">조건이 바뀌었습니다. 다시 계산해 주세요.</div>'}catch(x){$('cfgerr').textContent=x.message}};
$('bt').onclick=async()=>{$('bt').disabled=true;$('btout').innerHTML='<div class="msg">계산 중</div>';try{const r=await api('/api/backtest'),a=r.signal,b=r.all;
 if(!a.n){$('btout').innerHTML='<div class="msg">계산할 과거 신호가 없습니다.</div>'}else{const R=(t,f)=>`<tr><td class="l">${t}</td><td>${f(a)}</td><td>${f(b)}</td></tr>`,d=a.avg-b.avg;
 $('btout').innerHTML=`<div class="note">${D(r.first)} ~ ${D(r.last)} · 신호 다음날 시가에 사서 익절·손절·보유기한 규칙대로 판 결과</div><div class="scroll"><table><thead><tr><th class="l"></th><th>신호 종목</th><th>거래대금만 충족한 전체</th></tr></thead><tbody>${R('거래 수',x=>N(x.n))}${R('수익 난 비율',x=>N(x.win,1)+'%')}${R('거래당 평균',x=>`<b class="${cl(x.avg)}">${P(x.avg,2)}</b>`)}${R('중앙값',x=>P(x.med,2))}${R('총이익 ÷ 총손실',x=>N(x.pf,2))}${R('최악의 거래',x=>P(x.worst))}</tbody></table></div><div class="note"><b>${a.n<100?'거래 수가 적어 우연일 가능성이 큽니다.':a.avg<=0?'비용을 빼면 손실이었습니다.':d<=.1?'아무 종목이나 산 것과 차이가 거의 없습니다.':'과거에는 전체보다 나았습니다. 다만 앞으로도 그렇다는 뜻은 아닙니다.'}</b><br>지금 시가총액이 큰 종목만으로 계산해 실제보다 좋게 나오는 경향이 있습니다.</div><div class="scroll"><table><thead><tr><th class="l">월</th><th>거래 수</th><th>수익 난 비율</th><th>거래당 평균</th></tr></thead><tbody>${r.months.map(m=>`<tr><td class="l">${m.m.slice(0,4)}.${m.m.slice(4)}</td><td>${N(m.n)}</td><td>${N(m.win,1)}%</td><td class="${cl(m.avg)}">${P(m.avg,2)}</td></tr>`).join('')}</tbody></table></div>`}}catch(e){$('btout').innerHTML=`<div class="msg err">${esc(e.message)}</div>`}$('bt').disabled=false};
if(STATIC){for(const i of['quick','full','mkt','cfgbox'])$(i).hidden=true;$('auto').parentNode.hidden=true;$('mpl').hidden=false;$('mp').value='6';$('mp').onchange=()=>{list();$('btout').innerHTML='<div class="note">신호 기준이 바뀌었습니다. 다시 계산해 주세요.</div>'}}
tabs();state().then(()=>{if(S){form();list()}});if(!STATIC)setInterval(state,2000);
</script></body></html>"""


def export(app, out):
    """서버 없이 열리는 정적 웹페이지로 저장한다. 신호 기준 4~7개를 모두 미리 계산해 둔다."""
    if not app.demo:
        app.full(load_source())
        app.save()
        print(app.job["text"])
    os.makedirs(out, exist_ok=True)
    stamp, keep = now().strftime("%Y%m%d%H%M"), app.cfg
    data = {"state": {**app.state(), "job": {"running": False, "text": "", "error": ""}}, "scan": {}, "backtest": {}}
    score = {}
    for m in (4, 5, 6, 7):
        app.cfg = {**keep, "min_pass": m}
        data["scan"][m] = [app.scan(i) for i in range(6)]
        data["backtest"][m] = app.backtest()
        for s in data["scan"][m]:
            for r in s["rows"]:
                score[r["code"]] = max(score.get(r["code"], 0), r["n"])
    app.cfg = keep
    news = {c for c in sorted(score, key=lambda c: -score[c])[:60]}     # 뉴스는 점수 높은 60종목만
    App.write(os.path.join(out, "data.json"), data)
    for c in score:
        App.write(os.path.join(out, f"r{c}.json"), app.report(c, c in news))
    with open(os.path.join(out, "index.html"), "w", encoding="utf-8") as f:
        f.write(PAGE.replace("/*STATIC*/null", f'"{stamp}"').replace("<title>", '<meta name="robots" content="noindex"><title>', 1))
    print(f"웹페이지 저장: {out} · 리포트 {len(score)}개")


def make_handler(app):
    class H(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def send(self, obj, code=200, ctype="application/json; charset=utf-8"):
            body = obj.encode() if isinstance(obj, str) else json.dumps(obj, ensure_ascii=False).encode()
            self.send_response(code)
            for k, v in (("Content-Type", ctype), ("Content-Length", str(len(body))), ("Cache-Control", "no-store"),
                         ("X-Content-Type-Options", "nosniff"), ("X-Frame-Options", "DENY")):
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(body)

        def allowed(self):           # 다른 웹사이트가 이 프로그램을 몰래 부르지 못하게 막는다
            host = (self.headers.get("Host") or "").rsplit(":", 1)[0]
            if host == "localhost":
                return True
            try:
                ipaddress.ip_address(host)
                return True
            except ValueError:
                return False

        def handle_req(self, fn):
            try:
                if not self.allowed():
                    return self.send({"error": "허용되지 않은 주소"}, 403)
                fn()
            except (BrokenPipeError, ConnectionResetError):
                pass
            except (KeyError, IndexError):
                self.send({"error": "찾을 수 없습니다"}, 404)
            except ValueError as e:
                self.send({"error": str(e)}, 400)
            except Exception as e:
                self.send({"error": f"{type(e).__name__}: {e}"}, 500)

        def do_GET(self):
            u = urllib.parse.urlparse(self.path)
            q = dict(urllib.parse.parse_qsl(u.query))

            def go():
                if u.path == "/":
                    self.send(PAGE, ctype="text/html; charset=utf-8")
                elif u.path == "/api/state":
                    self.send(app.state())
                elif u.path == "/api/scan":
                    self.send(app.scan(min(5, max(0, int(q.get("back", 0))))))
                elif u.path == "/api/report":
                    self.send(app.report(q["code"]))
                elif u.path == "/api/backtest":
                    self.send(app.backtest())
                else:
                    self.send({"error": "없는 주소"}, 404)
            self.handle_req(go)

        def do_POST(self):
            def go():
                if self.headers.get("X-Scanner") != "1":
                    return self.send({"error": "허용되지 않은 요청"}, 403)
                d = json.loads(self.rfile.read(min(10000, int(self.headers.get("Content-Length") or 0))) or b"{}")
                if self.path == "/api/update":
                    self.send({"started": app.start("full" if d.get("kind") == "full" else "quick")})
                elif self.path == "/api/config":
                    app.set_cfg(d)
                    self.send({"ok": True})
                else:
                    self.send({"error": "없는 주소"}, 404)
            self.handle_req(go)
    return H


def check():
    bad = 0
    try:
        snap = load_source()
    except RuntimeError as e:
        print("실패 ", e)
        return 1

    def listing():
        s = snap.marcap("KOSPI", verbose=0).iloc[0]
        return f"1위 {s['종목명']} {s['현재가']:,.0f}원"
    tests = [("종목 목록", listing),
             ("일봉", lambda: "마지막 봉 {0[0]} 종가 {0[4]:,.0f}".format(fetch_bars(snap, "005930")[-1])),
             ("기관·외국인", lambda: "최근 {0[0]} 기관 {0[1][0]:,} 외국인 {0[1][1]:,}".format(sorted(fetch_flows(snap, "005930", 5).items())[-1])),
             ("뉴스", lambda: f"{len(fetch_news('삼성전자'))}건")]
    for name, fn in tests:
        try:
            print("정상 ", name, "-", fn())
        except Exception as e:
            bad = 1
            print("실패 ", name, "-", type(e).__name__, str(e)[:200])
    print("\n실패한 항목이 있으면 위 내용을 그대로 복사해 Claude에게 붙여 넣으세요." if bad else "\n모두 정상입니다. python scanner.py 로 실행하세요.")
    return bad


def main():
    ap = argparse.ArgumentParser(description="종가 수급 스캐너")
    ap.add_argument("--demo", action="store_true", help="가상 종목으로 화면 체험")
    ap.add_argument("--check", action="store_true", help="데이터 수신 점검")
    ap.add_argument("--lan", action="store_true", help="같은 와이파이의 다른 기기에서도 접속 허용")
    ap.add_argument("--export", metavar="폴더", help="설치 없이 여는 웹페이지 파일 만들기")
    ap.add_argument("--port", type=int, default=8787)
    ap.add_argument("--no-browser", action="store_true")
    a = ap.parse_args()
    if a.check:
        sys.exit(check())
    app = App(a.demo)
    if a.export:
        try:
            return export(app, a.export)
        except RuntimeError as e:
            sys.exit(f"실패: {e}")
    try:
        srv = ThreadingHTTPServer(("0.0.0.0" if a.lan else "127.0.0.1", a.port), make_handler(app))
    except OSError:
        sys.exit(f"{a.port}번 포트를 쓸 수 없습니다. 이미 켜져 있는지 확인하거나 --port 8790 처럼 바꿔 주세요.")
    url = f"http://127.0.0.1:{a.port}"
    print(f"종가 수급 스캐너 실행 중: {url}\n끄려면 Ctrl+C")
    if a.lan:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(("8.8.8.8", 80))
            print(f"휴대폰에서: http://{s.getsockname()[0]}:{a.port} (같은 와이파이, 집에서만 사용하세요)")
            s.close()
        except OSError:
            pass
    if not a.no_browser:
        webbrowser.open(url)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
