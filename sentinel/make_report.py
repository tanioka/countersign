#!/usr/bin/env python3
"""Sign Sentinel の検証レポートを 1 枚の HTML に書く。 python3 sentinel/make_report.py [-o report.html]
判定 judge.sn(純粋な関数)について、ソース・SIR・AArch64 の命令・試験の結果(入力の全数)・保証の範囲を並べる。
試験は 4 つの道で同じ答えかを見る: 手計算の基準(Python)・インタープリタ(既定)・インタープリタ(--strict)・コンパイルした AArch64(--strict、SIR 経由。qemu-aarch64 で実行)。"""
import sys, os, re, html, subprocess, tempfile, shutil, datetime
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT); sys.setrecursionlimit(20000)
SIGN = os.path.join(ROOT, "sign.py")
LO, HI = -6000, 10000                          # 温度 ×100 を、-60.00〜100.00 ℃ の全部(16001 通り)
LIMITS = [-4001, -4000, -3999, -1, 0, 2500, 2999, 3000, 3001, 8499, 8500, 8501, 9000, 100000, -100000, 10**15, -10**15]   # インタープリタで見るしきい値(×100)。境目・範囲の外・桁の大きい値
M = 1000000007
def score_closed(l):                           # しきい値 l の 1 本分の和を、式で求める(数え上げではなく等差数列の和。判定とは別の道で、基準になる)
    def S(a, b): return 0 if a > b else (b - a + 1) * (a + b + 12002) // 2            # Σ (t + 6001), t = a..b
    a1 = max(l + 1, -4000)                                                           # 1(しきい値超え)は、-4000..8500 のうち t > l
    n1 = max(0, 8500 - a1 + 1); n2 = (-4001 - LO + 1) + (HI - 8501 + 1)
    return S(a1, 8500) + 2 * (S(LO, -4001) + S(8501, HI)) + n1 * 10**9 + n2 * 10**14
def oracle_all(llo, lhi):                      # 全しきい値を畳んだ値(Sign の sweepall と同じ畳み方)
    c = 0
    for l in range(llo, lhi + 1): c = (c * 31 + score_closed(l) % M) % M
    return c

def score2_closed(l):                          # 2 つ目の畳み方の、しきい値 l の 1 本分の和(平方和の公式。1 つ目とは重み・割る数・掛ける数が全部違う)
    def Q(a, b):                                                                     # Σ u*u, u = t + 6001, t = a..b
        if a > b: return 0
        f = lambda n: n * (n + 1) * (2 * n + 1) // 6
        return f(b + 6001) - f(a + 6000)
    a1 = max(l + 1, -4000); n1 = max(0, 8500 - a1 + 1); n2 = (-4001 - LO + 1) + (HI - 8501 + 1)
    return Q(a1, 8500) + 3 * n1 + 5 * (Q(LO, -4001) + Q(8501, HI)) + 11 * n2
def oracle_all2(llo, lhi):
    c = 0
    for l in range(llo, lhi + 1): c = (c * 37 + score2_closed(l) % 998244353) % 998244353
    return c

def oracle(t, limit):                          # 手計算の基準(仕様の文章どおり。Sign には依らない)
    return 2 if t < -4000 or t > 8500 else 1 if t > limit else 0
def oracle_sweep(limit):
    n = [0, 0, 0]; w = 0
    for t in range(LO, HI + 1):
        r = oracle(t, limit); n[r] += 1; w += r * (t + 6001) if r == 1 else r * (t + 6001)
    return w + n[1] * 10**9 + n[2] * 10**14

def run(cmd, **kw): return subprocess.run(cmd, capture_output=True, text=True, timeout=300, **kw)
def refusal(r):                                # 断りの 1 行(その下に、断った所と直し方の行が続く)
    ls = r.stderr.strip().splitlines() or [""]; return next((l for l in ls if "出せません: " in l), ls[-1])[:160]
class Engines:
    def __init__(self, tmp): self.tmp = tmp; self.qemu = shutil.which("qemu-aarch64"); shutil.copy(os.path.join(ROOT, "std.sn"), tmp)       # 取り込みは、ファイルのあるフォルダから探す
    def make(self, name, body, src_file):
        p = os.path.join(self.tmp, name + ".sn"); open(p, "w", encoding="utf-8").write(open(src_file, encoding="utf-8").read() + "\n" + body + "\n"); return p
    def interp(self, p, strict):
        # --strict のファイルは、定義でない行の値を表示しない(V9)。println_int で出すので、標準の定義(std.sn)を取り込んだ別の写しで動かす
        if strict: q = p[:-3] + "_s.sn"; open(q, "w", encoding="utf-8").write("`std.sn`@~\n" + open(p, encoding="utf-8").read()); p = q
        r = run([sys.executable, SIGN] + (["--strict"] if strict else []) + [p])
        return (r.stdout.strip().splitlines() or [""])[0] if r.returncode == 0 else "エラー: " + r.stderr[-200:]
    def aarch64(self, p, extra=(), timeout=300):
        if not self.qemu: return None
        elf = p[:-3] + ".elf"; r = run([sys.executable, SIGN, "--asm", "--strict", "--via-sir"] + list(extra) + [p, "--elf=" + elf])
        if r.returncode != 0: return "出せません: " + refusal(r)
        via = "SIR 経由で出します" in r.stderr
        q = subprocess.run([self.qemu, elf], capture_output=True, text=True, timeout=timeout); return ((q.stdout.strip().splitlines() or [""])[-1], via)

    def aarch64_lines(self, p, timeout=600):
        """機械語を走らせて、出力の全部の行を返す((行のリスト, SIR 経由か)。出せなければ文字列)。"""
        if not self.qemu: return None
        elf = p[:-3] + ".elf"; r = run([sys.executable, SIGN, "--asm", "--strict", "--via-sir", p, "--elf=" + elf])
        if r.returncode != 0: return "出せません: " + refusal(r)
        q = subprocess.run([self.qemu, elf], capture_output=True, text=True, timeout=timeout)
        return (q.stdout.strip().splitlines(), "SIR 経由で出します" in r.stderr)

def sir_text(src):
    import sign_interp, sign_sir
    f, top = sign_sir.lower(sign_interp.parse_source(src))
    def ex(e, ind=0):
        k = e[0]
        if k == "int": return str(e[1])
        if k == "var": return e[1]
        if k in ("op", "cmp"): return "(%s %s %s)" % (ex(e[2]), e[1], ex(e[3]))
        return str(e)
    params, body = f["judge"]
    out = ["judge(%s) =" % ", ".join(params)]
    for cond, val in body[1]:
        out.append("    %s -> %s" % (ex(cond) if cond else "(それ以外)", ex(val)))
    return "\n".join(out), sorted(f)

def asm_of(src, tmp):
    p = os.path.join(tmp, "a.sn"); open(p, "w", encoding="utf-8").write(src + "\n(println_int (judge 3000 3000))\n")
    out = os.path.join(tmp, "a.s"); r = run([sys.executable, SIGN, "--asm", "--strict", "--via-sir", p, "--target=linux", "-o", out])
    s = open(out, encoding="utf-8").read(); m = re.search(r"^judge:\n(.*?)(?=^\w[\w.]*:\n)", s, re.M | re.S)
    body = m.group(1) if m else "(取り出せませんでした)"; body = body[:body.index("\tret\n") + 5] if "\tret\n" in body else body
    return "judge:\n" + body, len(s.splitlines()), "SIR 経由で出します" in r.stderr

def _n(x): return str(x) if x >= 0 else "(0 - %d)" % -x
def boundary_points(l): return (-4001, -4000, l - 1, l, l + 1, 8500, 8501)           # 判定が変わりうる 7 点(judge.sn の code と同じ並び)
def boundary_program(src_file):
    """全しきい値 LO..HI の境目 7 点の判定を、1 点ずつ取り出せる形で出すプログラム。judge.sn の pack5(5 本のしきい値 × 7 点を 3 進の桁に詰める: 2187^5 < 2^63)を、5 本おきに 1 行ずつ印字する。
    複数行の印字は std.sn の println_int が要り、SIR には下げられない(ふつうの道で出る)。最後の値だけを印字する形(SIR 経由で出る全数の試験)とは別の道になる"""
    drv = ("bnd : l hi ?\n\tl > hi : 0\n\tseq2 (println_int (pack5 l)) (bnd (l + 5) hi)\n\n(bnd %s %d)\n" % (_n(LO), HI))
    return "`std.sn`@~\n" + open(src_file, encoding="utf-8").read().rstrip() + "\n\n" + drv
def boundary_check(out_lines):
    """出力 1 行 = しきい値 5 本分。全部の点の判定を 1 点ずつ基準(oracle)と比べる。(比べた点の数, 食い違いの最初の数件) を返す"""
    n = 0; bad = []; exp_lines = (HI - LO + 1 + 4) // 5
    if len(out_lines) != exp_lines: return 0, ["出力の行数が違う: %d 行(期待 %d 行)" % (len(out_lines), exp_lines)]
    for k, ln in enumerate(out_lines):
        try: v = int(ln)
        except ValueError: return n, ["数でない行: %r" % ln[:60]]
        for l in range(LO + 5 * k, min(LO + 5 * k + 5, HI + 1)):
            c = v % 2187; v //= 2187
            for t in boundary_points(l):
                r = c % 3; c //= 3; n += 1
                if r != oracle(t, l) and len(bad) < 5: bad.append("t=%d, しきい値=%d: 出力 %d、基準 %d" % (t, l, r, oracle(t, l)))
    return n, bad

def oracle_bhash():
    """judge.sn の bhash と同じ畳みを、手計算の基準(oracle)だけで計算する。"""
    c = 0
    for l in range(LO, HI + 1, 5):
        v = 0
        for j in range(4, -1, -1):
            d = 0
            for r in reversed([oracle(t, l + j) for t in boundary_points(l + j)]): d = d * 3 + r
            v = v * 2187 + d
        c = (c * 1000003 + v % 998244353) % 998244353
    return c

def stages(eng, src_file, tmp, all_opt=None, all_opt2=None):
    """純粋関数 → SIR → 最適化後の機械語 → 観測結果、の各段の結果を (段, 結果, 詳細) で返す。断った段も、断った理由を必ず書く(結果は ok / 断り / 未実施)。
    観測の入力は、判定の全数のうち sweep(しきい値 3000)1 本と境目 1 点。最適化の段は、--no-opt の機械語と既定の機械語が同じ答えを出すかで見る。"""
    out = []; src = open(src_file, encoding="utf-8").read()
    try:
        import sign_interp, sign_sir
        sign_interp.parse_source(src); out.append(("1. 読む(構文・解決)", "ok", "judge.sn を読めた"))
    except BaseException as ex:
        return out + [("1. 読む(構文・解決)", "断り", str(ex)[:160])]
    try:
        f, top = sign_sir.lower(sign_interp.parse_source(src)); out.append(("2. SIR へ下げる", "ok", "下げられた関数: " + ", ".join(sorted(f))))
    except BaseException as ex:
        out.append(("2. SIR へ下げる", "断り", str(ex)[:160]))
    p = eng.make("stg", "(println_int (sweep (0 - 6000) 10000 3000))", src_file); want = str(oracle_sweep(3000))
    res = {}
    for tag, extra in (("opt", []), ("noopt", ["--no-opt"])):
        elf = p[:-3] + "_" + tag + ".elf"
        r = run([sys.executable, SIGN, "--asm", "--strict", "--via-sir"] + extra + [p, "--elf=" + elf])
        via = "SIR 経由で出します" in r.stderr
        res[tag] = (r.returncode, via, refusal(r) if r.returncode else "", elf)
    rc, via, why, _ = res["opt"]
    if rc: out.append(("3. SIR 経由の機械語", "断り", "出せません: " + why))
    elif not via: out.append(("3. SIR 経由の機械語", "断り", "SIR の道が断り、ふつうの道(旧経路)に降りた"))
    else: out.append(("3. SIR 経由の機械語", "ok", "SIR 経由で出した"))
    if not eng.qemu:
        out.append(("4. 最適化(あり = なし)", "未実施", "qemu-aarch64 が無い")); out.append(("5. 観測(機械語の実行の答え = 基準)", "未実施", "qemu-aarch64 が無い")); return out
    got = {}
    for tag in ("opt", "noopt"):
        if res[tag][0]: got[tag] = None; continue
        q = run([eng.qemu, res[tag][3]]); got[tag] = (q.stdout.strip().splitlines() or [""])[-1]
    if got["opt"] is None or got["noopt"] is None: out.append(("4. 最適化(あり = なし)", "断り", "どちらかの機械語が出せなかった: 最適化あり=%s、なし=%s" % ("出せた" if got["opt"] is not None else "断り", "出せた" if got["noopt"] is not None else "断り")))
    else: out.append(("4. 最適化(あり = なし)", "ok" if got["opt"] == got["noopt"] else "不一致", "あり=%s、なし=%s" % (got["opt"], got["noopt"])))
    if all_opt is not None and got["opt"] is not None and got["noopt"] is not None:
        # 全数: しきい値のすべて × 温度のすべて(2 億 5603 万組)を、最適化なしの機械語でも走らせ、最適化あり(all_opt)・式の基準と比べる。
        # 畳んだ値の比べ(個々の判定の一致の証明ではない)。最適化なしは遅いので、待つ時間の上限を長く取る
        pa = eng.make("allno", "(println_int (sweepall (0 - 6000) 10000 (0 - 6000) 10000))", src_file); want_all = str(oracle_all(LO, HI))
        try: n = eng.aarch64(pa, ["--no-opt"], timeout=1800)
        except subprocess.TimeoutExpired: n = "時間切れ(1800 秒)"
        nv = n[0] if isinstance(n, tuple) else n
        if not isinstance(n, tuple): out.append(("4b. 最適化(あり = なし)の全数", "断り", "最適化なしの全数が走らなかった: " + str(nv)))
        else: out.append(("4b. 最適化(あり = なし)の全数(%s 組の畳んだ値)" % format((HI - LO + 1) ** 2, ","), "ok" if nv == all_opt == want_all else "不一致", "なし=%s、あり=%s、基準=%s" % (nv, all_opt, want_all)))
    if all_opt2 is not None and got["opt"] is not None and got["noopt"] is not None:
        # 2 つ目の畳み方(重み・割る数・掛ける数が 1 つ目と全部違う)でも、同じ全数を、あり・なし・式の基準で比べる。1 つ目と偶然に同時に一致する見込みを、さらに下げる
        pb = eng.make("allbno", "(println_int (sweepallb (0 - 6000) 10000 (0 - 6000) 10000))", src_file); want2 = str(oracle_all2(LO, HI))
        try: n2 = eng.aarch64(pb, ["--no-opt"], timeout=1800)
        except subprocess.TimeoutExpired: n2 = "時間切れ(1800 秒)"
        nv2 = n2[0] if isinstance(n2, tuple) else n2
        if not isinstance(n2, tuple): out.append(("4c. 2 つ目の畳み方での全数", "断り", "最適化なしの全数が走らなかった: " + str(nv2)))
        else: out.append(("4c. 2 つ目の畳み方での全数(あり = なし = 基準)", "ok" if nv2 == all_opt2 == want2 else "不一致", "なし=%s、あり=%s、基準=%s" % (nv2, all_opt2, want2)))
    if got["opt"] is not None:
        # 全しきい値の境目 112,007 点: 機械語は 1 つの値しか印字しない(SIR 経由は最後の値だけ、複数行は装置への書き込みで qemu-user では出ない)ので、
        # 5 本ずつの pack5 を順に混ぜる回し掛けの畳み(bhash)を 1 つ印字する。1 点でも違えば、この値がほぼ確実に変わる(順序も効く)。あり・なし・基準を比べる
        pbh = eng.make("bhash", "(println_int (bhash (0 - 6000) 10000))", src_file); wantb = str(oracle_bhash())
        try: bo = eng.aarch64(pbh, timeout=1800); bn = eng.aarch64(pbh, ["--no-opt"], timeout=1800)
        except subprocess.TimeoutExpired: bo = bn = "時間切れ(1800 秒)"
        if not isinstance(bo, tuple) or not isinstance(bn, tuple): out.append(("4d. 全しきい値の境目の 112,007 点(順序を効かせた畳み)", "断り", str(bo if not isinstance(bo, tuple) else bn)))
        else: out.append(("4d. 全しきい値の境目の 112,007 点(順序を効かせた畳み: あり = なし = 基準)", "ok" if bo[0] == bn[0] == wantb else "不一致", "なし=%s、あり=%s、基準=%s" % (bn[0], bo[0], wantb)))
    if got["opt"] is None: out.append(("5. 観測(機械語の実行の答え = 基準)", "断り", "機械語が出せなかった"))
    else: out.append(("5. 観測(機械語の実行の答え = 基準)", "ok" if got["opt"] == want else "不一致", "実行 %s、基準 %s" % (got["opt"], want)))
    return out

def build(out_path):
    src_file = os.path.join(HERE, "judge.sn"); src = open(src_file, encoding="utf-8").read()
    judge_only = src[:src.index("`Test driver")].rstrip()
    assert all(score_closed(l) == oracle_sweep(l) for l in (-7000, -4001, -4000, 0, 3000, 8499, 8500, 10001, 10**15)), "基準の式が数え上げと合わない"
    tmp = tempfile.mkdtemp(); eng = Engines(tmp); rows = []; all_ok = True
    for L in LIMITS:                                              # 全数の試験
        p = eng.make("sw%d" % (L + 10000), "(println_int (sweep (0 - 6000) 10000 %s))" % (L if L >= 0 else "(0 - %d)" % -L), src_file)
        want = str(oracle_sweep(L)); a = eng.interp(p, False); b = eng.interp(p, True); c = eng.aarch64(p)
        cc = c[0] if isinstance(c, tuple) else c
        ok = (a == want, b == want, cc == want if c is not None else None); all_ok &= all(x is not False for x in ok)
        rows.append((L, want, a, b, cc, ok, (c[1] if isinstance(c, tuple) else None) if c is not None else "none"))
    # 全しきい値(LO..HI のすべて)× 全温度(LO..HI のすべて)。機械語だけ(インタープリタでは時間がかかりすぎる)
    NL = HI - LO + 1
    pa = eng.make("all", "(println_int (sweepall (0 - 6000) 10000 (0 - 6000) 10000))", src_file); want_all = str(oracle_all(LO, HI)); ca = eng.aarch64(pa)
    all_res = (want_all, ca[0] if isinstance(ca, tuple) else ca, (ca[0] == want_all) if isinstance(ca, tuple) else None)
    all_ok &= all_res[2] is not False
    pb = eng.make("allb", "(println_int (sweepallb (0 - 6000) 10000 (0 - 6000) 10000))", src_file); want_all2 = str(oracle_all2(LO, HI)); cb = eng.aarch64(pb)
    all_res2 = (want_all2, cb[0] if isinstance(cb, tuple) else cb, (cb[0] == want_all2) if isinstance(cb, tuple) else None)
    all_ok &= all_res2[2] is not False
    cases = []                                                    # 境目の 1 点ずつ
    for t in (-4001, -4000, -3999, 2999, 3000, 3001, 8499, 8500, 8501):
        body = "(println_int (judge %s 3000))" % (t if t >= 0 else "(0 - %d)" % -t)
        p = eng.make("c%d" % (t + 10000), body, src_file); want = str(oracle(t, 3000))
        a = eng.interp(p, False); c = eng.aarch64(p); cc = c[0] if isinstance(c, tuple) else c
        cases.append((t, want, a, cc, a == want and (cc == want or c is None))); all_ok &= cases[-1][4]
    # 検査が働くことの証拠: 判定を 1 つだけ壊した版(> を >=)を同じ全数試験にかける。壊した版は保存せず、/tmp の中だけ
    mut = src.replace("t > limit : 1", "t >= limit : 1", 1); assert mut != src
    mf = os.path.join(tmp, "mut.sn"); open(mf, "w", encoding="utf-8").write(mut)
    mp = eng.make("mutsw", "(println_int (sweep (0 - 6000) 10000 3000))", mf); mres = eng.interp(mp, False); mwant = str(oracle_sweep(3000)); detected = mres != mwant
    all_ok &= detected
    stg = stages(eng, src_file, tmp, all_res[1] if all_res[2] is not None else None, all_res2[1] if all_res2[2] is not None else None); all_ok &= all(r[1] != "不一致" for r in stg)
    sir, funcs = sir_text(src); asm, asm_lines, via = asm_of(src, tmp)
    shutil.rmtree(tmp, ignore_errors=True)
    e = html.escape
    def okmark(b): return '<span class="none">未実施(qemu-aarch64 が無い)</span>' if b is None else '<span class="ok">一致</span>' if b else '<span class="ng">不一致</span>'
    trs = "".join("<tr><td>%d (%.2f ℃)</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (L, L / 100, okmark(o[0]), okmark(o[1]), okmark(o[2]), "(qemu が無いので機械語は未実施)" if v == "none" else "SIR 経由" if v else "旧経路") for L, w, a, b, cc, o, v in rows)
    ctr = "".join("<tr><td>%d</td><td>%d</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (t, 3000, {"0": "0 正常", "1": "1 しきい値超え", "2": "2 センサー故障"}[w], a, cc) for t, w, a, cc, ok in cases)
    cls = {"ok": "ok", "断り": "none", "未実施": "none", "不一致": "ng"}
    stg_rows = "".join('<tr><td>%s</td><td><span class="%s">%s</span></td><td>%s</td></tr>' % (e(a), cls[b], b, e(c)) for a, b, c in stg)
    doc = f"""<!doctype html><meta charset="utf-8"><title>Sign Sentinel 検証レポート</title>
<style>body{{font:15px/1.7 system-ui,sans-serif;max-width:900px;margin:2em auto;padding:0 1em;color:#222}}h1{{font-size:1.5em}}h2{{margin-top:2em;border-bottom:2px solid #ddd}}pre{{background:#f6f8fa;padding:.8em;overflow:auto;font-size:13px}}table{{border-collapse:collapse}}td,th{{border:1px solid #ccc;padding:.3em .7em}}.ok{{color:#0a7d2c;font-weight:bold}}.ng{{color:#c00;font-weight:bold}}.box{{border:1px solid #ccc;padding:.5em 1em;margin:.5em 0}}.proved{{border-left:6px solid #0a7d2c}}.tested{{border-left:6px solid #d89b00}}.none{{border-left:6px solid #c00}}</style>
<h1>Sign Sentinel 検証レポート: 警報の判定 <code>judge</code></h1>
<p>{datetime.date.today()} 作成。 判定ロジック(<code>sentinel/judge.sn</code>)だけを対象にします。装置(I2C・GPIO・SQLite・MQTT)を触る部分は含みません。 総合: <b>{'すべて一致' if all_ok else '<span class="ng">不一致あり</span>'}</b></p>
<h2>1. Sign のソース</h2><pre>{e(judge_only)}</pre>
<p>温度は ×100 の整数です。AHT25 は -40〜85 ℃ を測るので、それを外れた値は温度ではなくセンサーの故障として <code>2</code> を返します。</p>
<h2>2. SIR(strict の正規化中間表現)</h2><pre>{e(sir)}</pre>
<p>SIR に下げられた関数: {e(', '.join(funcs))}。 SIR は実装(countersign)が作った中間表現で、仕様の定めではありません。意味は仕様(value_spec V5・V10 など)に合わせてあります。</p>
<h2>3. 生成した AArch64 の命令(<code>judge</code> だけ)</h2><pre>{e(asm)}</pre>
<p>生成の道: {'<span class="ok">SIR 経由</span>(--strict --via-sir)' if via else '<span class="ng">旧経路</span>'}。全体は {asm_lines} 行(実行時ライブラリを含む)。 <code>-4000</code> の計算で、溢れたら <code>__</code> にする命令(<code>csel … vs</code>)が入っていることが分かります。</p>
<h2>4. 試験の結果(入力の全数)</h2>
<p>温度 {LO}〜{HI}(= {LO/100:.2f}〜{HI/100:.2f} ℃)の <b>{HI-LO+1} 通りすべて</b>を、下の {len(LIMITS)} 通りのしきい値(境目の前後・範囲の外・桁の大きい値)ごとに判定し、(1 の個数・2 の個数・重みつきの和)を 1 つの整数にまとめて、手計算の基準(Python)と照らしました。</p>
<table><tr><th>しきい値(×100)</th><th>インタープリタ(既定)</th><th>インタープリタ(--strict)</th><th>AArch64(qemu)</th><th>機械語の生成の道</th></tr>{trs}</table>
<h3>しきい値のすべて × 温度のすべて(AArch64)</h3>
<p>しきい値も {LO}〜{HI} の<b>{NL} 通りすべて</b>、温度も {NL} 通りすべて(= <b>{NL*NL:,} 通り</b>の判定)を、コンパイルした AArch64 の機械語 1 本で走らせ、しきい値ごとの結果を 1 つの値に畳んで(<code>c = (c*31 + 1本分の和 % 1000000007) % 1000000007</code>)、式で求めた基準と照らしました: {okmark(all_res[2])}(基準 {all_res[0]} / 機械語 {e(str(all_res[1]))})。インタープリタでは時間がかかりすぎるので、上の表の {len(LIMITS)} 通りのしきい値だけです。</p>
<p><b>2 つ目の畳み方</b>(重み・掛ける数・割る数が 1 つ目と全部違う: 判定ごとの重みは 0 → 0、1 → u²+3、2 → 5u²+11(u = t + 6001)、しきい値の畳みは <code>c = (c*37 + 1本分の和 % 998244353) % 998244353</code>)でも同じ全数を走らせ、平方和の公式の基準と照らしました: {okmark(all_res2[2])}(基準 {all_res2[0]} / 機械語 {e(str(all_res2[1]))})。2 つの畳み方が偶然に同時に一致する見込みは小さくなりますが、個々の判定が全部一致した証明ではありません。</p>
<h3>境目の 1 点ずつ(しきい値 3000 = 30.00 ℃)</h3>
<table><tr><th>温度(×100)</th><th>しきい値</th><th>正しい答え(基準)</th><th>インタープリタ</th><th>AArch64(qemu)</th></tr>{ctr}</table>
<h3>この試験が働くことの確認</h3>
<p>判定を 1 つだけ壊した版(<code>t &gt; limit</code> を <code>t &gt;= limit</code> に)を、同じ全数試験にかけました: <b>{'検出できました(基準と一致せず)' if detected else '<span class="ng">検出できませんでした</span>'}</b>(壊した版は保存していません)。</p>
<h2>4b. 段ごとの報告(純粋関数 → SIR → 最適化後の AArch64 → 観測結果)</h2>
<p>各段の結果です。<b>断った段も、断った理由と一緒にここに出します</b>(「断り」は不一致ではなく、その段で出せなかった・降りた印。「未実施」は、その段を動かす道具が無くて走らせなかった印)。</p>
<table><tr><th>段</th><th>結果</th><th>詳細</th></tr>{stg_rows}</table>
<h2>5. 保証の範囲(正直な一覧)</h2>
<div class="box proved"><b>Lean で証明してあること</b>(公理は propext・Classical.choice・Quot.sound のみ、<code>sorry</code> なし)
<ul><li>SIR の部分言語(整数式・条件・枝・呼び)から機械語への<b>翻訳の模型</b>(<code>formal/lean/SirZT.lean</code> の <code>compileR</code>)が意味を保つこと。実引数が <code>!_</code> でない範囲の整数であることが前提です。</li>
<li>最適化なし(<code>--no-peephole --no-opt --no-range</code>)で出した <code>judge</code> の命令列は、関数全体で模型の翻訳と一字一句同じです(<code>test_sentinel_lean.py</code>、CI で毎回)。なので、上の定理がこの命令列に当てはまります。</li>
<li>既定の出力(最適化あり)では、<code>judge</code> を変えた最適化の段(avail・dce・sched)の前後を、Lean で検証した検査器が通しています(同じ試験)。</li></ul></div>
<div class="box tested"><b>試験で確かめたこと</b>(証明ではありません)
<ul><li>温度 {LO}〜{HI} の全数 × しきい値 {len(LIMITS)} 通り(境目の前後・範囲の外・±10<sup>15</sup>)で、手計算の基準・インタープリタ(2 つの読み)・AArch64 が一致。</li>
<li>しきい値 {LO}〜{HI} のすべて × 温度のすべて(= {NL*NL:,} 通り)で、AArch64 が式で求めた基準と一致(インタープリタは時間がかかりすぎるので、これは見ていません)。</li>
<li>しきい値 {LO}〜{HI} の<b>すべて</b>について、判定が変わりうる 7 点(温度 -4001・-4000・しきい値-1・しきい値・しきい値+1・8500・8501)を、<b>畳まずに 1 点ずつ</b>({16001*7:,} 点)、インタープリタ(strict)の出力と手計算の基準で照合(<code>test_sentinel.py</code>)。機械語は 1 つの値しか印字できません(SIR 経由は最後の値だけ。複数行は装置への書き込みで qemu-user では出ない)。そこで段 4d で、この 112,007 点を<b>順序を効かせた畳み</b>(5 本ずつの pack5 を回し掛けで混ぜる)にして 1 つ印字し、基準と比べます。1 点ずつ見ているわけではありませんが、1 点でも違えば値がほぼ確実に変わります。</li>
<li>温度が {LO}〜{HI} の外の値と、しきい値が ±10<sup>15</sup> を越える値は、全数では見ていません。</li>
<li>既定の出力では、最適化の前の段の値域の解析が <code>0 - 4000</code> の溢れの検査を省きます。この解析は証明の外なので、既定の命令列を端から端まで証明したとは言えません。</li></ul></div>
<div class="box none"><b>この判定の保証の外</b>
<ul><li>装置を触る部分(AHT25 の読み出し、GPIO、SQLite、MQTT)。インタープリタでの動作だけで、SIR・Lean の範囲に入っていません。<code>iot_demo.sn</code> 全体は <code>--asm --strict --charset=utf32</code>(SIR を通らない別の道)で機械語に出せ、偽の装置で処理系と同じ振る舞いをすることを試験で確かめていますが、<code>--via-sir</code> では SIR がメモリ(<code>#</code>・<code>@</code>)・装置・日本語の文字列を扱えないため、SIR を通らない道のままです。</li>
<li>「Sign 言語仕様そのものの証明」ではありません。SIR の部分言語の模型と、検査器が通した組についてだけです。</li>
<li>環境の約束(証明で消せないもの): 呼び先が <code>x19</code> 以降を保つこと、スタックの上限など。</li>
<li>センサーの値そのものの正しさ(AHT25 の誤差・故障の検出の網羅)は、この判定が受け取る値より前の話です。</li></ul></div>
"""
    open(out_path, "w", encoding="utf-8").write(doc)
    return all_ok

if __name__ == "__main__":
    out = os.path.join(HERE, "report.html")
    if "-o" in sys.argv: out = sys.argv[sys.argv.index("-o") + 1]
    ok = build(out); print(("書きました: " + out + ("(すべて一致)" if ok else "(不一致あり)")))
    sys.exit(0 if ok else 1)
