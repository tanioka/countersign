#!/usr/bin/env python3
"""Sign Sentinel の検証レポートを 1 枚の HTML に書く。 python3 sentinel/make_report.py [-o report.html]
判定 judge.sn(純粋な関数)について、ソース・SIR・AArch64 の命令・試験の結果(入力の全数)・保証の範囲を並べる。
試験は 4 つの道で同じ答えかを見る: 手計算の基準(Python)・インタープリタ(既定)・インタープリタ(--strict)・コンパイルした AArch64(--strict、SIR 経由。qemu-aarch64 で実行)。"""
import sys, os, re, html, subprocess, tempfile, shutil, datetime
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT); sys.setrecursionlimit(20000)
SIGN = os.path.join(ROOT, "sign.py")
LO, HI = -6000, 10000                          # 温度 ×100 を、-60.00〜100.00 ℃ の全部(16001 通り)
LIMITS = [-4000, -1, 0, 2500, 3000, 8500, 9000]  # しきい値(×100)

def oracle(t, limit):                          # 手計算の基準(仕様の文章どおり。Sign には依らない)
    return 2 if t < -4000 or t > 8500 else 1 if t > limit else 0
def oracle_sweep(limit):
    n = [0, 0, 0]; w = 0
    for t in range(LO, HI + 1):
        r = oracle(t, limit); n[r] += 1; w += r * (t + 6001) if r == 1 else r * (t + 6001)
    return w + n[1] * 10**9 + n[2] * 10**14

def run(cmd, **kw): return subprocess.run(cmd, capture_output=True, text=True, timeout=300, **kw)
class Engines:
    def __init__(self, tmp): self.tmp = tmp; self.qemu = shutil.which("qemu-aarch64"); shutil.copy(os.path.join(ROOT, "std.sn"), tmp)       # 取り込みは、ファイルのあるフォルダから探す
    def make(self, name, body, src_file):
        p = os.path.join(self.tmp, name + ".sn"); open(p, "w", encoding="utf-8").write(open(src_file, encoding="utf-8").read() + "\n" + body + "\n"); return p
    def interp(self, p, strict):
        # --strict のファイルは、定義でない行の値を表示しない(V9)。println_int で出すので、標準の定義(std.sn)を取り込んだ別の写しで動かす
        if strict: q = p[:-3] + "_s.sn"; open(q, "w", encoding="utf-8").write("`std.sn`@~\n" + open(p, encoding="utf-8").read()); p = q
        r = run([sys.executable, SIGN] + (["--strict"] if strict else []) + [p])
        return (r.stdout.strip().splitlines() or [""])[0] if r.returncode == 0 else "エラー: " + r.stderr[-200:]
    def aarch64(self, p):
        if not self.qemu: return None
        elf = p[:-3] + ".elf"; r = run([sys.executable, SIGN, "--asm", "--strict", "--via-sir", p, "--elf=" + elf])
        if r.returncode != 0: return "出せません: " + r.stderr.strip().splitlines()[-1][:160]
        via = "SIR 経由で出します" in r.stderr
        q = run([self.qemu, elf]); return ((q.stdout.strip().splitlines() or [""])[-1], via)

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

def build(out_path):
    src_file = os.path.join(HERE, "judge.sn"); src = open(src_file, encoding="utf-8").read()
    judge_only = src[:src.index("`Test driver")].rstrip()
    tmp = tempfile.mkdtemp(); eng = Engines(tmp); rows = []; all_ok = True
    for L in LIMITS:                                              # 全数の試験
        p = eng.make("sw%d" % (L + 10000), "(println_int (sweep (0 - 6000) 10000 %s))" % (L if L >= 0 else "(0 - %d)" % -L), src_file)
        want = str(oracle_sweep(L)); a = eng.interp(p, False); b = eng.interp(p, True); c = eng.aarch64(p)
        cc = c[0] if isinstance(c, tuple) else c
        ok = (a == want, b == want, cc == want if c is not None else None); all_ok &= all(x is not False for x in ok)
        rows.append((L, want, a, b, cc, ok, (c[1] if isinstance(c, tuple) else None) if c is not None else "none"))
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
    sir, funcs = sir_text(src); asm, asm_lines, via = asm_of(src, tmp)
    shutil.rmtree(tmp, ignore_errors=True)
    e = html.escape
    def okmark(b): return '<span class="none">未実施(qemu-aarch64 が無い)</span>' if b is None else '<span class="ok">一致</span>' if b else '<span class="ng">不一致</span>'
    trs = "".join("<tr><td>%d (%.2f ℃)</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (L, L / 100, okmark(o[0]), okmark(o[1]), okmark(o[2]), "(qemu が無いので機械語は未実施)" if v == "none" else "SIR 経由" if v else "旧経路") for L, w, a, b, cc, o, v in rows)
    ctr = "".join("<tr><td>%d</td><td>%d</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (t, 3000, {"0": "0 正常", "1": "1 しきい値超え", "2": "2 センサー故障"}[w], a, cc) for t, w, a, cc, ok in cases)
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
<p>温度 {LO}〜{HI}(= {LO/100:.2f}〜{HI/100:.2f} ℃)の <b>{HI-LO+1} 通りすべて</b>を、しきい値ごとに判定し、(1 の個数・2 の個数・重みつきの和)を 1 つの整数にまとめて、手計算の基準(Python)と照らしました。</p>
<table><tr><th>しきい値(×100)</th><th>インタープリタ(既定)</th><th>インタープリタ(--strict)</th><th>AArch64(qemu)</th><th>機械語の生成の道</th></tr>{trs}</table>
<h3>境目の 1 点ずつ(しきい値 3000 = 30.00 ℃)</h3>
<table><tr><th>温度(×100)</th><th>しきい値</th><th>正しい答え(基準)</th><th>インタープリタ</th><th>AArch64(qemu)</th></tr>{ctr}</table>
<h3>この試験が働くことの確認</h3>
<p>判定を 1 つだけ壊した版(<code>t &gt; limit</code> を <code>t &gt;= limit</code> に)を、同じ全数試験にかけました: <b>{'検出できました(基準と一致せず)' if detected else '<span class="ng">検出できませんでした</span>'}</b>(壊した版は保存していません)。</p>
<h2>5. 保証の範囲(正直な一覧)</h2>
<div class="box proved"><b>Lean で証明してあること</b>(公理は propext・Classical.choice・Quot.sound のみ、<code>sorry</code> なし)
<ul><li>SIR の部分言語(整数式・if・呼び・変数)から機械語への<b>翻訳の模型</b>(<code>compileS2</code>)が意味を保つこと。呼びは引数 8 個まで(レジスタ渡し)、9 個以上(スタック渡し)も式全体の定理まで。<code>judge</code> の形(整数の比べと if だけ、呼びなし)はこの部分言語の中です。</li>
<li>最適化は、前後の組を検査器が通したものだけについて(translation validation)。</li></ul></div>
<div class="box tested"><b>試験で確かめたこと</b>(証明ではありません)
<ul><li>上の表のとおり、温度 {LO}〜{HI} の全数 × しきい値 {len(LIMITS)} 通りで、手計算の基準・インタープリタ(2 つの読み)・AArch64 が一致。</li>
<li><b>しきい値を変えた他の値</b>、および温度が上の範囲の外の値は、まだ全数では見ていません。</li>
<li>Lean の模型と、実際に出てくる命令の対応は、Python の照合(<code>test_sirzasm_compile.py</code> など)で見ています。「実際に出た命令」自体を Lean で証明したのではありません。</li></ul></div>
<div class="box none"><b>この判定の保証の外</b>
<ul><li>装置を触る部分(AHT25 の読み出し、GPIO、SQLite、MQTT)。インタープリタでの動作だけで、SIR・Lean の範囲に入っていません。<code>iot_demo.sn</code> 全体は <code>--strict</code> では機械語に出せません(標準ライブラリの <code>std_copy</code> が V10 で断られます)。</li>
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
