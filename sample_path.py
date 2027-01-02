"""試験の下ごしらえ。取り込むと、(1) 一時フォルダを「番地を計算してよい置き場」(option.ms の layer : 1)にし、(2) 子プロセスの処理系に、ファイルの最後の行の値を出させる(SIGN_SHOW_LAST=1。ふだんは出さない。仕様 V9)。
ほかに、見本(.sn)の置き場を探す・試験の中の Sign の源を今の規則(R62・R142)に合わせる・アセンブリを公の入口から作る。"""
import atexit, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
TMP = tempfile.mkdtemp(prefix="signtest_"); atexit.register(shutil.rmtree, TMP, True)
with open(os.path.join(TMP, "option.ms"), "w", encoding="utf-8") as _f: _f.write("layer : 1\n")
os.environ["TMPDIR"] = TMP; os.environ.setdefault("SIGN_SHOW_LAST", "1"); tempfile.tempdir = None


def sample(name):
    for d in ("samples", os.path.join("samples", "ja")):
        p = os.path.join(HERE, d, name)
        if os.path.exists(p): return p
    raise FileNotFoundError(name)


def src(s):
    """器は口に前から 1 つずつ取られる(alpha1 R142)。途中の実引数に書いた文字列は `(~…)` で 1 段上げ、丸ごと渡す(最後の実引数は、最後の括りの口が丸ごと受ける)"""
    return re.sub(r"(?<= )(`[^`\n]*`)(?= [^)\n,])", r"(~\1)", s)


def utf8_dir(d):
    """日本語の文字を使う源の置き場にする(charset が ascii のままだと断る。option_ms_schema.md §4.2)"""
    with open(os.path.join(d, "option.ms"), "w", encoding="utf-8") as f: f.write("layer : 1\ncharset : `utf32`\n")


def offsets(s):
    """番地に足せるのは `0x…` の差だけ(R62)。試験の源の `(名前 + 数)` を、`番地 : …` と書いた名前に限って `0x…` へ、`4 * i` の幅を `0x4 * i` へ直す"""
    names = set(re.findall(r"^(\w+) : \(?[0-9]*x[0-9A-Fa-f]+", s, re.M)); C = r"(?:0x[0-9A-Fa-f]+|\d+)"
    if not names: return s
    n = r"(?<![\w.@])(" + "|".join(sorted(names, key=len, reverse=True)) + r")\s\+\s"
    s = re.sub(n + "(" + C + r"(?:\s[+*]\s" + C + r")*)(?=\))", lambda m: "%s + 0x%X" % (m.group(1), eval(m.group(2))), s)
    s = re.sub(n + r"((?:" + C + r"\s\+\s)?)\(?4 \* (\w+)\)?(?=\))", r"\1 + \2(0x4 * \3)", s); s = re.sub(n + r"(\w+) \* 4(?=\))", r"\1 + (0x4 * \2)", s)
    if re.search(r"^w : r v \?", s, re.M): s = re.sub(r"(?<=\(w )\d+(?= )", lambda m: "0x%X" % int(m.group(0)), s)          # w は「装置の r 番目の欄へ書く」
    return re.sub(r"(?<=\(go )0x[0-9A-Fa-f]+|(?<=^go )0x[0-9A-Fa-f]+", lambda m: str(int(m.group(0), 16)), s, flags=re.M)


def asm(src, *opts, charset="ascii"):
    """源を Linux 用のアセンブリにする。公の入口(sign.py --asm)から。出せない形は AsmError"""
    import sign_asm
    with tempfile.TemporaryDirectory() as d:
        p = beside(d, "t.sn"); open(p, "w", encoding="utf-8").write(offsets(src))
        r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", p, "--target=linux", "--charset=" + charset, "-o", p + ".s", *opts], capture_output=True, text=True, timeout=900)
        if r.returncode or not os.path.exists(p + ".s"): raise sign_asm.AsmError((r.stderr or r.stdout).strip()[-600:])
        return open(p + ".s", encoding="utf-8").read()


def beside(d, name=""):
    """取り込む見本を d に並べ、name を書く場所の道を返す。日本語の見本は 1 つ上の std.sn などを見る(`../std.sn`@~)ので、d/ja に書く"""
    for x in (d, os.path.join(d, "ja")):
        os.makedirs(x, exist_ok=True); os.symlink(os.path.join(HERE, "std.sn"), os.path.join(x, "std.sn"))
        for f in ("aht25.sn", "sqlite.sn", "mqtt.sn", "font.sn", "judge.sn"): os.symlink(sample(f), os.path.join(x, f))
        utf8_dir(x)
    return os.path.join(d, "ja", name)


def known(s):
    """値を隠すために番地から読んだ数 `(@0x…)` を、`val : x ? x` に通す。--strict が断る形(読んだ物の見える並びを `~` で撒く。G7、test_spread_unknown.py)の時だけ。ほかの源はそのまま"""
    import sign_interp as S
    keep = S.STRICT_GATES, list(S.WARNINGS), S.PARSE_FILE; S.STRICT_GATES = True
    try: hit = S.static_spread(S.parse_source(s)) is not None
    except Exception: hit = False                       # 読めない源は、そのまま渡して断りを見る
    finally: S.STRICT_GATES, S.WARNINGS[:], S.PARSE_FILE = keep
    return "val : x ? x\n\n" + re.sub(r"\(@(0x[0-9A-Fa-f]+)\)", r"(val (@\1))", s) if hit else s
