"""見本(.sn)の置き場を探す・試験の中の Sign の源を、走らせる処理系の規則に合わせる。
根の処理系では見本は根にあり、signet-ring を土台にした置き方では samples/・samples/ja/(日本語の文字を使う物)にある。"""
import os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); NEW = os.path.isdir(os.path.join(HERE, "samples"))          # NEW = signet-ring の処理系(cross/overlay.py)


def sample(name):
    for d in ("", "samples", os.path.join("samples", "ja")):
        p = os.path.join(HERE, d, name)
        if os.path.exists(p): return p
    raise FileNotFoundError(name)


def src(s):
    """新しい規則では、器は口に前から 1 つずつ取られる(alpha1 R142)。途中の実引数に書いた文字列は `(~…)` で 1 段上げ、丸ごと渡す(最後の実引数は、最後の括りの口が丸ごと受ける)"""
    return re.sub(r"(?<= )(`[^`\n]*`)(?= [^)\n,])", r"(~\1)", s) if NEW else s


def utf8_dir(d):
    """日本語の文字を使う源の置き場にする(新しい処理系は、charset が ascii のままだと断る。option_ms_schema.md §4.2)"""
    with open(os.path.join(d, "option.ms"), "w", encoding="utf-8") as f: f.write("layer : 1\ncharset : `utf32`\n")


def offsets(s):
    """新しい規則(R62)では、番地に足せるのは `0x…` の差だけ。試験の源の `(名前 + 数)` を、`番地 : …` と書いた名前に限って `0x…` へ、`4 * i` の幅を `0x4 * i` へ直す"""
    if not NEW: return s
    names = set(re.findall(r"^(\w+) : \(?[0-9]*x[0-9A-Fa-f]+", s, re.M)); C = r"(?:0x[0-9A-Fa-f]+|\d+)"
    if not names: return s
    n = r"(?<![\w.])(" + "|".join(sorted(names, key=len, reverse=True)) + r")\s\+\s"
    s = re.sub(n + "(" + C + r"(?:\s[+*]\s" + C + r")*)(?=\))", lambda m: "%s + 0x%X" % (m.group(1), eval(m.group(2))), s)
    s = re.sub(n + r"((?:" + C + r"\s\+\s)?)\(?4 \* (\w+)\)?(?=\))", r"\1 + \2(0x4 * \3)", s); s = re.sub(n + r"(\w+) \* 4(?=\))", r"\1 + (0x4 * \2)", s)
    if re.search(r"^w : r v \?", s, re.M): s = re.sub(r"(?<=\(w )\d+(?= )", lambda m: "0x%X" % int(m.group(0)), s)          # w は「装置の r 番目の欄へ書く」
    return re.sub(r"(?<=\(go )0x[0-9A-Fa-f]+|(?<=^go )0x[0-9A-Fa-f]+", lambda m: str(int(m.group(0), 16)), s, flags=re.M)


def asm(src, *opts, charset="ascii"):
    """源を Linux 用のアセンブリにする。根は前からの内部の関数(generate)、新しい処理系は公の入口(sign.py --asm)から。出せない形は AsmError"""
    import sign_asm
    if not NEW:
        import sign_interp
        kw = {"real_dev": "--real-dev" in opts, "real_db": "--real-db" in opts}; d = [o[10:] for o in opts if o.startswith("--display=")]
        if d: kw["display"] = tuple(map(int, d[0].split("x")))
        sign_asm.IMPORT_DIR[0] = HERE; tree = sign_interp.parse_source(src)
        if "--strict" not in opts: return sign_asm.generate(tree, "linux", charset=charset, **kw)
        sign_asm.STRICT[0] = True
        try: return sign_asm.generate(sign_asm.strict_rewrite(tree)[0], "linux", charset=charset, **kw)
        finally: sign_asm.STRICT[0] = False
    with tempfile.TemporaryDirectory() as d:
        p = beside(d, "t.sn"); open(p, "w", encoding="utf-8").write(offsets(src))
        r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", p, "--target=linux", "--charset=" + charset, "-o", p + ".s", *opts], capture_output=True, text=True, timeout=900)
        if r.returncode or not os.path.exists(p + ".s"): raise sign_asm.AsmError((r.stderr or r.stdout).strip()[-600:])
        return open(p + ".s", encoding="utf-8").read()


def beside(d, name=""):
    """取り込む見本を d に並べ、name を書く場所の道を返す。新しい処理系の日本語の見本は 1 つ上の std.sn などを見る(`../std.sn`@~)ので、その時は d/ja に書く"""
    ds = [d, os.path.join(d, "ja")] if NEW else [d]
    for x in ds:
        os.makedirs(x, exist_ok=True)
        for f in ("std.sn", "aht25.sn", "sqlite.sn", "mqtt.sn", "font.sn", "judge.sn", "sentinel"):
            if os.path.exists(os.path.join(HERE, f)): os.symlink(os.path.join(HERE, f), os.path.join(x, f))
        if NEW: utf8_dir(x)
    return os.path.join(ds[-1], name)
