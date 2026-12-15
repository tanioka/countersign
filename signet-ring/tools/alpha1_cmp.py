"""alpha1(設計者のリポジトリの alpha1/、値の段の片1)の試験が走らせる全部のソースと答えを集めて、このインタープリタの答えと比べる。

使い方:
    python3 tools/alpha1_cmp.py <Sign のリポジトリ> [strict|default] [出力の jsonl]

1. alpha1/javascript/test/interpret.test.js を写し、interpret を呼ぶ所でソースと最後の行の値(showValue)を書き出させて node で回す
   (試験そのものの合否は見ない。試験が小さくした資源の上限 workLimit・nestLimit の行は、上限が違うので食い違って出る)。
2. ソースごとに、このインタープリタ(dt.interp。strict か、--check-int の既定)で最後の行の値を出し、平たい並びを alpha1 の綴り(`3 5`)にして比べる。
食い違いの読みは docs/alpha1_diff.md。
"""
import json, os, re, signal, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)


def capture(sign_repo, out_jsonl):
    js = os.path.join(sign_repo, "alpha1", "javascript")
    src = open(os.path.join(js, "test", "interpret.test.js"), encoding="utf-8").read()
    src = src.replace('from "../interpret.js"', 'from "%s"' % os.path.join(js, "interpret.js"))
    src = src.replace('from "../resolve.js"', 'from "%s"' % os.path.join(js, "resolve.js"))
    src = src.replace('import { readFileSync } from "node:fs";', 'import { readFileSync, appendFileSync } from "node:fs";')
    old = "\tseen.push(r);\n\treturn r;"
    new = ("\tseen.push(r);\n\ttry { appendFileSync(%s, JSON.stringify({ src: [...(std ? STD : []), ...[].concat(lines)].join(\"\\n\"), "
           "last: r.values.length ? showValue(r.values[r.values.length - 1].value) : null, limited: !!(workLimit || nestLimit) }) + \"\\n\"); } catch (e) {}\n\treturn r;") % json.dumps(out_jsonl)
    assert old in src, "interpret.test.js の run の形が変わった"
    src = src.replace(old, new, 1)
    if os.path.exists(out_jsonl): os.remove(out_jsonl)
    with tempfile.NamedTemporaryFile("w", suffix=".mjs", delete=False, encoding="utf-8") as f:
        f.write(src); tmp = f.name
    subprocess.run(["node", "--stack-size=8000", tmp], cwd=os.path.join(js, "test"), capture_output=True)   # 終わりの方の自前のスタックの試験は止まってよい
    seen = {}
    for l in open(out_jsonl, encoding="utf-8"):
        d = json.loads(l)
        if d["last"] is not None: seen.setdefault((d["src"], d.get("limited", False)), d["last"])
    return seen


def norm(v):
    v = (v or "").strip()
    if v.startswith("[") and v.endswith("]") and "[" not in v[1:-1]:
        return " ".join(x.strip() for x in v[1:-1].split(","))
    return v


def main():
    sign_repo = sys.argv[1]; mode = sys.argv[2] if len(sys.argv) > 2 else "strict"
    out = sys.argv[3] if len(sys.argv) > 3 else "alpha1_cmp_%s.jsonl" % mode
    seen = capture(sign_repo, os.path.abspath(out) + ".src")
    work = tempfile.mkdtemp()
    os.chdir(work); sys.path.insert(0, root); sys.setrecursionlimit(100000)
    os.environ["DT_CHECKINT"] = "1"
    argv_ = sys.argv; sys.argv = ["x", "/dev/null"]
    import dt
    sys.argv = argv_

    class TO(Exception): pass
    def h(*a): raise TO()
    signal.signal(signal.SIGALRM, h)
    S = dt.S
    def last_row(src):
        """alpha1 の values は定義でない行の値だけ(V9)。このインタープリタの行ごとの答えから、定義の行を除いた最後の値を出す"""
        S.CHARSET[0] = "utf32" if dt.needs_utf32(src) else "ascii"; S.CHARSET_CLI[0] = S.CHARSET[0]
        strict = mode == "strict"
        S.STRICT_GATES = strict; ci = not strict
        S.INTCHK[0] = ci; S.arith = S.arith_checked if ci else dt._ARITH
        S.MEMORY.clear()
        try:
            S.DVS[0] = False
            S.PARSE_FILE = os.path.abspath("t.sn"); S.CURFILE[0] = S.PARSE_FILE
            with dt.contextlib.redirect_stderr(dt.io.StringIO()), dt.contextlib.redirect_stdout(dt.io.StringIO()):
                n_ = len(S.IMPORT_STACK); S.IMPORT_STACK.append(S.PARSE_FILE)
                try:
                    r = S.run(src) if strict else S.run_default(src, "t.sn")[0]
                    nodes = S.parse_source(src)
                finally: del S.IMPORT_STACK[n_:]
            if len(nodes) == len(r):
                r = [v for v, nd in zip(r, nodes) if (nd[1] if nd[0] == "export" else nd)[0] not in ("def", "opdef")]
            v = r[-1] if r else None
            return "!_" if S.is_unit(v) else S.show(v)
        except TO: raise
        except BaseException as e: return "ERR " + str(e)[:50].replace("\n", " ")
    ok = okf = nf = 0
    with open(out, "w", encoding="utf-8") as f:
        for (src, limited), exp in seen.items():
            signal.alarm(5)
            try: got = last_row(src)
            except TO: got = "TIMEOUT"
            finally: signal.alarm(0)
            r = norm(got) == exp
            if limited: nf += 1; okf += r
            else: ok += r
            f.write(json.dumps({"src": src, "limited": limited, "exp": exp, "got": got, "ok": r}, ensure_ascii=False) + "\n")
    print("上限を変えない試験 %d / %d、上限(workLimit・nestLimit)を小さくした試験 %d / %d" % (ok, len(seen) - nf, okf, nf))


if __name__ == "__main__":
    main()
