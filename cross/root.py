"""根の処理系(countersign)の答え。 stdin: {"k","src"} の JSON 行 / stdout: {"k","strict":[評価器,コンパイラ],"default":[評価器,コンパイラ]}
答えは [種類, 綴り]。種類は 値・断り・罠・壊れ・時間切れ。既定の評価器は --check-int(コンパイラの Int は 64 ビットなので)。"""
import sys, os, json, re, tempfile
here = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(os.path.dirname(here), "old"); sys.path[:0] = [ROOT, here]; os.chdir(ROOT)
import fork, sign_interp as S, sign_asm as A, sign_guard, sign_norm, sign_sir, emu_dev
RUN = emu_dev.load_cpu_class()["run_asm"]; T = tempfile.mkdtemp(); P = os.path.join(T, "t.sn"); sys.setrecursionlimit(60000)
real_out = os.dup(1)


def last(out): return (re.sub(r"(?m)^information.*\n|^\s+\(.*\n", "", out).strip().split("\n") or [""])[-1].strip() or "!_"


def ev(src, strict):
    def st():
        S.STRICT_GATES = True; nodes = S.parse_source(src); o = sys.stdout; sys.stdout = open(os.devnull, "w"); r = S.run(src); sys.stdout = o
        if len(nodes) == len(r): r = [v for v, nd in zip(r, nodes) if (nd[1] if nd[0] == "export" else nd)[0] not in ("def", "opdef")]
        print("!_" if not r or r[-1] is None or S.is_unit(r[-1]) else S.show(r[-1]))
    def de(): sys.argv = ["sign.py", P, "--check-int"]; return S._cli()
    end, o, e = fork.call(st if strict else de)
    return ["値", last(o)] if end == "ok" else [end if end == "時間切れ" else "断り", (e or o).strip()[:160]]


def co(src, strict):
    def gen(): return A.main([P, "--target=linux", "-o", P + ".s"] + (["--strict"] if strict else []))
    end, o, e = fork.call(gen, 40)
    if end != "ok": return ["断り" if end == "rc 1" else end if end == "時間切れ" else "壊れ", re.sub(r"^.*?: 出せません: ", "", e.strip())[:160]]
    def go():
        r = RUN(open(P + ".s", encoding="utf-8").read(), linux=True)
        if r[0] == "trap": return 9
        print(r[1])
    end, o, e = fork.call(go, 40)
    return ["値", last(o)] if end == "ok" else ["罠", ""] if end == "rc 9" else [end if end == "時間切れ" else "壊れ", e.strip()[:160]]


def ends_def(src):
    try: n = S.parse_source(src)[-1]
    except BaseException: return False
    return (n[1] if n[0] == "export" else n)[0] in ("def", "opdef")


for l in sys.stdin:
    d = json.loads(l); src = d["src"] + "\n"; open(P, "w", encoding="utf-8").write(src)
    end, o, e = fork.call(lambda: print(ends_def(src)))
    print(json.dumps({"k": d["k"], "end": o.strip() == "True", "strict": [ev(src, True), co(src, True)], "default": [ev(src, False), co(src, False)]}, ensure_ascii=False), flush=True)
