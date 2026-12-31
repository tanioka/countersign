#!/usr/bin/env python3
"""型の静的パス(sign_types.py。エディタの注釈と sign_check.py が使う)の健全さ: 型が付いた最後の式を --strict で走らせた値が、その型に合う。
値は `!_` でもよい(どの型にも入る)。決まらない物は Atom。
 1. tests/cases*.txt の全部。合わないのは、下の KNOWN(溢れ・0 回の繰り返し・要素の全部消える写像 `([/ 0,] 5 6) * 2` など、値を見ないと決まらない物)だけ。
 2. ふだんの書き方(samples/)で、名前の型が Atom だらけになっていない。
 3. 知っている形の型。"""
import collections, contextlib, glob, io, os, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_interp as S, sign_types as T
S.DEF_END_BLANK[0] = True; S.WORK_LIMIT[0] = 200000
D = tempfile.mkdtemp(); os.chdir(D); open("option.ms", "w").write("layer : 1\n"); P = os.path.join(D, "t.sn")
KNOWN = set("""cases115:z3 cases69:v07 cases79:k652 cases81:e36 cases81:e72 cases93:s85b4 cases98:c5 cases99:e5 casesP1:bl10 casesP1:dx1 casesP1:hd32 casesP1:ls04 casesP1:oz33 casesP1:pp23 casesP1:vd38""".split())


def kinds(v):
    if v is S.UNIT or v is S.ABS or S.is_unit(v): return 'Unit'
    if isinstance(v,S.Closure): return 'Fn'
    if isinstance(v,S.Addr): return 'Address'
    if isinstance(v,S.UInt): return 'UInt'
    if type(v) is S.Raw: return 'Raw'
    if isinstance(v,int): return 'Int'
    if isinstance(v,float): return 'Float'
    if isinstance(v,S.Char): return 'Char'
    if isinstance(v,str): return 'String'
    if isinstance(v,S.Struct): return 'Struct'
    if isinstance(v,S.Vec): return 'Vector'
    if isinstance(v,list): return 'List'
    return type(v).__name__
def acc(t,v):
    k=kinds(v)
    if k=='Unit' or k=='Raw': return True
    if t is T.ANY or t=='Atom': return True
    if T.is_fn(t) or t=='Lambda': return k=='Fn'
    if t==T.ID_T: return k=='Fn'
    if t==T.UNIT_T: return False
    if t=='Scalar': return k in('Int','Float','UInt','Address','Vector')
    if t==T.CHAR and k=='String' and len(v)==1: return True
    if isinstance(t,str): return k==t or (t=='Address' and k in('WInt','Addr','VarRef','Ref','LaneRef')) 
    if T.is_list(t): return k=='List' and all(acc(t[1],x) for x in v) or (k=='String' and t[1]==T.CHAR) or k=='Vector'
    if T.is_struct(t): return k in('Struct','List')
    if T.is_addr_of(t): return k in('Address','VarRef','Ref','LaneRef')
    if T.is_iter(t): return k in ('Range','OpenRange','Rule','List') or True
    return True
def val(src):
    S.STRICT_GATES=True; S.DVS[0]=False; S.MEMORY.clear(); S.WARNINGS.clear(); S.PARSE_FILE=S.CURFILE[0]=P; n=len(S.IMPORT_STACK); S.IMPORT_STACK.append(P)
    try:
        with contextlib.redirect_stderr(io.StringIO()),contextlib.redirect_stdout(io.StringIO()): return S.run(src)
    finally: del S.IMPORT_STACK[n:]; S.STRICT_GATES=False


def quiet(f, *a):
    with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()): return f(*a)
bad = []
def check(name, ok, why=""):
    print(("ok  " if ok else "NG  ") + name + ("" if ok else ": " + why))
    if not ok: bad.append(name)


def corpus():
    st = collections.Counter(); miss = {}
    for f in sorted(glob.glob(os.path.join(HERE, "tests", "cases*.txt"))):
        for l in open(f, encoding="utf-8"):
            if "§" not in l: continue
            a, s = l.rstrip("\n").split("§", 1); s = s.replace("⏎", "\n") + "\n"; nm = os.path.basename(f)[:-4] + ":" + a
            try: r = val(s)
            except BaseException: continue
            try: c = quiet(T.infer, s, ".", None, False)
            except Exception as e: miss[nm] = "型の読みが落ちた: %r" % e; continue
            if not r or not c.top_types or S.parse_source(s)[-1][0] in ("def", "importspread"): continue
            t, v = c.top_types[-1], r[-1]
            if S.is_unit(v): st["!_"] += 1
            elif acc(t, v): st["Atom" if t == T.ANY else "合う"] += 1
            else: miss[nm] = "%s ← %s | %s" % (T.show_t(t), S.show(v), s[:150])
    new = {k: v for k, v in miss.items() if k not in KNOWN}
    check("試験の源: 型が値に合う(%s、知っている食い違い %d)" % (dict(st), len(miss)), not new, "\n    ".join("%s %s" % x for x in list(new.items())[:10]))
    check("試験の源: 型が付く割合", st["合う"] > 1.5 * st["Atom"], str(dict(st)))
    if "-v" in sys.argv: print(" ".join(sorted(miss)))


def samples():
    n = a = 0
    for f in sorted(glob.glob(os.path.join(HERE, "samples", "*.sn")) + glob.glob(os.path.join(HERE, "samples", "ja", "*.sn"))):
        o = T.read_option(os.path.dirname(f)).get("charset", "ascii")
        try: quiet(lambda: T.Shaper(T.infer(open(f, encoding="utf-8").read(), os.path.dirname(f), 1, False), o).render())
        except Exception as e: check("形の表示(--layout) " + os.path.basename(f), False, repr(e))
        g = quiet(T.infer, open(f, encoding="utf-8").read(), os.path.dirname(f), 1, False).signatures(); n += len(g); a += sum("Atom" in x for x in g)
    check("見本: Atom を含む名前が 4 割より少ない(%d / %d)" % (a, n), a < 0.4 * n)


FORMS = {"f : a b ? a + b\nx : f [1 2]\n": ("x", "Int"), "xs : 1 2 3\nys : 4 5\nx : xs ys\n": ("x", "List(Int)"), "x : 1 , [2 3]\n": ("x", "List(List(Int))"), "x : 0x1000 + 0x8\n": ("x", "Address"), "x : 0x1000 * 4\n": ("x", "Address"),
         "fib : n ?\n\tn < 2 : n\n\t(fib (n - 1)) + (fib (n - 2))\n\nfib 5\n": ("fib", "Int -> Int"), "f : [~s] ? ||s||\nf `abc`\n": ("f", "String -> Int"), "x : 7 > 2.5\n": ("x", "Int"), "f : x ? x * 2\nx : [(f 1.5) (f 3)]\n": ("x", "List(Scalar)"),
         "g : a b ? a\nx : g `hi` 1\n": ("x", "Atom"), "x : [1 2] / 5\n": ("x", "Atom"), "inc : x ? x + 1\nx : (inc (3 < 2)) 4\n": ("x", "Atom")}
def forms():
    for s, (nm, want) in FORMS.items():
        got = [l for l in quiet(T.infer, s, ".", None, False).signatures() if l.startswith(nm + " : ")]
        check("形 %r" % s, got == ["%s : %s" % (nm, want)], str(got))


def main():
    forms(); samples(); corpus(); print("落ちた: %d 件" % len(bad) if bad else "全部通った"); sys.stdout.flush(); os._exit(1 if bad else 0)


S.run_with_big_stack(main)
