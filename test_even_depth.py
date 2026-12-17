"""test_even_depth.py — 枝によって答えの深さ(スカラー・並び・入れ子)が違う形を、いちばん深い枝に揃えて出す(sign_asm.Program.even_depth。--strict だけ)。
even_cases.json の答えは strict の評価器の物(`t 3` の形は alpha1 の試験から取った式)。綴り(括弧の有り無し)まで同じであること。"""
import sys, os, json
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); sys.path.insert(0, here); sys.setrecursionlimit(30000)
import sign_interp as S, sign_asm
src = open("test_asm.py", encoding="utf-8").read()
emu = {"__file__": os.path.join(here, "test_asm.py"), "__name__": "emu"}
exec(compile(src[:src.index("# ---------------- 処理系の答え")], "emu", "exec"), emu)
FAIL = []
def check(name, ok, got=""):
    if not ok: FAIL.append(name); print("NG ", name, got)
def asm(p, strict=True):
    """(答え, None) か (None, 断りの文)"""
    S.STRICT_GATES = sign_asm.STRICT[0] = strict
    try:
        t = S.parse_source(p + "\n")
        if strict:
            t, rest = sign_asm.strict_rewrite(t)
            if rest: return None, rest[0][1]
        r = emu["run_asm"](sign_asm.generate(t, "linux"), linux=True)
        return (None, "罠") if r[0] == "trap" else (r[1].strip().replace("__", "!_"), None)
    except (sign_asm.AsmError, S.SignError, SyntaxError) as e: return None, str(e)
    finally: S.STRICT_GATES = sign_asm.STRICT[0] = False
D = json.load(open("even_cases.json", encoding="utf-8")); no = 0
for p, want in D["cases"]:
    got, why = asm(D["pre"] + p)
    if got is None: no += 1; print("断り", repr(p), why[:100])
    else: check(repr(p), got == want, "評価器 %s こちら %s" % (want, got))
for p, want in D["use"]:                                                          # 答えを計算の続きに使う形(sign_asm.Program.lift_scalar_ops)
    got, why = asm(D["use_pre"] + p)
    if got is None: no += 1; print("断り", repr(p), why[:100])
    else: check("使い方 " + repr(p), got == want, "評価器 %s こちら %s" % (want, got))
print("%d 本(断り %d)" % (len(D["cases"]) + len(D["use"]), no))
check("断りが増えた", no == 0, no)
T = "t : n ?\n\tn > 2 : %s\n\t%s\n\nt 3"
# 型の違う混在は断る(compiler_pipeline.md §3)
for a, b in (("n", "`ab`"), ("1 2", "`ab`"), ("n", "\\a"), ("(1 2) (3 4)", "`ab`")):
    got, why = asm(T % (a, b)); check("型の違う枝は断る %s / %s" % (a, b), got is None and "種類が揃っていません" in why, (got, why))
# 揃えた値を、まだ出せない所で使ったら断る(黙って違う答えにしない)
for u in ("(t 3) , 9", "(t 3) * 2", "(t 3) + (t 3)", "(t 3) + (3 < 2)"):
    got, why = asm("inc : x ? x + 1\n" + (T % ("1 2", "n"))[:-3] + u); check("使い方の断り " + u, got is None, got)
# 自分へ戻る呼びは 2 度書かない(計算の量が段数の指数にならない。出すなら 60 段でも終わる)
for p, want in (("la : 5 6\nw : n ?\n\tn < 1 : 1 2\n\t(w (n - 1)) | la\n\nw 60", "[1, 2]"), ("w : n ?\n\tn < 1 : 1 2\n\t(v (n - 1)) | 7 8\n\nv : n ?\n\tn < 1 : 3 4\n\t(w (n - 1)) & 9\n\nw 60", None), ("w : n ?\n\tn < 1 : 3\n\t(w (n - 1)) | 4\n\nw 60", "3")):
    got, why = asm(p); check("自分へ戻る呼び " + repr(p), got is None or got == want or want is None, (got, why))
# 既定のモードは評価器が `[7]` と `7` を書き分けるので、揃えずに断る
got, why = asm(T % ("1 2", "n"), False); check("既定のモードは断る", got is None and "深さが揃っていません" in why, (got, why))
# 条件で確かめた式を「`__` でない」と扱うのは、何度計算しても同じ物だけ
P = sign_asm.Program(S.parse_source("id : n ? n\nrd : n ? @0x10000\nt : n ? n\nt 1\n")); P.collect(); call = lambda f: ("seq", [("id", f), ("id", "n")])
check("メモリに触れない呼び", P.sure_in(call("id"), call("id")) == ("block", call("id"), sign_asm.SURE)); check("メモリを読む呼び", P.sure_in(call("rd"), call("rd")) == call("rd"))
print("全部 ok" if not FAIL else "失敗 %d 件" % len(FAIL))
sys.exit(1 if FAIL else 0)
