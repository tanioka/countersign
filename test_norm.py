"""test_norm.py — sign_norm.py(補正 26): 関数・恒等射・`!_` の混じる `,`・`|`・`;`・`&`・並び・演算を、コンパイラ(--asm --strict)が一階の式に直して出す。
norm_cases.json は乱数で作った式と答え(評価器の答え。alpha1 の処理系が値を出した物は、その答えとも一致する)。出せるなら、器の入れ子まで同じ答えであること。"""
import sys, os, json
here = os.path.dirname(os.path.abspath(__file__)); os.chdir(here); sys.path.insert(0, here); sys.setrecursionlimit(30000)
import sign_interp as S, sign_asm, sign_norm
src = open("test_asm.py", encoding="utf-8").read()
emu = {"__file__": os.path.join(here, "test_asm.py"), "__name__": "emu"}
exec(compile(src[:src.index("# ---------------- 処理系の答え")], "emu", "exec"), emu)
sign_asm.STRICT[0] = True; FAIL = []
def check(name, ok, got=""):
    if not ok: FAIL.append(name); print("NG ", name, got)
def asm(p):
    """(答え, None) か (None, 断りの文)"""
    S.STRICT_GATES = True
    try:
        tree, rest = sign_asm.strict_rewrite(S.parse_source(p + "\n"))
        if rest: return None, rest[0][1]
        r = emu["run_asm"](sign_asm.generate(tree, "linux"), linux=True)
        return (None, "罠") if r[0] == "trap" else (r[1].strip().replace("__", "!_"), None)
    except (sign_asm.AsmError, S.SignError, SyntaxError) as e: return None, str(e)
    finally: S.STRICT_GATES = False
D = json.load(open("norm_cases.json", encoding="utf-8")); ok = no = 0
for p, want in D["cases"]:
    got, why = asm(D["pre"] + p)
    if got is None: no += 1
    else: ok += got == want; check(repr(p), got == want, "評価器 %s こちら %s" % (want, got))
print("一致 %d・断り %d" % (ok, no))
check("出せる数が減った", ok >= 921, ok)
P = "inc : x ? x + 1\ndouble : x ? x * 2\nadd : x y ? x + y\nlz : n ? n < 0\nid : n ? n\ni : _\n"
for p, want in (("t : n ? (inc , double , (add 1 ; lz n)) 5\nt 3", "5"), ("t : n ? (inc , double , (add 1 ; lz n)) 5\nt -3", "[-3, 5]"), ("double inc 5", "11"), ("5 inc 3", "[5, 4]"), ("w : inc , (3 < 2)\nw 5", "6"),
                ("t : n ? (lz n) double\nt -2", "-2"), ("t : n ? (id n , inc) 5\nt 3", "[3, 5]"), ("t : n ? (lz n , inc) 5\nt 3", "6"), ("double + 4", "4"), ("(inc , nope) 5", "6"),
                ("f : n ? (n < 1 & 9) | (inc , f (n - 1))\nf 300", "9")):
    got, why = asm(P + p); check("手の例 " + repr(p), got == want, (got, why))
for p, want in (("la : 3 5\n(la * (3 < 2) , 4) ; inc", "4"), ("c : \\d\n(c + (3 < 2) , 4) ; inc", "4"), ("||inc||", "!_"), ("la : 3 5\nla * (3 < 2)", "!_")):      # 器・文字の算術と、絶対値の中の関数: 断ってもよいが、値を出すなら正しいこと
    got, why = asm(P + p); check("誤った値を出さない " + repr(p), got in (None, want), got)
# 仕様が断る形は、前段が畳んでも断る
for p in ("add _ 1 _", "add _ inc 5", "pr : x ?\n\ty : x + 1\n\ty * 2\n\npr 3"):
    got, why = asm(P + p); check("断りのまま " + repr(p), got is None, got)
# 構造体の欄は、欄の名前の範囲の中(R133)。外から見て未定義でも `!_` に畳まない
for p in ("obj :\n\tr : sq 5\n\tsq : z ? z * z\n\nobj ' r", "obj :\n\tinc : 5\n\tr : (inc , 3)\n\nobj ' r", "pw : [a : 7]\n\npw ' a"):
    S.STRICT_GATES = True
    try: t = S.parse_source(P + p + "\n")
    finally: S.STRICT_GATES = False
    check("構造体の中は触らない " + repr(p), sign_norm.normalize(t) == t)
# 効果のある式・取り込みのある木は触らない
for p in ("0x10000 # 5\n(inc , (@0x10000)) 5", "0x10000 # 5\nt : n ? (inc ; (0x10000 # n)) 5\nt 3"):
    S.STRICT_GATES = True
    try: t = S.parse_source(P + p + "\n")
    finally: S.STRICT_GATES = False
    check("効果のある式は触らない " + repr(p), sign_norm.normalize(t)[-1] == t[-1])
# 再帰する呼びを 2 度書かない(計算の量が段数の指数にならない)
S.STRICT_GATES = True
try: t = sign_norm.normalize(S.parse_source(P + "g : n ? (n < 1 & 9) | ((inc ; g (n - 1)) , (g (n - 1) ; double))\ng 3\n"))
finally: S.STRICT_GATES = False
check("再帰する呼びは増やさない", max(repr(n).count("('id', 'g')") for n in t) <= 2)
sign_norm.UNDEF.clear(); asm(P + "(inc , nope) 5"); check("未定義の名前を知らせる", sign_norm.UNDEF == {"nope"}, sign_norm.UNDEF)
sign_norm.UNDEF.clear(); asm(P + "inc 5"); check("前の知らせが残らない", not sign_norm.UNDEF)
print("全部 ok" if not FAIL else "失敗 %d 件" % len(FAIL))
sys.exit(1 if FAIL else 0)
