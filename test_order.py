"""定義の行の順(仕様 value_spec V9): ファイルの行は上から順に走り、まだ定義の行が走っていない名前(下の行の定義・自分の行の名前)を評価した行は、行ごと `!_`。
評価しない所(`5 | k` の右・読まない枝)に書いただけの名前では `!_` にならない。関数の本体を通しても同じ。
前は、解釈器が速い道の計画を作る時に本体の名前を引いて、評価しない名前でも行を `!_` にしていた。コンパイラは、前もって解く段が行の順を見ずに、下の定義の値で解いていた。
使い方: python3 test_order.py"""
import contextlib, io, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.update(SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
import emu_cpu, sign_asm, sign_interp
NO = True                       # コンパイラはまだ断ってよい(違う値を黙って出してはいけない)
CASES = [                       # (源, 答え[, 断ってよいか])
    # V9 の文面の例
    ("f : x ? x + k\nk : 5\n\nf 1", "6"),
    ("ev : n ?\n\tn == 0 : 1\n\tod (n - 1)\n\nod : n ?\n\tn == 0 : 0\n\tev (n - 1)\n\nev 4", "1"),
    ("v : k + 1\nk : 5\nv", "__"), ("v : f 1\nf : x ? x + 1\nv", "__"), ("f : x ? x + k\nv : f 1\nk : 5\nv", "__"),
    ("v : k | 0\nk : 5\nv", "__"), ("v : 5 | k\nk : 6\nv", "5"),
    ("v : 1 , $v\nv", "__"), ("v : $v , 1\nv", "__"), ("inc : x ? x + 1\nv : inc , $v\nv", "__"),
    ("f : x ? v\nv : f 1\nv", "__", NO), ("a : b + 1\nb : a + 1\na", "__"), ("a : b + 1\nb : a + 1\nb", "1"),
    ("x : 5\nx : 6\nx", "6"), ("x : 5\nx : x + 1\nx", "6"), ("x : 5\nx : x\nx", "5"), ("x : 5\nf : y ? x\nx : x + 1\nf 0", "6", NO),
    ("y : x + 1\nx : 5\ny + 1", "1"),
    # `$名前`・自分の名前
    ("v : 1 , $w\nw : 3\nv", "__"), ("v : [1 , $v]\nv", "__"), ("v : 5\nv : 1 , $v\nv", "1"), ("v : (1 | $v)\nv", "1"), ("v : (1 | v)\nv", "1"),
    # 本体を通す。評価しない所の名前
    ("f : x ? x | w\nv : f 1\nw : 3\nv", "1"), ("f : x ? (x > 5) | w\nv : f 1\nw : 3\nv", "__"), ("f : x ? (x > 5) | w\nv : f 9\nw : 3\nv", "9"),
    ("f : x ? x | (h x)\nv : f 1\nh : y ? y + 1\nv", "1"), ("g : x ? x + 1\nf : x ? g (x | w)\nv : f 1\nw : 3\nv", "2"), ("f : x ? 0 | w\nv : f 1\nw : 3\nv", "0"),
    ("f : x ? [x (x | w)]\nv : f 1\nw : 3\nv", "[1, 1]", NO), ("f : [x ~xs] ? x | w\nv : f [1 2]\nw : 3\nv", "1"),
    ("f : x ?\n\tx > 0 : 1\n\th x\n\nv : f 1\nh : y ? y + 1\nv", "1", NO), ("f : x ?\n\tx > w : 7\n\tx + 1\n\nv : f 3\nw : 2\nv", "__", NO),
    ("f :\n\t\tx\n\t\tp : w\n\t? x + p\n\nv : f 1\nw : 3\nv", "__", NO), ("f :\n\t\tx\n\t\tp : w\n\t? x + p\n\nv : f 1 2\nw : 3\nv", "3", NO),
    ("inc : x ? x + 1\nv : inc | w\nw : 3\nv", "__"), ("inc : x ? x + 1\nv : inc | dbl\ndbl : x ? x * 2\nv 5", "5"),      # `|` の左が丸ごとの関数なら、右は必ず読む(V7)
    ("p : v + 1\nv : 3\nw : [\n\tz : 5\n\tp : 1\n]\n(w) ' p", "1"),                       # 鍵の p は欄の名前(R26)で、`!_` になった定義 p ではない
    # 関数の表は、置くだけなら本体を走らせない。表から呼べば、同じ
    ("f : x ? x + w\ntb : $f , $f\nw : 3\n@(tb ' 0) 1", "4"), ("v : $[x ? x + w]\nw : 3\n@v 1", "4"), ("f : x ? x + w\nv : $f\nu : @v 1\nw : 3\nu", "__", NO), ("f : x ? x + w\nv : f\nu : v 1\nw : 3\nu", "__", NO),
    # 速い道の計画は、定義の行が走った後に作り直す(前の行で `!_` でも、後の行では値)
    ("f : x ? x + (w * 2)\nv : f 1\nw : 3\nv , f 1", "7", NO), ("f : x ? x + w\nv : f 1\nw : 3\n(v | 100) + (f 1)", "104", NO),
    # 行の一部だけが残らない
    ("s : [\n\ta : 1\n\tb : w + 1\n]\nw : 5\ns ' a", "__"), ("s : [\n\ta : 1\n\tb : a + 1\n]\na : 5\ns ' b", "2"), ("a : 5\nf : x ? [\n\ta : x\n\tb : a * 2\n]\n(f 3) ' b", "6"),
    ("v : 1 & w\nw : 3\nv", "__"), ("v : __ | w\nw : 3\nv", "__"), ("v : (3 < 2) | w\nw : 3\nv", "__"),
    # 引く前に書いた跡は残る。引いた後の書き込みは起きない
    ("0x10000 # 7\n0x10000 # w\nw : 3\n@0x10000", "7"), ("(0x10000 # 1) ; w\nw : 3\n@0x10000", "1", NO), ("p : x ? 0x10000 # x\nv : (p 1) , w\nw : 3\n@0x10000", "1", NO),
    ("p : x ? 0x10000 # x\nv : w , (p 1)\nw : 3\n@0x10000", "0"),
]
LIBS = [                        # (取り込むファイル, 源, 答え[, 断ってよいか])
    ("#v : w + 1\nw : 3\n#u : 5\n", "`lib.sn`@~\nv", "__"), ("#v : w + 1\nw : 3\n#u : 5\n", "`lib.sn`@~\nu", "5"), ("#v : 5 | w\nw : 3\n", "`lib.sn`@~\nv", "5"),
    ("f : x ? x + w\n#v : f 1\nw : 3\n#g : x ? v + x\n", "`lib.sn`@~\ng 2", "2", NO), ("f : x ? x + w\nw : 3\n#v : f 1\n", "`lib.sn`@~\nv", "4"),
    ("#s : [\n\ta : 1\n\tb : w\n]\nw : 3\n", "`lib.sn`@~\ns ' a", "__"), ("#w : 3\n", "v : w + 1\n`lib.sn`@~\nv", "4"), ("#w : 3\n", "v : k + w\n`lib.sn`@~\nk : 2\nv", "__"),
    # 取り込んだ名前は、取り込みより上の行からも引ける(P2)。読み・書き・呼びのある値の定義を持つ取り込みは、自分の行で済ませる
    ("#f : x ? x + 1\n", "v : f 1\n`lib.sn`@~\nv", "2"), ("k : 4\n#f : x ? x + k\n", "v : f 1\n`lib.sn`@~\nv", "5"), ("#w : 3\n", "g : x ? x + w\nv : g 1\n`lib.sn`@~\nv", "4"),
    ("#w : (@0x10000) + 1\n", "0x10000 # 5\nv : w + 1\n`lib.sn`@~\nv", "1", NO), ("#w : (@0x10000) + 1\n", "0x10000 # 5\nv : 7\n`lib.sn`@~\nv + w", "13"),
]
D = tempfile.mkdtemp(); fails = 0; refused = 0
def interp(f, *fl): return (subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *fl, f], capture_output=True, text=True, timeout=60).stdout.strip().split("\n") or [""])[-1]
def comp(f, *fl, env=None):
    o, e = io.StringIO(), io.StringIO()
    sign_asm.STRICT[0] = sign_asm.DVS_ASM[0] = sign_interp.STRICT_GATES = False      # 前の呼びの指定を持ち越さない(別の処理で走らせたのと同じ)
    os.environ.update(env or {})
    try:
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(e): rc = sign_asm.main([f, "--no-lint", "--target=linux", *fl])
    finally:
        for k in env or {}: os.environ.pop(k)
    if rc: return "断り: " + e.getvalue().strip()[-150:]
    r = emu_cpu.run_asm(o.getvalue(), linux=True); return r[1].strip().split("\n")[-1] if r[0] != "trap" else "罠"
for i, c in enumerate([(None,) + c for c in CASES] + LIBS):
    lib, src, want = c[:3]; no = len(c) > 3; d = os.path.join(D, str(i)); os.mkdir(d)
    if lib is not None: open(os.path.join(d, "lib.sn"), "w", encoding="utf-8").write(lib)
    f = os.path.join(d, "t.sn"); open(f, "w", encoding="utf-8").write(src + "\n")
    got = {"解釈器": interp(f), "解釈器 --opt": interp(f, "--opt"), "コンパイラ": comp(f), "コンパイラ --strict": comp(f, "--strict"), "コンパイラ --strict --via-sir": comp(f, "--strict", "--via-sir"),
           "コンパイラ SIGN_FOLD_ALL=1": comp(f, env={"SIGN_FOLD_ALL": "1"})}
    ref = {k for k, v in got.items() if no and k.startswith("コンパイラ") and v.startswith("断り: ")}; refused += bool(ref)
    bad = {k: v for k, v in got.items() if v != want and k not in ref}
    print("ok  " if not bad else "NG  ", repr(src)[-60:], ("(断り)" if ref else "") if not bad else (want, bad)); fails += bool(bad)
print("断った形", refused); print("%d 件 NG" % fails if fails else "全部 ok"); sys.exit(1 if fails else 0)
