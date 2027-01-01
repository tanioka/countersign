"""alpha1 の V5: Int の最小値 -9223372036854775808 は値(計算で届いても溢れない)。インタープリタは値として扱い、
コンパイラは、最小値を `!_` の印と同じビット列で表す。印を読む所(段階 2 では根の答えと比べの項)へ出る最小値は、値の語と印 x17 の対で値として運ぶ。
ほかの所では、計算が最小値に着いた所で止まって知らせる(罠 7。段階 1)。
本当の溢れは前のとおり `!_` と int-overflow。
使い方: python3 test_intmin.py"""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import a64emu, sign_asm
M = "9223372036854775807"
CASES = [      # (源, インタープリタ(--check-int)の最後の行, 機械語が止まるか)
    # 既定(2026-12-30): `!_` は算術の単位元なので、`最小値 % !_` は最小値(SirZP の証明で見つけた。前は答えを `!_` と読んでいた)
    (f"n : k ?\n\tk < 1 : (0 - {M}) - 1\n\tk > 5 : k\n\n(n 0) % (n 3)", "-9223372036854775808", False, []),
    (f"n : k ?\n\tk < 1 : (0 - {M}) - 1\n\tk > 5 : k\n\n((n 0) % (n 3)) < 0", "-9223372036854775808", False, []),
    (f"n : k ?\n\tk < 1 : (0 - {M}) - 1\n\tk > 5 : k\n\nf : x y ? (n x) % (n y)\nf 0 3", "-9223372036854775808", False, []),
    (f"n : k ?\n\tk < 1 : (0 - {M}) - 1\n\tk > 5 : k\n\nf : x y ? (n x) / (n y)\nf 0 3", "-9223372036854775808", False, []),
    (f"n : k ?\n\tk < 1 : (0 - {M}) - 1\n\tk > 5 : k\n\nf : x y ? (n x) - (n y)\nf 0 3", "-9223372036854775808", False, []),
    # 比べの値の最小値: 印を読まない所(冪)では止まる。符号・絶対値は印を読む(2027-01-01。前は冪が 1 を出していた)
    (f"i : n v ?\n\tn < 1 : v\n\ti (n - 1) v\n\nf : x ? (x < 3) ^ 1\nf (i 3 ((0 - {M}) - 1))", "-9223372036854775808", True, []),
    (f"f : x ? -(x < 3)\nf ((0 - {M}) - 1)", "!_", False, []),
    (f"f : x ? |(x < 3)|\nf ((0 - {M}) - 1)", "!_", False, []),
    (f"(0 - {M}) - 1", "-9223372036854775808", False),       # 段階 2: 根の答えは印を読むので、最小値は値
    (f"(0 - {M}) - 1 - 0", "-9223372036854775808", True),    # 内側の差は、印を読まない所(外の差)へ出る: 止まる
    (f"f : x ? x - 1\nf (0 - {M})", "-9223372036854775808", True),
    (f"f : x y ? x + y\nf (0 - {M}) (0 - 1)", "-9223372036854775808", True),
    ("f : x ? x * 2\nf (0 - 4611686018427387904)", "-9223372036854775808", True),
    (f"f : x ? x * 1\nf (0 - {M})", f"-{M}", False),
    ("f : x ? 2 * x\nf (0 - 4611686018427387904)", "-9223372036854775808", True),     # 左が字面の積
    (f"f : x ? x + 0\nf (0 - {M})", f"-{M}", False),                                 # 字面 0 の和: 見張りは無い
    (f"f : x y ? x - y\nf (0 - {M}) 1", "-9223372036854775808", True),
    ("u : x ? [1] ' x\nf : x y ? (u x) + y\nf 5 0", "0", False),                     # `!_` の項(印は最小値のビット列)は最小値ではない
    ("u : x ? [1] ' x\nf : x y ? (u x) * y\nf 5 1", "1", False),
    (f"f : x ? x + 1\nf {M}", "!_", False),                     # 本当の溢れ(上へ)
    (f"f : x ? x - 2\nf (0 - {M})", "!_", False),               # 本当の溢れ(下へ)
    ("f : x ? x * 2\nf 4611686018427387904", "!_", False),       # 積の溢れ(下の語は最小値と同じビット列)
    ("f : x ? x * 3\nf (0 - 4611686018427387904)", "!_", False),
    (f"f : x y ? x - y\nf {M} (0 - 1)", "!_", False),
    (f"!!{M}", "-9223372036854775808", False),
    (f"f : x ?\n\t(x - 1) < 0 : 1\n\t2\n\nf (0 - {M})", "1", False),                       # 段階 2: 比べの項は印を読む
    (f"f : x ?\n\t(x - 1) == (0 - {M}) - 1 : 1\n\t2\n\nf (0 - {M})", "1", False),
    (f"f : x y ?\n\t(x * y) < 0 : 1\n\t2\n\nf (0 - 4611686018427387904) 2", "1", False),
    (f"f : x ?\n\tx - 1 < x : 1\n\t2\n\nf (0 - {M})", "1", False),
    (f"f : x ?\n\t(x - 2) < 0 : 1\n\t2\n\nf (0 - {M})", "2", False),                       # 溢れの `!_` は成り立たない
    (f"f : x ? (x - 1) < 0\nf (0 - {M})", "-9223372036854775808", True),
    (f"g : x ?\n\t(1 - x) < 0 : 1\n\t2\n\nf : n ? g (n - {M})\nf 0", "2", False),            # 1 - (0 - MAX) は溢れ(印のビット列だが最小値ではない)                         # 比べの答え(最小値)が返値へ出る: まだ止まる
    ("(0 - 1) << 63", "-9223372036854775808", False),
    ("(0 - 2) ^ 63", "-9223372036854775808", False),
    # --intmin: 返値も値の語と印の対で返す(呼び元が印を読まなければ、呼び元で止まる)
    (f"f : x ? x - 1\nf (0 - {M})", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? x - 1\n\ng : x ?\n\t(f x) < 0 : 1\n\t2\n\ng (0 - {M})", "1", False, ["--intmin"]),
    (f"f : x ?\n\tx > 0 : x - 1\n\tx - 1\n\nf (0 - {M})", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? x - 1\nh : x ? f x\nh (0 - {M})", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? x - 1\n(f (0 - {M})) + 1", f"-{M}", False, ["--intmin"]),                   # 段 3: 和の項も印を読む
    (f"f : x ? x - 1\nf (0 - {M})", "-9223372036854775808", True),                           # 既定: 返値へ出る最小値は止まる
    (f"f : n a ?\n\tn < 1 : a - 1\n\tf (n - 1) a\n\nf 5 (0 - {M})", "-9223372036854775808", False, ["--intmin"]),      # `!_` にならない関数の返値: まだ止まる
    # --intmin(案 D の段 2): 仮引数が最小値を安全に持てる関数へは、最小値の実引数を 1 語の値として渡す
    (f"f : x ? x + 1\nf ((0 - {M}) - 1)", f"-{M}", False, ["--intmin"]),
    (f"f : x ?\n\tx < 0 : 1\n\t2\n\nf ((0 - {M}) - 1)", "1", False, ["--intmin"]),
    (f"f : x ? x * 1\nf ((0 - {M}) - 1)", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? x - 1\nf ((0 - {M}) - 1)", "!_", False, ["--intmin"]),
    (f"f : x ? x / (0 - 1)\nf ((0 - {M}) - 1)", "!_", False, ["--intmin"]),
    (f"f : x ? x / 2\nf ((0 - {M}) - 1)", "-4611686018427387904", False, ["--intmin"]),
    (f"g : x ? x * 1\nh : x ? g x\nh ((0 - {M}) - 1)", "-9223372036854775808", False, ["--intmin"]),
    (f"f : n a ?\n\tn < 1 : a + 0\n\tf (n - 1) a\n\nf 3 ((0 - {M}) - 1)", "-9223372036854775808", False, ["--intmin"]),     # 段 3: 答えが安全に使われる関数(`!_` にならない)は、最小値を 1 語の値で返す
    (f"f : x ? [x]\nf ((0 - {M}) - 1)", "-9223372036854775808", False, ["--intmin"]),          # 長さ 1 の器は、その要素(R24)          # 器へそのまま出る口は安全でない: 呼ぶ所で止まる
    (f"f : x ? x\nf ((0 - {M}) - 1)", "-9223372036854775808", False, ["--intmin"]),                # 仮引数をそのまま返す(`!_` にならない関数)
    (f"f : x ? x\ng : y ? [y]\ng (f ((0 - {M}) - 1))", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? x\ng : y ? [y 1]\ng (f ((0 - {M}) - 1))", "[-9223372036854775808, 1]", False, ["--intmin"]),      # 答えが器の要素へ出る関数
    (f"h : x ?\n\tx : 1\n\t2\n\nh ((0 - {M}) - 1)", "1", False, ["--intmin"]),                         # 枝の条件の最小値は値(成り立つ)
    # `!_` の来る口(`[~v]` と書いた口): 来た `!_` で呼び全体を取り消さない(2026-12-29 の既定の変更で `be 5 (sm r)` が `!_` になっていた)。口は印のビット列を `!_` と読むので、最小値が来れば、違う答えを出さずに止まる
    ("0x20000 # 3\ng : x ? x > 6 & x\nsm : [~v] ? [+] v\nbe : [a] [~q] ? a + ||q||\np : z ? be 5 (sm (g z))\np (@0x20000)", "5", False, ["--intmin", "--real-dev"]),
    ("0x20000 # 3\nsm : [~v] ? [+] v\nbe : [a] [~q] ? a + ||q||\np : [z ~r] ? 1 (be 5 (sm r)) 9\np (@0x20000)", "[1, 5, 9]", False, ["--intmin", "--real-dev"]),
    ("0x20000 # 9\ng : x ? x > 6 & x\nsm : [~v] ? [+] v\nbe : [a] [~q] ? a + ||q||\np : z ? be 5 (sm (g z))\np (@0x20000)", "6", False, ["--intmin", "--real-dev"]),
    (f"0x20000 # 3\nsm : [~v] ? [+] v\np : z ? sm (z - {M} - 4)\np (@0x20000)", "-9223372036854775808", True, ["--intmin", "--real-dev"]),
    (f"0x20000 # 3\nsm : [~v] ? [+] v\nln : [~v] ? ||v||\np : z ? ln (sm (z - {M} - 4))\np (@0x20000)", "1", True, ["--intmin", "--real-dev"]),
    (f"0x20000 # 3\nid : [~v] ? v\np : z ? id (z - {M} - 4)\np (@0x20000)", "[-9223372036854775808]", True, ["--intmin", "--real-dev"]),
    (f"m : (0 - {M}) - 1\nm + 1", f"-{M}", False, ["--intmin"]),                                            # 段 3: 和の項の最小値も対で受ける
    (f"f : x ? (x - 1) + 1\nf (0 - {M})", f"-{M}", False, ["--intmin"]),
    (f"f : x ? (x - 1) - 1\nf (0 - {M})", "!_", False, ["--intmin"]),
    (f"m : (0 - {M}) - 1\nm < 0", "-9223372036854775808", False),                                            # 比べの値(左の項の最小値)
    # --intmin: 器の要素の最小値(器は `!_` の要素を持たないので、範囲の中の印のビット列は最小値)
    (f"f : x ? [x 1]\n(f ((0 - {M}) - 1)) ' 0", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? [x 1]\n((f ((0 - {M}) - 1)) ' 0) + 1", f"-{M}", False, ["--intmin"]),
    (f"f : x ? [x 5]\n(f ((0 - {M}) - 1)) ' 3", "!_", False, ["--intmin"]),
    (f"f : x ? [x 1]\ng : [a ~b] ? a + 0\ng (f ((0 - {M}) - 1))", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? [x 1 2]\n[+] (f ((0 - {M}) - 1))", "-9223372036854775805", False, ["--intmin"]),
    (f"u : x ? [1] ' x\nf : x ? [x (u 5) 1]\n(f ((0 - {M}) - 1)) ' 1", "1", False, ["--intmin"]),          # `!_` の要素は消える
    (f"f : x ? 0x20000 # x\nf ((0 - {M}) - 1)\n@0x20000", "-9223372036854775808", False, ["--intmin", "--real-dev"]),                             # メモリへ書く口(ビット列のまま書く)
    (f"0x20000 # ((0 - {M}) - 1)\n@0x20000", "-9223372036854775808", False, ["--intmin", "--real-dev"]),        # 読んだ語は Int の読みで最小値(2026-12-26 にインタープリタを直した)
    (f"0x20000 # ((0 - {M}) - 1)\n(@0x20000) < 0", "-9223372036854775808", False, ["--intmin", "--real-dev"]),
    (f"0x20000 # ((0 - {M}) - 1)\n(@0x20000) - 1", "!_", False, ["--intmin", "--real-dev"]),
    (f"0x20000 # ((0 - {M}) - 1)\n@0x20000", "-9223372036854775808", True, ["--real-dev", "--no-intmin"]),       # --no-intmin: 書く所で止まる
    # `&` と `|` の答え・条件の最小値(--intmin。2026-12-26)
    (f"f : x ? (x - 1) < 0 & (x - 1)\nf (0 - {M})", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? (x - 1) < 0 & (x - 1)\n(f (0 - {M})) + 1", f"-{M}", False, ["--intmin"]),
    (f"f : x ? ((x - 1) < 0) & 5\nf (0 - {M})", "5", False, ["--intmin"]),
    (f"f : x ? ((x - 1) < 0 & 5) | 6\nf (0 - {M})", "5", False, ["--intmin"]),
    (f"f : x ? ((x - 1) > 0 & 5) | 6\nf (0 - {M})", "6", False, ["--intmin"]),
    (f"f : x ? ((x > 0) & 5) | (x - 1)\nf (0 - {M})", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? (x - 1) | 7\nf (0 - {M})", "-9223372036854775808", False, ["--intmin"]),
    (f"f : x ? ((x - 1) | 7) + 1\nf (0 - {M})", f"-{M}", False, ["--intmin"]),
    (f"f : x ? x > 0 & (x - 1)\nf (0 - {M})", "!_", False, ["--intmin"]),
    (f"f : x ? (x - 1) < 0 & (x - 1)\nf (0 - {M})", "-9223372036854775808", True),                                # 既定: 返値の最小値は止まる
    # 共通部分式(写像の実引数を 2 回読む形)の最小値(--intmin。2026-12-27)
    (f"f : x ? [< 0,] (x - 1) (x + 1)\nf (0 - {M})", "[-9223372036854775808, -9223372036854775806]", False, ["--intmin"]),
    (f"f : x ? [< 0,] (x - 3) (x + 1)\nf (0 - 5)", "[-8, -4]", False, ["--intmin"]),
    (f"f : x ? [> 0,] (x - 1)\nf (0 - {M})", "!_", False, ["--intmin"]),
    (f"f : x ? [< 0,] (x - 1) (x + 1)\nf 5", "!_", False, ["--intmin"]),
    # 字面 -9223372036854775808(alpha1 V5 で値。コンパイラは同じ値の式で読む。2026-12-27)
    ("-9223372036854775808", "-9223372036854775808", False),
    ("(-9223372036854775808) < 0", "-9223372036854775808", False),
    ("x : -9223372036854775808\nx", "-9223372036854775808", False),
    ("(-9223372036854775808) + 1", f"-{M}", True),                                                        # 既定: 算術の項の最小値は止まる
    ("(-9223372036854775808) + 1", f"-{M}", False, ["--intmin"]),
    ("f : x ? x + 1\nf (-9223372036854775808)", f"-{M}", False, ["--intmin"]),
    ("[-9223372036854775808, 3]", "[-9223372036854775808, 3]", False, ["--intmin"]),
    # 字面で割る: |割る数| ≥ 2 なら商は最小値にならない(見張りを置かない。2026-12-27)
    ("f : x ? x / 2\nf (-9223372036854775808)", "-4611686018427387904", False, ["--intmin"]),
    ("f : x ? x / (0 - 2)\nf (-9223372036854775808)", "4611686018427387904", False, ["--intmin"]),
    ("f : x ? x / (0 - 1)\nf (-9223372036854775808)", "!_", False, ["--intmin"]),
    ("f : x ? x / 1\nf (-9223372036854775808)", "-9223372036854775808", False, ["--intmin"]),
    ("f : x ? (x / 10) - 1\nf (-9223372036854775808)", "-922337203685477581", False, ["--intmin"]),
    # 入れ子の枝: 全体が `!_` になりうるかを行の中(範囲を絞った後)で見て、正しい最小値で止まっていた(2027-01-02)
    ("idk : n v ?\n\t(n < 1) : v\n\tidk (n - 1) v\n\nf : x y z ?\n\t(x != y) :\n\t\t((z - 3) > 3) : (7 % z)\n\t\t(z <= 0) : x\n\t\tz\n\t(x + 1)\n\n"
     "(f (idk 1 50) (idk 2 100) (idk 2 77)) + (f (idk 3 (-9223372036854775808)) (idk 2 1) (idk 2 0))", "-9223372036854775801", False, ["--intmin"]),
    ("9223372036854775808", "!_", None),
]
fails = []
def ok(name, cond, info=""):
    print(("ok  " if cond else "NG  ") + name + ("" if cond else "  " + str(info)))
    if not cond: fails.append(name)
D = tempfile.mkdtemp()
env = dict(os.environ, SIGN_SHOW_LAST="1", SIGN_NO_CACHE="1")
qemu = shutil.which("qemu-aarch64") and shutil.which("ld.lld")
if not qemu: print("--  qemu-aarch64 か ld.lld が無いので、機械語の答えは照らさない(CI では照らす)")
for k, (src, want, stops, *fl_) in enumerate(CASES):
    fl_ = fl_[0] if fl_ else ["--no-intmin"]      # 旗の無い件は前の既定(--no-intmin)の振る舞いを見る。--intmin の件は今の既定と同じ
    f = os.path.join(D, f"m{k}.sn"); open(f, "w").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", f], capture_output=True, text=True, env=env, timeout=60)
    got = (r.stdout.strip().split("\n") or [""])[-1]
    ok(f"{src!r} インタープリタ", got == want, (got, r.stderr[-200:]))
    a = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--no-lint", *fl_, "--target=linux", "--elf=" + os.path.join(D, f"m{k}.elf"), "-o", os.path.join(D, f"m{k}.s"), f],
                       capture_output=True, text=True, env=env, timeout=300)
    if stops is None:
        ok(f"{src!r} コンパイラは断る", a.returncode != 0, a.stderr[-200:]); continue
    if not qemu: continue
    if a.returncode: ok(f"{src!r} コンパイル", False, a.stderr[-300:]); continue
    q = subprocess.run(["qemu-aarch64", os.path.join(D, f"m{k}.elf")], capture_output=True, text=True, timeout=20)
    if stops: ok(f"{src!r} 機械語は最小値で止まる", q.returncode == 3 and "Int minimum" in q.stderr, (q.returncode, q.stdout[-100:], q.stderr[-200:]))
    else: ok(f"{src!r} 機械語", q.returncode == 0 and (q.stdout.strip().split("\n") or [""])[-1] == want, (q.returncode, q.stdout[-100:], q.stderr[-200:]))
# 前置 `-` と `|x|` も、最小値に着けば答えが Int の外(2^63)になるので `!_` と int-overflow(V5。算術・`!!` と同じ。インタープリタのみ)
for src, want in [("-(-9223372036854775808)", "!_"), ("neg : a ? -a\nneg (-9223372036854775808)", "!_"), ("|(-9223372036854775808)|", "!_"),
                  (f"-(0 - {M})", M), (f"|(0 - {M})|", M), ("|(-5)|", "5")]:
    f = os.path.join(D, "u.sn"); open(f, "w").write(src + "\n")
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--check-int", f], capture_output=True, text=True, env=env, timeout=60)
    got = (r.stdout.strip().split("\n") or [""])[-1]
    ok(f"{src!r} 単項(インタープリタ)", got == want, (got, r.stderr[-200:]))
# 裸の機械(bare)では、原因の印 7 で止まる
p = os.path.join(D, "b.sn"); open(p, "w").write("f : x ? x - 1\nf (@0x20000)\n")
import io, contextlib
o = io.StringIO()
with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): sign_asm.main([p, "--no-lint", "--no-intmin"])
m = a64emu.Emu(o.getvalue(), b"", 1_000_000); m.mem_w = None
for j in range(8): m.mem[0x20000 + j] = ((-int(M)) & ((1 << 64) - 1)) >> (8 * j) & 0xff
why = m.run()
ok("bare: 最小値で罠 7", why == "trap" and m.r[16] == 7, (why, m.r[16]))
# 段ごとに変わる仮引数が最小値に着く(範囲を広げる下の端を -INT_MAX で止めていて、答えの印が無く `!_` に見えていた。2027-01-01)
for body, want in [("(n < 1) : x\n\t(n < 2) : (f ((-1) - x) (n - 1))\n\tf (x + 1) (n - 1)", int(M) + 1), ("(n < 1) : (x / 2)\n\t(n < 2) : (f ((-1) - x) (n - 1))\n\tf (x + 1) (n - 1)", 1 << 62)]:
    open(p, "w").write("f : x n ?\n\t%s\n\nf 9223372036854775806 (@0x20000)\n" % body)
    for fl in ([], ["--no-peephole", "--no-opt", "--no-range"]):
        o = io.StringIO()
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(io.StringIO()): sign_asm.main([p, "--no-lint"] + fl)
        m = a64emu.Emu(o.getvalue(), b"", 1_000_000); m.mem_w = None; m.mem[0x20000] = 2
        for j in range(1, 8): m.mem[0x20000 + j] = 0
        why = m.run(); got = a64emu.s64(m.r[0])
        ok(f"仮引数が最小値に着く輪 {body.split(chr(10))[0]!r} {fl[:1]}", why == "ret" and got == -want and (want < int(M) or m.r[2] == 0x56), (why, got, m.r[2]))
print(f"{len(fails)} 件 NG" if fails else "全部 ok")
sys.exit(1 if fails else 0)
