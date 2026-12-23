"""alpha1 の R116・R64・R24・V9(D2): `#` は場所に書く。インタープリタの答えと、コンパイラが断ること。

場所は `:` で定義した名前・欄・場所を `'` で切り出した物・番地の指す先と、括りの仮引数が丸ごと受けた場所。
番地でない演算子の答え(`a + 0`・2段からの `m~`)・字面・名前を括った `[us]` は場所でなく、書けば `!_` で外は変わらない。
トップレベルの `:` は値を写すので、写した名前は後の `#` で変わらない(D2)。
使う: python3 test_places.py"""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
Q = "'"
CASES = [      # (源, 最後の行の値)  見本は仕様の R116・R64・R24・V9 の物
    ("a : 3\nwr : [~q] ? q # 7\nwr a\na", "7"),
    ("a : 3\na # 7\na", "7"),
    ("a : 3\nwr : [~q] ? q # 7\nwr (a + 0)\na", "3"),
    ("wr : [~q] ? q # 7\nwr 3", "!_"),
    ("m : 1 2 , 3 4\nwr : [~q] ? q # 7\nwr m~", "!_"),
    (f"m : 1 2 , 3 4\nwr : [~q] ? q # 7\nwr m~\nm {Q} 0", "[1, 2]"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr [us]\nus {Q} 0", "1"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr (us)\nus {Q} 0", "1"),
    (f"us : 1 2 3\ng : [~t] ? t\nwr : [~q] ? q # [7 8 9]\nwr (g us)\nus {Q} 0", "1"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr us~\nus {Q} 0", "7"),
    (f"m : 1 2 , 3 4\ng : [~t] ? t {Q} 0\ng m~", "1"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nd : us\nwr us\nd {Q} 0", "1"),
    (f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nd : us\nwr us\nus {Q} 0", "7"),
    (f"us : 1 2 3\ntwo : [~xs] ? xs xs\nwr : [~q] ? q # [7 8 9]\nd : two us\nwr us\nd {Q} 0", "1"),
    (f"us : 1 2 3\nhd : [~x] ? x {Q} 0\nhd us", "1"),
    (f"us : 1 2 3\nhd : [~x] ? x {Q} 0\nhd [us]", "[1, 2, 3]"),
    (f"us : 1 2 3\nhd : [~x] ? x {Q} 0\nhd ~us", "[1, 2, 3]"),
    (f"f : [~x] ? x {Q} 0\nf 3", "3"),
    (f"us : 1 2 3\nus {Q} 1 # 5\nus", "[1, 5, 3]"),
    (f"p : [a : 1]\np {Q} a # 9\np {Q} a", "9"),
    (f"us : 1 2 3\nwr2 : [~q] ? (q {Q} 0) # 9\nwr2 us\nus", "[9, 2, 3]"),
    ("us : 1 2 3\nw1 : [~q] ? q # [7 8 9]\nw2 : [~q] ? w1 q\nw2 us\nus", "[7, 8, 9]"),
    ("i : _\ni # 5", "!_"),
]
sys.path.insert(0, HERE)
import spec_audit as A
fails = []
def ok(name, cond, info=""):
    print(("ok  " if cond else "NG  ") + name + ("" if cond else "  " + str(info)))
    if not cond: fails.append(name)
for src, want in CASES:
    out, err, ws = A.run(src + "\n")
    ok(repr(src), out == want and not err, (out, err))
out, err, ws = A.run(f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr us~\nus {Q} 0\n")
ok("1段の `us~` に書くと spread-write", "spread-write" in ws, ws)
out, err, ws = A.run(f"us : 1 2 3\nwr : [~q] ? q # [7 8 9]\nwr us\nus {Q} 0\n")
ok("名前に書くのは知らせ無し", "spread-write" not in ws, ws)
# コンパイラ: 場所への書き込みは断る(まだ)
if shutil.which("qemu-aarch64") and shutil.which("ld.lld"):
    D = tempfile.mkdtemp()
    for k, src in enumerate(["a : 3\nwr : [~q] ? q # 7\nwr a\na", "a : 3\na # 7\na", f"us : 1 2 3\nus {Q} 1 # 5\nus"]):
        f = os.path.join(D, f"p{k}.sn"); open(f, "w").write(src + "\n")
        a = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--no-lint", "--target=linux", "--elf=" + os.path.join(D, f"p{k}.elf"), "-o", os.path.join(D, f"p{k}.s"), f],
                           capture_output=True, text=True, timeout=300)
        ok(f"{src!r} --asm は断る", a.returncode != 0 and "まだコンパイルできません" in a.stderr, a.stderr[-300:])
print(f"{len(fails)} 件 NG" if fails else "全部 ok")
sys.exit(1 if fails else 0)
