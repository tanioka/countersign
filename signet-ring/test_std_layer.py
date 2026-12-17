#!/usr/bin/env python3
"""std.sn と layer(R62)の試験。  python3 test_std_layer.py
option.ms の無い置き場のファイルは layer 4(アプリ)で、番地の計算は `!_`【仕様】。std.sn は実装の物なので、いつも layer 1 と読む【実装】:
利用者が option.ms を書かなくても print_int が動き、評価器とコンパイラで同じ答えになること。"""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); IMP = "`std.sn`@~\n\n"; FAIL = []


def ev(d, *opt): r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "t.sn", *opt], cwd=d, capture_output=True, text=True, timeout=120); return r.stdout, r.stderr
def co(d, *opt):
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "t.sn", "-o", "t.s", *opt], cwd=d, capture_output=True, text=True, timeout=300)
    if r.returncode: return "断り " + r.stderr
    e = subprocess.run([sys.executable, os.path.join(HERE, "a64emu.py"), "t.s", "/dev/null", "20000000"], cwd=d, capture_output=True, text=True, timeout=300)
    m = re.search(r"end=ret .* out=(b'.*?') devw", e.stdout); return eval(m.group(1)).decode() if m else e.stdout + e.stderr


def check(name, ok, got=""):
    print("ok " if ok else "NG ", name, "" if ok else repr(got)[:300]); None if ok else FAIL.append(name)


def case(name, src, want, files=(), opt=(), compiles=True):
    """want が None なら、評価器は layer の警告を出し、コンパイラは layer を書くよう言って断る"""
    d = tempfile.mkdtemp()
    open(os.path.join(d, "t.sn"), "w", encoding="utf-8").write(src)
    for f, s in files:
        os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
        if s is None: shutil.copy(os.path.join(HERE, "std.sn"), os.path.join(d, f))
        else: open(os.path.join(d, f), "w", encoding="utf-8").write(s)
    out, err = ev(d, *opt)
    if want is None: check(name + " 評価器は警告", "address-layer4" in err, (out, err))
    else: check(name + " 評価器", out == want and "address-layer4" not in err, (out, err))
    for m in ((), ("--strict",)):
        got = co(d, *opt, *m)
        check(name + " コンパイラ" + " ".join(m), got.startswith("断り") and "layer : 1" in got if want is None else got == want, got)
    shutil.rmtree(d)


HELLO = IMP + "println `hello`\nprintln_int (1 + 2)\nprintln_int (max 4 9)\n"
ARR = IMP + "arr_set 4x500000 0 11\narr_set 4x500000 1 22\nprintln_int (arr_sum 4x500000 2)\n"
L1 = ("option.ms", "layer : 1\n"); ADDR = IMP + "p : 4x500000\n(p + 0x4) # 7\nprintln_int (@(p + 0x4))\n"; FN = IMP + "f : q ? q + 0x4\n4x500004 # 7\nprintln_int (@(f 4x500000))\n"
case("std.sn が隣に無い・option.ms 無し", HELLO, "hello\n3\n9\n")
case("std.sn の写しが隣にある・option.ms 無し", HELLO, "hello\n3\n9\n", [("std.sn", None)])
case("負の整数(字下げ 1 行だけの本体の layer)", IMP + "println_int (0 - 1)\nprintln_int_list [(0 - 1) 2]\n", "-1\n[-1 2]\n")
case("番地を std の関数へ渡すだけなら layer 4 でよい", ARR, "33\n")
case("layer 4 の本体で番地を計算する", ADDR, None)
case("layer 4 の本体の関数で番地を計算する", FN, None)
case("layer 1 の本体で番地を計算する", ADDR, "7\n", [L1])
case("layer 1 の本体の関数で番地を計算する", FN, "7\n", [L1])
case("コマンド行の --layer", ADDR, "7\n", opt=("--layer=1",))
for e in ("(1 2 , 3 4)", "[1 2.5]", "[1 `a`]"):                                      # 整数だけの器でなければ何も出さない(std.sn の取り決め【実装】。前は入れ子で出し続けた)
    d = tempfile.mkdtemp(); open(os.path.join(d, "t.sn"), "w", encoding="utf-8").write(IMP + "println_int_list " + e + "\nprintln_int 9\n"); o = ev(d)[0]; check("println_int_list " + e + " は何も出さない", o == "9\n", o); shutil.rmtree(d)
case("--layer 4 でも std は動く", HELLO, "hello\n3\n9\n", [L1], opt=("--layer=4",))
d = tempfile.mkdtemp(); open(os.path.join(d, "t.sn"), "w", encoding="utf-8").write(IMP + "println_int (max 4 9)\n"); open(os.path.join(d, "std.sn"), "w", encoding="utf-8").write("max : a b ? 0x10 + 0x10\n")
out, err = ev(d); check("利用者が書いた別の std.sn は、標準ライブラリと見なさない", "address-layer4" in err, (out, err)); shutil.rmtree(d)
print("全部 ok" if not FAIL else "失敗 %d 件" % len(FAIL)); sys.exit(1 if FAIL else 0)
