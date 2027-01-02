"""test_addr_key.py — 番地を字面の数で引く形(alpha1 R26)を、コンパイラが処理系と同じに読む: `p ' 0` は `@p`、`p ' k` は k 語先の中身、`p ' k~` は k 語ずらした番地(layer 0〜3)。
前は、番地を運ぶ名前・書き込みの答え(`0x10000 # 5` は番地)を引くと、長さ 1 の数として読んで黙って `!_` を出していた。
`v : w ' 0` は、メモリの読みだと気づかずに後ろの書き込みの後へ運び、書いた後の値を出していた(layer に依らない)。
出せない形は、名指しで断る。違う答えは 1 つも許さない。"""
import os, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
LAYER = sys.argv[1] if len(sys.argv) > 1 else ""
if not LAYER:                                                   # layer は今の場所の option.ms で決まるので、layer ごとに別の置き場で走らせる
    import subprocess
    rc = 0
    for n in ("1", "4"):
        d = tempfile.mkdtemp(); open(os.path.join(d, "option.ms"), "w").write("layer : %s\n" % n)
        rc |= subprocess.run([sys.executable, os.path.abspath(__file__), n], env={**os.environ, "TMPDIR": d}).returncode
    print("\n" + ("全部通った" if not rc else "食い違いがある")); sys.exit(rc)
import test_slots as T
bad = 0; T.comp("1\n")      # 置き場の option.ms は、コンパイラが 1 度走ってから効く
Q = "0x10000 # 5\n0x10008 # 7\n"
OK = {      # 源 -> 番地なら数で、layer 1 の答え。出せる事も見る
    "w : 0x10000\nw ' 1~": "65544", "w : 0x10000 # 5\nw ' 1~": "65544", "(0x10000 # 5) ' 2~": "65552", "w : 4x10000\nw ' 2~": "65544", "2x10000 ' 1~": "65538", "(0x10000 ' 1~) ' 1~": "65552", "0x10000 ' 0~": "65536",
    "0x10000 ' -1~": "!_", Q + "w : 0x10000\nw ' 1": "7", Q + "(0x10000 # 4) ' 1": "7", Q + "0x10000 ' 0": "5", "4x10004 # 7\n4x10000 ' 1": "7", "g : p ? @p\n\n" + Q + "g (0x10000 ' 1~)": "7",
    "set : x ? 0x10000 # x\nw : set 3\nw ' 1~": "65544", "w : 0x10000\nf : w ? w ' 0\n\nf 5": "5", "w : 0x10000\np : [\n\tw : 5 6\n\tb : w ' 1\n]\n\np ' b": "6", Q + "[(0x10000 # 4) , 9] ' 1": "9"}
MAY = [     # 出せなければ断る。答えは処理系と同じ
    Q + "w : 0x10000\nv : w ' 0\n0x10000 # 9\nv", "w : 0x10000 # 5\nv : w ' 0\n0x10000 # 9\nv", Q + "v : 0x10000 ' 0\n0x10000 # 9\nv", Q + "w : 0x10000\nv : w ' 0\n0x10008 # 9\nv + 1", Q + "v : 0x10000 ' 0\nv + v",
    "f : p ? p ' 1~\n\nf 0x10000", "f : p ? (p # 3) ' 1~\n\nf 0x10000", "f : p ? p ' 1\n\n" + Q + "f 0x10000", Q + "v : 3 < 2\n[(0x10000 # 4) , v] ' 1", Q + "[0x10000 , ((@0x10008) > 9)] ' 1", Q + "q : (0x10000 # 4) , ((@0x10008) > 9)\nq ' 1",
    Q + "w : 0x10000\nv : w ' 1\n0x10008 # 9\nv", "[1 2 3] ' 1~", "5 ' 1~", "xs : 4 5 6\nxs ' 1~"]
def num(s): return str(int(s, 16)) if s.startswith("0x") else s
for src in list(OK) + MAY:
    w, c = T.interp(src + "\n"), T.comp(src + "\n"); no = c.startswith("断り") or c == "罠"
    ok = (no or T.norm(num(w)) == T.norm(num(c))) and (LAYER != "1" or src not in OK or not no and num(c) == OK[src] == num(w))
    bad += not ok; print("ok  " if ok else "NG  ", "layer", LAYER, repr(src), "" if ok else (w, c))
sys.exit(1 if bad else 0)
