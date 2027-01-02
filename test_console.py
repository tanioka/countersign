"""test_console.py — sign_console.py(ライブ・コーディング)の試験。"""
import sample_path          # 試験の置き場と、最後の値の印字を用意する(最初に取り込む)
import io, os, subprocess, sys, tempfile, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sign_interp as si, sign_console as sc

bad = 0
def check(name, got, want):
    global bad
    ok = got == want
    if not ok: bad += 1
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"\n    得た: {got!r}\n    期待: {want!r}"))

DEMO = open(sample_path.sample("live_demo.sn"), encoding="utf-8").read()
tmp = tempfile.mkdtemp()
path = os.path.join(tmp, "g.sn")
def write(src):
    with open(path, "w", encoding="utf-8") as f: f.write(src)
    t = time.time() + write.n; write.n += 1; os.utime(path, (t, t))          # 保存の時刻を必ず進める
write.n = 1

DONE = []
def make(reinit=False):
    disp, timer, inp = sc.setup("null", True, "")
    out = io.StringIO()
    con = sc.Console(path, 60, reinit, out)
    con.display, con.timer = disp, timer
    return con, out

def pix(c): return si.MEMORY.get(0x30000), si.MEMORY.get(0x30008)

def main():
    write(DEMO)
    con, out = make()
    for _ in range(5): con.frame()
    x5, y5 = pix(con)
    check("動き出す(init が 1 回走り、tick が回る)", (con.frames, x5 != 20 * 16), (5, True))
    # 保存で定義が入れ替わる。状態(位置)は続きから
    write(DEMO.replace("BALL : 0xFFCC00", "BALL : 0x00FF00").replace("GRAV : 1", "GRAV : 0"))
    con.frame()
    check("保存すると再読み込みされる", con.loads, 2)
    check("再読み込みでも init は走り直さない(位置が飛ばない)", abs(pix(con)[0] - x5) <= 40 + 16, True)
    vy = si.MEMORY.get(0x300C)
    for _ in range(3): con.frame()
    check("GRAV を 0 にすると縦の速さが変わらない", si.MEMORY.get(0x300C), vy)
    # 構文エラー: 前の定義のまま続ける
    n = con.frames
    write(DEMO + "\nbroken : x ?? (\n")
    con.frame(); con.frame()
    check("構文エラーでも止まらず続ける", con.frames, n + 2)
    check("エラーの場所を知らせる", "エラー" in out.getvalue() and ":" in out.getvalue(), True)
    check("エラーは 1 回だけ(同じ版を読み直さない)", out.getvalue().count("エラー:"), 1)
    # 直して保存すると戻る
    write(DEMO.replace("SIZE : 8", "SIZE : 4"))
    con.frame()
    check("直して保存すると再び読める", con.loads, 3)
    # 実行時のエラー: そのこまで止め、直して保存すると続きから
    write(DEMO.replace("draw : z ? seq4 (clear BG)", "draw : z ? seq4 (nosuch BG)").replace("(rect ((get X) / 16)", "(rect ((get X) / 16)"))
    con.frame()
    paused_after = con.paused
    f = con.frames
    con.frame()
    write(DEMO)
    con.frame()
    check("実行時のエラーは止めて待つ", (paused_after or "エラー" in out.getvalue()), True)
    check("直して保存すると続きから動く", (con.paused, con.frames > f), (False, True))
    # tick が -1 で終わり
    write(DEMO.replace("tick : z ? seq3 (step (get X) (get Y) (get VX) (get VY)) (draw 0) (drain 0)", "tick : z ? 0 - 1"))
    con.frame()
    check("tick が -1 を返すと終わる", con.frame(), False)
    # --reinit: 保存のたびに init
    write(DEMO)
    con, out = make(reinit=True)
    for _ in range(3): con.frame()
    write(DEMO + "\n")
    con.frame()
    check("--reinit は保存のたびに init を呼ぶ(位置が初めに戻る)", si.MEMORY.get(0x30000) <= 20 * 16 + 80, True)
    # 再起動の目印(`再起動: ID`)が変わると、保存でも init をやり直す。変わらなければ続きから
    write(DEMO + "\n`再起動: a1`\n")
    con, out = make()
    for _ in range(5): con.frame()
    write(DEMO.replace("GRAV : 1", "GRAV : 0") + "\n`再起動: a1`\n")
    con.frame()
    check("再起動の目印が同じなら init はやり直さない", si.MEMORY.get(0x30000) > 20 * 16 + 80, True)
    write(DEMO + "\n`再起動: b2`\n")
    con.frame()
    check("再起動の目印が変わると init をやり直す(位置が初めに戻る)", si.MEMORY.get(0x30000) <= 20 * 16 + 80, True)
    # 定義でない行は読まない
    write(DEMO + "\nX # 9999\n")
    con, out = make()
    con.frame()
    check("定義でない行は読まず、知らせる", ("定義でない行が 1" in out.getvalue(), si.MEMORY.get(0x30000) != 9999), (True, True))
    # 最初から壊れていたら待つ
    write("tick : z ? (\n")
    con, out = make()
    con.frame(); con.frame()
    check("最初から壊れていても落ちない", (con.env, con.frames), (None, 0))
    write(DEMO)
    con.frame()
    check("直すと始まる", con.frames, 1)
    # 終わらない再帰: 落ちずに知らせて止まり、直すと続きから動く(init でも tick でも)
    for where, src in (("init", "f : n ? 1 + (f (n + 1))\n\ninit : z ? f 1\n\ntick : z ? 0\n"), ("tick", "f : n ? 1 + (f (n + 1))\n\ntick : z ? f 1\n"), ("tick の同じ呼び", "f : n ? 1 + (f n)\n\ntick : z ? f 1\n")):
        write(src); con, out = make(); con.frame(); con.frame(); p0 = con.paused; n0 = out.getvalue().count("エラー:")
        write("tick : z ? 0\n"); con.frame()
        check(f"終わらない再帰({where}): 知らせて止まり、直すと動く", (p0, n0, con.paused, con.frames > 0), (True, 1, False, True))
    # スイカ版: 動かしたまま定義を替える(果物の置き場は残る)
    SU = open(sample_path.sample("suika_flat.sn"), encoding="utf-8").read()
    i_ = SU.index("\nloop : n q ?"); j_ = SU.index("\nseq8 (runs_all 0)"); rows = [l for l in SU[j_ + 1:].split("\n") if l.strip() and not l.startswith("loop")]
    SU = SU[:i_] + "\ninit : z ?\n\t" + "\n\t".join(rows) + "\n"          # 自分で輪を回す見本を、ゲーム機の形(init・tick)にする
    write(SU)
    con, out = make()
    for _ in range(40): con.frame()
    k0 = si.MEMORY.get(0x30040)
    write(SU.replace("PASSES : 4", "PASSES : 3"))
    for _ in range(40): con.frame()
    check("スイカ版: 保存しても続きから動く(果物の数は残る)", (con.loads, con.paused, si.MEMORY.get(0x30040) >= k0), (2, False, True))
    # --- イベント(コールバック) ---
    EV = """seq2 : a b ? b
seq3 : a b c ? c
A : 0x3000
B : 0x3004
C : 0x3008
L : 0x3100
cnt : z ? seq2 (C # ((@C) + 1)) 0
on_key : code ?
	code = 113 : 0 - 1
	seq3 (A # ((@A) + 1)) (L # code) 0

on_keyup : code ? B # ((@B) + 1)
on_click : x y b ? seq3 (L + 0x4 # x) (L + 0x8 # y) (L + 0xC # b)
on_mouse : x y ? L + 0x10 # (x * 1000 + y)
init : z ? seq3 (A # 0) (B # 0) (C # 0)
tick : z ? cnt 0
"""
    def run_ev(src, script, frames=60, **kw):
        write(src)
        disp, timer, inp = sc.setup("null", True, script)
        out = io.StringIO(); con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
        n = 0
        for _ in range(frames):
            n += 1
            if not con.frame(): break
            timer.write(4, 16)                                  # 仮想の時計を 1 こま分(16ms)進める
        return con, out.getvalue(), n
    con, out, n = run_ev(EV, "100:kd:a,200:ku:a,300:kd:b")
    check("イベント: on_key が 1 回ずつ呼ばれる(code は ASCII)", (si.MEMORY.get(0x3000), si.MEMORY.get(0x3100)), (2, 98))
    check("イベント: on_keyup が呼ばれる", si.MEMORY.get(0x3004), 1)
    con, out, n = run_ev(EV, "100:kd:a,110:kd:a,120:kd:a,130:ku:a")
    check("イベント: 押しっぱなしの自動繰り返しは呼ばない", si.MEMORY.get(0x3000), 1)
    con, out, n = run_ev(EV, "100:md:2:30:40,200:mm:5:6")
    check("イベント: on_click に x y button、on_mouse に x y", (si.MEMORY.get(0x3104), si.MEMORY.get(0x3108), si.MEMORY.get(0x310C), si.MEMORY.get(0x3110)), (30, 40, 2, 5006))
    con, out, n = run_ev(EV, "100:kd:q")
    check("イベント: -1 を返すと終わる", (n < 60, con.frames <= 8), (True, True))
    con, out, n = run_ev(EV, "100:close")
    check("イベント: on_close が無ければ閉じるで終わる", n < 60, True)
    con, out, n = run_ev(EV + "on_close : z ? 0\n", "100:close", frames=30)
    check("イベント: on_close を定義すると、0 を返せば続ける", n, 30)
    con, out, n = run_ev(EV + "on_close : z ? 0 - 1\n", "100:close")
    check("イベント: on_close が -1 を返すと終わる", n < 60, True)
    con, out, n = run_ev(EV.replace("on_keyup : code ? B # ((@B) + 1)", "g : i ? 0\non_keyup : code ? [0 ~+ 0 ~ 5] $g"), "100:kd:a,110:ku:a,200:kd:b", frames=60)
    check("イベント: 関数の誤りは場所を知らせて止める", ("エラー" in out and "on_keyup" in out, con.paused), (True, True))
    write(EV.replace("g : i ? 0\non_keyup : code ? [0 ~+ 0 ~ 5] $g", "on_keyup : code ? 0"))
    con.frame(); con.timer.write(4, 16); con.frame()
    check("イベント: 直して保存すると続きから動く", (con.paused, si.MEMORY.get(0x3000) >= 1), (False, True))
    # 定義しなければ行列に触れない(従来のゲームが自分で読める)
    con, out, n = run_ev("""A : 0x3000
inp : 0x9300000
init : z ? A # 0
tick : z ? A # (@(inp + 0x00))
""", "50:kd:a,60:kd:b", frames=20)
    check("イベントを定義しなければ、出来事の行列に触れない", si.MEMORY.get(0x3000), 2)
    # 保存で定義が入れ替わる: 途中で on_key の中身を替える
    write(EV)
    disp, timer, inp = sc.setup("null", True, "100:kd:a,400:kd:b")
    out = io.StringIO(); con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
    for _ in range(12): con.frame(); timer.write(4, 16)
    write(EV.replace("seq3 (A # ((@A) + 1)) (L # code) 0", "seq3 (A # ((@A) + 10)) (L # code) 0"))
    for _ in range(40): con.frame(); timer.write(4, 16)
    check("イベント: 動かしたまま on_key を替えられる(1 + 10)", si.MEMORY.get(0x3000), 11)
    # --- スプライト(BLIT)の見本 ---
    SP = open(sample_path.sample("sprite_demo.sn"), encoding="utf-8").read()
    def run_sp(script, frames):
        write(SP)
        disp, timer, inp = sc.setup("null:96x96", True, script)
        out = io.StringIO(); con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
        for _ in range(frames): con.frame(); timer.write(4, 16)
        return disp, out.getvalue()
    d, out = run_sp("", 3)
    W = 96
    check("スプライト: 絵が置かれる(2 倍。上段の黄、白目、黒目、透明の角)", (d.pix[40 * W + 44], d.pix[44 * W + 44], d.pix[46 * W + 46], d.pix[40 * W + 40], out), (0xFFCC00, 0xFFFFFF, 0x202020, 0x101830, ""))
    d, out = run_sp("20:kd:28", 5)                                   # 左へ 4 動いて、左右反転(X=36)
    check("スプライト: 向きで左右反転(黒目の位置が入れ替わる)", (d.pix[46 * W + 38], d.pix[46 * W + 46]), (0x202020, 0xFFFFFF))
    d, out = run_sp("20:kd:30", 5)                                   # 拡大 3
    check("スプライト: 拡大が変わる(3 倍)", d.pix[50 * W + 50], 0x202020)
    # --- 時計のアラーム(on_timer) ---
    TM = """
tm : 0x9200000
id_ : tm + 0x08
after : tm + 0x0C
every : tm + 0x10
cancel : tm + 0x14
seq2 : a b ? b
seq3 : a b c ? c
log : i ? seq2 ((0x3200 + (0x4 * (@0x3200)) + 0x4) # i) ((0x3200) # ((@0x3200) + 1))
stop : id ?
	id = 9 : 0 - 1
	0

on_timer : id ? seq2 (log id) (stop id)
init : z ? seq3 (0x3200 # 0) ((id_ # 1) | 0) ((after # 50) | 0)
tick : z ? 0
"""
    def run_tm(src, frames, extra=None):
        write(src)
        disp, timer, inp = sc.setup("null", True, "")
        out = io.StringIO(); con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
        for k in range(frames):
            if extra: extra(k, timer)
            if not con.frame(): break
            timer.write(4, 16)
        return con, out.getvalue(), timer
    con, out, timer = run_tm(TM, 10)
    check("タイマー: 50 ミリ秒後に 1 回だけ on_timer が呼ばれる", (si.MEMORY.get(0x3200), si.MEMORY.get(0x3204), out), (1, 1, ""))
    EV2 = TM.replace("((after # 50) | 0)", "((every # 40) | 0)")
    con, out, timer = run_tm(EV2, 20)                                  # 320 ms → 40 ごと = 7 回(こまは 16 ms 刻み)
    check("タイマー: n ミリ秒ごとに何度も呼ばれる", si.MEMORY.get(0x3200) in (6, 7, 8), True)
    EV3 = TM.replace("((after # 50) | 0)", "((after # 50) | 0) ((id_ # 2) | 0) ((after # 100) | 0)").replace("seq3 (0x3200 # 0) ((id_ # 1) | 0) (", "seq5 (0x3200 # 0) ((id_ # 1) | 0) (").replace("| 0)\ntick", "| 0) 0 0\ntick")
    EV3 = TM.replace("init : z ? seq3 (0x3200 # 0) ((id_ # 1) | 0) ((after # 50) | 0)", "seq5 : a b c d e ? e\ninit : z ? seq5 (0x3200 # 0) ((id_ # 1) | 0) ((after # 50) | 0) ((id_ # 2) | 0) ((after # 100) | 0)")
    con, out, timer = run_tm(EV3, 12)
    check("タイマー: 番号ごとに違う時刻で、早い順に呼ばれる", (si.MEMORY.get(0x3200), si.MEMORY.get(0x3204), si.MEMORY.get(0x3208)), (2, 1, 2))
    EV4 = EV3.replace("((after # 100) | 0)", "((after # 100) | 0) ((cancel # 2) | 0)").replace("seq5 (0x3200 # 0)", "seq6 (0x3200 # 0)").replace("init : z ? seq6", "seq6 : a b c d e f ? f\ninit : z ? seq6")
    con, out, timer = run_tm(EV4, 12)
    check("タイマー: 取り消すと鳴らない", (si.MEMORY.get(0x3200), si.MEMORY.get(0x3204)), (1, 1))
    EV5 = TM.replace("((after # 50) | 0)", "((id_ # 9) | 0) ((after # 20) | 0)").replace("seq3 (0x3200 # 0) ((id_ # 1) | 0) (", "seq5 : a b c d e ? e\ninit : z ? seq5 (0x3200 # 0) ((id_ # 1) | 0) ((after # 10) | 0) ((id_ # 9) | 0) (").replace("init : z ? seq3","init0 : z ? seq3")
    con, out, timer = run_tm(EV5, 50)
    check("タイマー: on_timer が -1 を返すと終わる", con.frames < 50, True)
    NOT = TM.replace("on_timer", "on_timerX")
    con, out, timer = run_tm(NOT, 10)
    check("タイマー: on_timer が無ければ何も起きない", (si.MEMORY.get(0x3200), out), (0, ""))

    # tick が無い
    write("init : z ? 0\n")
    con, out = make()
    con.frame()
    check("tick が無いと知らせて待つ", "tick が定義されていません" in out.getvalue(), True)

HERE = os.path.dirname(os.path.abspath(__file__))
# --- 定義の順番: 関数の枝が後ろの値の名前を使う・値の定義が後ろの値を使う(sign.py と同じ)。2026-12-19 まで、前者は「`!_` と分かる値」の G22 で動かず、後者は黙って `!_` と見ていた ---
d_ = tempfile.mkdtemp(); p_ = os.path.join(d_, "ord.sn")
open(p_, "w", encoding="utf-8").write("`std.sn`@~\nA : B + 1\nB : 2\npick : k ?\n\tk = 1 : C\n\t5\n\nC : 0r60D070\ninit : z ? seq2 (println_int A) (println_int (pick 2))\ntick : z ? 0\n")
r = subprocess.run([sys.executable, os.path.join(HERE, "sign_console.py"), p_, "--display=null", "--frames=1"], capture_output=True, text=True, timeout=60)
check("定義の順番に依らない", (r.returncode, r.stdout, r.stderr), (0, "3\n5\n", ""))
# --- 見本は全部、ゲーム機でエラーも警告も無く動く ---
import glob, re, shutil
for f in sorted(glob.glob(os.path.join(HERE, "samples", "*.sn")) + glob.glob(os.path.join(HERE, "sign_projects", "*.sn"))):
    if not re.search(r"(?m)^(tick|on_key|on_timer) *:", open(f, encoding="utf-8").read()): continue
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign_console.py"), f, "--display=null", "--gpio=fake:quiet", "--frames=5"], capture_output=True, text=True, timeout=120)
    check("見本 %s がゲーム機で動く" % os.path.basename(f), (r.returncode, re.findall(r"(?:エラー|警告).*", r.stdout + r.stderr)[:2]), (0, []))

# --- 窓を開けないとき(tkinter が無い・画面が無い): トレースバックで落ちず、理由を知らせて「窓が閉じられた」ことにして終わる ---
code = ("import sys, runpy; sys.modules['tkinter'] = None; sys.argv = ['sign_console.py', %r, '--display=window:4:96x96']; "
        "runpy.run_path(%r, run_name='__main__')") % (sample_path.sample("star_catch.sn"), os.path.join(HERE, "sign_console.py"))
r = subprocess.run([sys.executable, "-c", code], capture_output=True, timeout=60)
e = r.stderr.decode()
check("窓を開けない: 理由を知らせて終わる(トレースバックなし・終了コード 0)", (r.returncode, "Traceback" in e, "エラー: 窓を開けません" in e), (0, False, True))

# --- 窓は専用のスレッドで動く: 窓のスレッドが 1 秒止まっても(Windows で窓をつかんで動かしている間の代役)、プログラムは進み続ける ---
# tkinter の入った Python と xvfb-run(画面の代役)があるときだけ。無ければ飛ばす
STALL = r"""
import sys, time, os, io
sys.path.insert(0, %r)
import sign_gfx, sign_console as sc, sign_interp as si
stall = {}
orig = sign_gfx.Display.take_focus
def tf(self, root):
    orig(self, root)
    def block(): stall["t0"] = time.monotonic(); time.sleep(1.0); stall["t1"] = time.monotonic()
    root.after(300, block)
sign_gfx.Display.take_focus = tf
d = os.path.join(%r, "stall.sn")
open(d, "w").write("gfx : 4x9100000\nn : 0x200000\ninit : x ? (n # 0)\ntick : x ?\n\tn # ((@n) + 1)\n\t(gfx + 0x14) # 3\n\t0\n")
out = io.StringIO()
def go():
    disp, timer, inp = sc.setup("window:2:32x32", False, "")
    con = sc.Console(d, 60, False, out); con.display, con.timer = disp, timer
    t0 = time.monotonic(); marks = []
    while time.monotonic() - t0 < 2.0:
        con.frame(); marks.append((time.monotonic(), si.MEMORY.get(0x200000))); timer.write(4, 16)
    con.close()
    a, b = stall["t0"], stall["t1"]
    during = [n for t, n in marks if a + 0.1 < t < b - 0.1]
    print("STALL", during[-1] - during[0] if during else 0, "OPEN", disp.win is None)
si.run_with_big_stack(go)
""" % (HERE, tempfile.mkdtemp())
pys = [p for p in [sys.executable, "python3.12", "python3.13", "python3.11", "python3"] if shutil.which(p) and subprocess.run([p, "-c", "import tkinter"], capture_output=True).returncode == 0]
if pys and shutil.which("xvfb-run"):
    r = subprocess.run(["xvfb-run", "-a", pys[0], "-c", STALL], capture_output=True, text=True, timeout=120)
    m = re.search(r"STALL (\d+) OPEN (\w+)", r.stdout)      # 止まれば 0〜1 こま、止まらなければ 48 こまほど。混んだ機械では減るので、10 で見分ける(30 では CI で時々落ちた)
    check("窓のスレッドが 1 秒止まっても、プログラムのこまは進む(0.8 秒で 10 こまより多い)・終わると窓のスレッドを片付ける",
          (bool(m) and int(m.group(1)) > 10, m and m.group(2), "Traceback" in r.stderr), (True, "True", False))
else:
    print("飛ばす  窓のスレッドの試験(tkinter の入った Python か xvfb-run が無い)")

si.run_with_big_stack(lambda: (main(), DONE.append(1)))
if not DONE: bad += 1; print("NG  途中で落ちた")          # 別のスレッドの例外は、ここへ伝わらない
print("\n" + ("全部通った" if not bad else f"{bad} 件 食い違い")); sys.exit(1 if bad else 0)
