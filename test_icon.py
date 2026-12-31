"""test_icon.py — ゲームの窓のアイコン(countersign のロゴ。assets/countersign_<大きさ>.png)の試験。
tkinter も画面も要らない(tk の代わりの物で、iconphoto に渡す物を確かめる)。"""
import os, struct, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_gfx

bad = 0
def check(name, got, want):
    global bad
    ok = got == want
    if not ok: bad += 1
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"\n    得た: {got!r}\n    期待: {want!r}"))

def png_size(p):
    d = open(p, "rb").read(26)
    return (d[:8] == b"\x89PNG\r\n\x1a\n", struct.unpack(">II", d[16:24]), d[25])   # 署名・幅と高さ・色の種類(6 = RGBA)

check("アイコン: 6 つの大きさの PNG がある(RGBA、透明の周り)",
      [png_size(os.path.join(HERE, "assets", f"countersign_{n}.png")) for n in sign_gfx.ICON_SIZES],
      [(True, (n, n), 6) for n in sign_gfx.ICON_SIZES])

class FakeImg:
    def __init__(self, file): self.file = file
class FakeTk:
    @staticmethod
    def PhotoImage(file): return FakeImg(file)
class FakeRoot:
    def __init__(self): self.calls = []
    def iconphoto(self, default, *imgs): self.calls.append((default, [os.path.basename(i.file) for i in imgs]))

r = FakeRoot(); sign_gfx.set_icon(r, FakeTk)
check("アイコン: 窓に全部の大きさを渡し(OS が合う物を選ぶ)、後で開く窓にも使う", r.calls, [(True, [f"countersign_{n}.png" for n in sign_gfx.ICON_SIZES])])
check("アイコン: 渡した画像を持っておく(捨てられると消える)", len(getattr(r, "_sign_icons", [])), len(sign_gfx.ICON_SIZES))

old = sign_gfx.ICON_DIR; sign_gfx.ICON_DIR = tempfile.mkdtemp()
r = FakeRoot(); sign_gfx.set_icon(r, FakeTk)
check("アイコン: ファイルが無ければ何もしない(窓は開ける)", r.calls, [])
sign_gfx.ICON_DIR = old
class BadTk:
    @staticmethod
    def PhotoImage(file): raise RuntimeError("PNG を読めない Tk")
r = FakeRoot(); sign_gfx.set_icon(r, BadTk)
check("アイコン: 画像を読めない Tk でも落ちない", r.calls, [])
class BadRoot(FakeRoot):
    def iconphoto(self, default, *imgs): raise RuntimeError("iconphoto が無い")
r = BadRoot(); sign_gfx.set_icon(r, FakeTk)
check("アイコン: iconphoto が失敗しても落ちない", r.calls, [])

print("\n" + ("全部通った" if not bad else f"{bad} 件 食い違い")); sys.exit(1 if bad else 0)
