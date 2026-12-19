#!/usr/bin/env python3
"""README の絵(docs/images/*.gif)を、見本を本当に走らせて作り直す。Pillow が要る。  python3 tools/make_readme_images.py"""
import glob, os, random, subprocess, sys, tempfile
from PIL import Image
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); OUT = os.path.join(ROOT, "docs", "images")


def play():                                       # スイカゲームの入力: 左右へ動かして落とす、を繰り返す(種は固定)
    r = random.Random(5); t = 200; out = []
    for _ in range(22):
        k = r.choice((28, 29)); d = r.randrange(60, 620, 20)
        out += ["%d:kd:%d" % (t, k), "%d:ku:%d" % (t + d, k), "%d:kd:32" % (t + d + 40), "%d:ku:32" % (t + d + 60)]; t += d + 480
    return ",".join(out + ["%d:kd:113" % (t + 1500)])


def frames(args):
    d = tempfile.mkdtemp(); r = subprocess.run([sys.executable] + [a.replace("OUT", os.path.join(d, "f{n}.png")) for a in args], cwd=ROOT, capture_output=True, text=True)
    fs = sorted(glob.glob(os.path.join(d, "f*.png")), key=lambda p: int(os.path.basename(p)[1:-4]))
    if not fs: sys.exit("絵が出ません: %s\n%s" % (args, r.stderr[-500:]))
    return [Image.open(f).convert("RGB") for f in fs]


def gif(name, ims, step, scale, ms):
    ims = ims[::step]; cols = sorted({c for im in ims for _, c in im.getcolors(1 << 16)})       # 色は全部のこまから集める
    if len(cols) > 256: sys.exit("色が多すぎます: " + name)
    pal = Image.new("P", (1, 1)); pal.putpalette([v for c in cols + [cols[0]] * (256 - len(cols)) for v in c]); out = [im.resize((im.width * scale, im.height * scale), Image.NEAREST).quantize(palette=pal, dither=0) for im in ims]
    p = os.path.join(OUT, name); out[0].save(p, save_all=True, append_images=out[1:], duration=[ms] * (len(out) - 1) + [2000], loop=0, optimize=False)
    print("%s  %d こま  %d KB" % (name, len(out), os.path.getsize(p) // 1024))


os.makedirs(OUT, exist_ok=True)
a = frames(["sign.py", "samples/suika_flat.sn", "--display=png:OUT:80x104", "--timer=virtual", "--input=" + play()]); gif("suika.gif", a, max(1, len(a) // 150), 3, 100)
b = frames(["sign_console.py", "samples/sort_viz.sn", "--display=png:OUT:128x64", "--frames=320"]); gif("sort.gif", b, 3, 3, 60)
c = frames(["sign_console.py", "samples/life.sn", "--display=png:OUT:128x96", "--frames=200"]); gif("life.gif", c, 2, 3, 100)
