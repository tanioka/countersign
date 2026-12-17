"""overlay.py — 根の試験を、signet-ring の処理系に重ねて走らせる(signet-ring を土台にする切り替えの準備)。
使い方: python3 cross/overlay.py [--part=K/N] [--jobs=J] [--all] [--keep] [試験の名前 …]
写しの作業場に、根のファイル → signet-ring の処理系(*.py・std.sn)→ signet-ring の見本(上と samples/)の順に重ね、cross/overlay_tests.txt の試験を走らせる。
  値の印字: 環境変数 SIGN_SHOW_LAST=1(ファイルの最後の行の値を出す。根の試験は値の印字を見て確かめるので)
  置き場:   作業場も一時フォルダも option.ms の layer : 1(番地を計算する試験が多いので)
--all は一覧に無い試験も走らせる(どれが通るようになったかを見る)。1 つでも落ちれば 1 で終わる。"""
import sys, os, re, glob, shutil, subprocess, tempfile, time, concurrent.futures as F
here = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(here); RING = os.path.join(ROOT, "signet-ring"); LIST = os.path.join(here, "overlay_tests.txt")


def listed(): return [l.split("#")[0].strip() for l in open(LIST, encoding="utf-8") if l.split("#")[0].strip()]


def build():
    d = tempfile.mkdtemp(prefix="overlay_")
    for f in subprocess.run(["git", "-C", ROOT, "ls-files", "-co", "--exclude-standard"], capture_output=True, text=True, check=True).stdout.splitlines():
        if f.startswith(("signet-ring/", "books/", "formal/", ".github/")) or not os.path.isfile(os.path.join(ROOT, f)): continue
        os.makedirs(os.path.dirname(os.path.join(d, f)) or d, exist_ok=True); shutil.copy(os.path.join(ROOT, f), os.path.join(d, f))
    for f in glob.glob(os.path.join(RING, "*.py")) + [os.path.join(RING, x) for x in ("std.sn", "sign_db.c")]:
        if not os.path.basename(f).startswith("test_"): shutil.copy(f, d)
    shutil.copytree(os.path.join(RING, "samples"), os.path.join(d, "samples"))
    for f in glob.glob(os.path.join(RING, "samples", "*.sn")):
        if os.path.basename(f) != "std.sn": shutil.copy(f, d)
    for f in os.listdir(os.path.join(RING, "samples", "ja")):                  # 日本語の見本は samples/ja(charset : utf32)だけに置く
        if f.endswith(".sn") and os.path.exists(os.path.join(d, f)): os.remove(os.path.join(d, f))
    h = os.path.join(d, "sign_scratch.html"); s = open(h, encoding="utf-8").read(); assert "const ADDR_WIDTH = false;" in s          # ブロックが作る源: 番地の幅は仕様どおりの形で
    with open(h, "w", encoding="utf-8") as fh: fh.write(s.replace("const ADDR_WIDTH = false;", "const ADDR_WIDTH = true;"))
    g = os.path.join(d, "sign_projects", "blocks_game.sn"); s = open(g, encoding="utf-8").read(); n = s                                      # 置いてあるゲームも、その形で作り直した物にする
    for x, y in (("(((r * w) + i) * 4)", "(0x4 * ((r * w) + i))"), ("(((@S1C) % 2) * 256)", "(0x100 * ((@S1C) % 2))")): assert x in n, x; n = n.replace(x, y)
    with open(g, "w", encoding="utf-8") as fh: fh.write(n)
    os.makedirs(os.path.join(d, "tmp"))
    with open(os.path.join(d, "option.ms"), "w", encoding="utf-8") as fh: fh.write("layer : 1\n")
    return d


def run(d, t):
    s = time.time(); env = {**os.environ, "SIGN_SHOW_LAST": "1", "TMPDIR": os.path.join(d, "tmp"), "PYTHONDONTWRITEBYTECODE": "1"}
    try: r = subprocess.run([sys.executable, t], cwd=d, capture_output=True, text=True, errors="replace", env=env, timeout=1500); rc, out = r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired as e: rc, out = "時間切れ", (e.stdout or b"").decode("utf-8", "replace")
    return t, rc, time.time() - s, out


def main():
    opt = dict((a[2:].split("=", 1) + [True])[:2] for a in sys.argv[1:] if a.startswith("--")); names = [a if a.endswith(".py") else a + ".py" for a in sys.argv[1:] if not a.startswith("--")]
    if "help" in opt: print(__doc__); return 0
    L = listed(); T = names or (sorted(os.path.basename(f) for f in glob.glob(os.path.join(ROOT, "test_*.py"))) if "all" in opt else L)
    if not names: k, n = map(int, opt.get("part", "0/1").split("/")); T = T[k::n]
    d = build(); bad = []
    try:
        with F.ThreadPoolExecutor(int(opt.get("jobs", os.cpu_count() or 1))) as ex:
            for t, rc, s, out in ex.map(lambda t: run(d, t), T):
                print("%s %s(%d 秒)%s" % ("ok " if rc == 0 else "NG ", t, s, "" if t in L else "  ※ 一覧に無い"), flush=True)
                if rc: bad.append(t); ng = [l for l in out.splitlines() if re.match(r"\s*NG", l)]; print("".join("    " + l[:300] + "\n" for l in (ng[:12] or out.splitlines()[-6:])), end="", flush=True)
    finally:
        if "keep" in opt: print("作業場:", d)
        else: shutil.rmtree(d, ignore_errors=True)
    print("%d 本のうち %d 本が落ちました%s" % (len(T), len(bad), ": " + " ".join(bad) if bad else "")); return 1 if bad else 0


if __name__ == "__main__": sys.exit(main())
