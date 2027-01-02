#!/usr/bin/env python3
"""実機(Raspberry Pi、64 ビットの Raspberry Pi OS)の確認キットを作る。  python3 tools/pi-kit/build.py [出す先(既定 pi-kit)]
出す先/sign-pi-kit/ に bin/(samples/ と src/ を --real-dev --elf で組んだ物)・exp/(同じ源をインタープリタで走らせた標準出力)・in/・iot/・run.sh・broker.py・README.txt を作り、sign-pi-kit.tar.gz にまとめる。
exp/ は作るたびにインタープリタで走らせ直し、tools/pi-kit/exp(リポジトリの基準)と違えば知らせて 1 で終わる(キットは作る)。clang と ld.lld が要る。"""
import os, shutil, subprocess, sys, tarfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import divlat, layout; ROOT = os.path.dirname(os.path.dirname(HERE)); SIGN = os.path.join(ROOT, "sign.py")
CHECK = "draw_circle fib_bench lt mt primes robust_csv se std_demo rot13 echo robust_csv_stdin wordfreq sys_demo regress regress2 regress3 regress4 regress5 regress6 regress7 regress8 regress9".split()          # 走らせて比べる
WIRED = "led_gpio morse_led i2c_scan aht25_demo spi_loopback mqtt_demo".split()                                                           # 配線・ブローカーが要る(run.sh の引数で)
SPEED = [("speed_" + n, s, f) for n in ("fib", "count", "primes", "collatz") for s, f in (("", []), ("_norange", ["--no-range"]), ("_noopt", ["--no-opt"]))]
SPEED += [("speed_" + n, "_nointmin", ["--no-intmin"]) for n in ("fib", "count", "primes", "collatz", "div10", "div7", "mod", "time60")]     # 前の既定(--no-intmin。Int の最小値を印を読む所だけで運ぶ)と今の既定(run.sh intmin)
SPEED += [("speed_" + n, s, f) for n in ("div10", "div7", "mod", "time60") for s, f in (("", []), ("_sdiv", ["--no-rangediv"]), ("_dc", ["--no-rangediv", "--divconst"]))]     # 字面で割る所: 範囲の掛け算(既定)・sdiv(--no-rangediv)・掛け算とずらし(--divconst)(run.sh div)
SPEED += [("speed_" + n, s, f) for s, f in (("_sq", ["--mul32=1"]), ("_nomul", ["--no-mul32"])) for n in ("primes", "collatz", "lcg", "wide", "wide2")] + [("speed_lcg", "", []), ("speed_wide", "", []), ("speed_wide2", "", [])]     # 値が 32 ビットに収まる時だけ短い掛け算を使う(--mul32)か(run.sh mul)
SPEED += [("speed_" + n, "_noearly", ["--no-early"]) for n in ("fib", "tree", "deep")] + [("speed_tree", "", []), ("speed_deep", "", [])]     # すぐ返る呼びを、枠を作る前に返すか(run.sh call)
SPEED += [("speed_" + n, "_nocopies", ["--no-copies"]) for n in ("collatz", "wide", "wide2", "lcg", "primes", "fib", "tree", "deep", "mod", "time60")]     # レジスタの写しを減らすか(run.sh copies)
SPEED += [("speed_" + n, "_notrace", ["--no-trace"]) for n in ("wide", "wide2", "poly", "collatz", "fib")] + [("speed_poly", "", [])]     # 溢れない道を、溢れた道と分けるか(run.sh trace)
SPEED += [(n, s, f) for n in ("speed_fib", "speed_pick") for s, f in (("", []), ("_par2", ["--par=2"]), ("_par4", ["--par=4"]), ("_spec4", ["--par=4", "--par-spec"]), ("_light0", ["--par=4", "--par-light=0"])) if s or n == "speed_pick"]      # 速さの比べ(run.sh speed)
TOLD = {"regress9": (5, 1)}      # 行の打ち切りの知らせの数(標準エラーの resource-shape・resource-depth)。文は処理系とコンパイラで違うので、数だけを比べる
WANT = {"regress9": "1\n2\n5\n8\n3\n1000\n4\n", "regress8": "[0 1 2 3]\n[0 1 2 3 4 5 5 6 7 8]\n[-5 -4 -3 -2 -1 0 0 1 2 3]\n[0 9 4 1 0 1 4 9]\n[1 3 0 2]\n", "regress7": "[1 4 9]\n[3 4]\n6\n3\n[1 2 3]\n[1 4 9]\n[8 10]\n718[8 2 5 5 9]\n[3 4]\nBobby\n", "regress6": "-5\n7\n4\napple\n-12\n0\nXYZ\n[1 4 9 16 25]\n[1 4 9 16 25]\n7\nnegzeropos\nBobby\n25\n", "regress5": "5\n7\n-3\n-1\n0\n-7\n0\n-7\n4611686018427387903\n1\n1152921504606846975\n7\n1\n4611686018427387903\n-4611686018427387903\n-1\n-1152921504606846975\n-7\n-1\n-4611686018427387903\n-4\n0\n-1\n0\n0\n-8\n111\n0\n1\n", "regress4": "77\n77\n77\n5\n77\n2\n77\n2\n-9223372036854775807\n-1\n9223372036854775806\n0\n5\n1000000\n0\n1000\n2\n",
        "regress": "-1\n[-1 2]\n77\n77\n50\n60\n7\n3\n", "regress2": "1\n-1\n5\n2601\n",
        "regress3": "1.5\n2.0\n3.0\n-0.25\n0.3\n0.05\n0.000001\n10.0\n1234567.891\n999999999999999.0\n2\n100\n1\n13\n9\n2\n-1\n0\nPI\n-1\n9\n1\n11\nHello, PiPI\n-1\n5\n-1\n1\n0\nIP\n7\n2\n1\n0\n1\n-3\n"}                                                                                    # 手で求めた答え(続く 2 行の乱数は、評価器の答えと比べる)


def src(n):
    for d in (os.path.join(HERE, "src"), os.path.join(ROOT, "samples"), os.path.join(ROOT, "samples", "ja")):
        p = os.path.join(d, n + ".sn")
        if os.path.exists(p): return p
    raise SystemExit("見本がありません: " + n)


def link(text, path, tmp):
    """アセンブリの文を、静的な実行ファイルにする(sign.py の --elf と同じ組み方)"""
    s, o = os.path.join(tmp, "a.s"), os.path.join(tmp, "a.o"); open(s, "w", encoding="utf-8").write(text)
    for c in ([shutil.which("clang"), "--target=aarch64-linux-gnu", "-c", s, "-o", o], [shutil.which("ld.lld"), "-static", "-e", "_start", "--image-base=0x10000000", o, "-o", path]):
        r = subprocess.run(c, capture_output=True, text=True)
        if r.returncode: raise SystemExit("%s を組めません:\n%s" % (os.path.basename(path), r.stderr[-800:]))
    os.chmod(path, 0o755)


def main():
    out = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "pi-kit")); kit = os.path.join(out, "sign-pi-kit"); shutil.rmtree(kit, ignore_errors=True); bad = []
    for d in ("bin", "exp", "in", "iot", "tmp"): os.makedirs(os.path.join(kit, d))
    env = {**os.environ, "SIGN_SHOW_LAST": "0", "PYTHONIOENCODING": "utf-8", "PYTHONUTF8": "1"}      # Windows でも実機と同じ UTF-8 で出す(管の先の既定は cp932)
    for t_ in ("clang", "ld.lld"):
        if not shutil.which(t_): raise SystemExit("%s が見つかりません(PATH に入れてください)" % t_)
    jobs = [(n, "", []) for n in CHECK + WIRED] + SPEED
    print("組みます: %d 本(数分かかります)" % len(jobs), flush=True)
    for k_, (s, suf, flags) in enumerate(jobs):
        n = s + suf
        print("  [%d/%d] %s" % (k_ + 1, len(jobs), n), flush=True)
        r = subprocess.run([sys.executable, SIGN, "--asm", src(s), "--target=linux", "--real-dev", "--charset=utf32", *flags, "--elf=" + os.path.join(kit, "bin", n)], capture_output=True, text=True)
        if r.returncode or not os.path.exists(os.path.join(kit, "bin", n)): raise SystemExit("%s を組めません:\n%s" % (n, r.stderr[-800:]))
        os.chmod(os.path.join(kit, "bin", n), 0o755)
    for i, k in divlat.jobs(): link(divlat.source(i, k), os.path.join(kit, "bin", divlat.name(i, k)), os.path.join(kit, "tmp"))      # 割り算だけを測る(run.sh sdiv)
    r = subprocess.run([sys.executable, SIGN, "--asm", src("speed_primes"), "--target=linux", "--real-dev", "--charset=utf32"], capture_output=True, text=True, encoding="utf-8", env=env)
    if r.returncode: raise SystemExit("speed_primes を出せません:\n" + r.stderr[-800:])
    link(divlat.narrow(r.stdout), os.path.join(kit, "bin", "speed_primes_divw"), os.path.join(kit, "tmp"))
    for p, fn, vs in [(*q, layout.VERS) for q in layout.PROGS] + [(*q, layout.TVERS) for q in layout.TPROGS]:      # 並ぶ位置だけをずらした物(run.sh align・thread)
        for v in vs:
            r = subprocess.run([sys.executable, SIGN, "--asm", src("speed_" + p), "--target=linux", "--real-dev", "--charset=utf32", *layout.flags(v)], capture_output=True, text=True, encoding="utf-8", env=env)
            if r.returncode: raise SystemExit("speed_%s を出せません:\n%s" % (p, r.stderr[-800:]))
            for s in layout.SHIFTS: link(layout.make(r.stdout, fn, v, s), os.path.join(kit, "bin", layout.name(p, v, s)), os.path.join(kit, "tmp"))
    for p, fn in layout.LPROGS:                    # 輪の頭の位置だけを変えた物(run.sh loop)
        r = subprocess.run([sys.executable, SIGN, "--asm", src("speed_" + p), "--target=linux", "--real-dev", "--charset=utf32"], capture_output=True, text=True, encoding="utf-8", env=env)
        if r.returncode: raise SystemExit("speed_%s を出せません:\n%s" % (p, r.stderr[-800:]))
        for s in layout.HEADS: link(layout.make_loop(r.stdout, fn, s), os.path.join(kit, "bin", layout.name(p, "l", s)), os.path.join(kit, "tmp"))
    print("インタープリタで答えを作ります: %d 本" % len(CHECK), flush=True)
    for n in CHECK:
        i = os.path.join(HERE, "in", n + ".in"); stdin = open(i, "rb").read() if os.path.exists(i) else b""; stdin = stdin.replace(b"\r\n", b"\n") if os.name == "nt" else stdin; opt = ["--sys=" + os.path.join(kit, "tmp")] if n == "sys_demo" else []
        r = subprocess.run([sys.executable, SIGN, "--check-int", src(n), *opt], input=stdin, capture_output=True, env=env, cwd=os.path.join(kit, "tmp")); got = r.stdout
        if os.name == "nt": got = got.replace(b"\r\n", b"\n")      # Windows の標準出力は行の終わりを CRLF にする。実機(Linux)の答えは LF なので揃える
        with open(os.path.join(kit, "exp", n + ".out"), "wb") as f: f.write(got)
        if n in TOLD:
            t_ = tuple(sum(l_.split(b":")[1:2] == [w_] for l_ in r.stderr.splitlines()) for w_ in (b" resource-shape", b" resource-depth"))
            if t_ != TOLD[n]: bad.append(n); print("  %s: 打ち切りの知らせの数 今=%r 基準=%r" % (n, t_, TOLD[n]))
            with open(os.path.join(kit, "exp", n + ".told"), "wb") as f: f.write(b"%d %d\n" % TOLD[n])
        e = os.path.join(HERE, "exp", n + ".out")
        ref = open(e, "rb").read() if os.path.exists(e) else None
        if ref is not None and os.name == "nt": ref = ref.replace(b"\r\n", b"\n")      # 前に取り出した写しは、git が CRLF にしていることがある
        if not got.startswith(WANT.get(n, "").encode()) or (ref is not None and ref != got):
            bad.append(n)
            if ref is not None:                         # どこが違うかを 1 か所だけ見せる(原因を探す手がかり)
                gl, rl = got.split(b"\n"), ref.split(b"\n")
                k = next((i for i in range(max(len(gl), len(rl))) if (gl[i:i+1] or [None]) != (rl[i:i+1] or [None])), 0)
                print("  %s: %d 行目 今=%r 基準=%r%s" % (n, k + 1, (gl[k:k+1] or [b""])[0][:80], (rl[k:k+1] or [b""])[0][:80], ("(終わりの値 %d、標準エラー: %s)" % (r.returncode, r.stderr[-200:].decode("utf-8", "replace").strip())) if r.returncode else ""))
    shutil.rmtree(os.path.join(kit, "tmp"))
    def put_(a_, d_):                               # 実機へ送る文字の物は LF で入れる(Windows の写しが CRLF でも、sh・python3 で動き、比べも合う)
        b_ = open(a_, "rb").read()
        if os.name == "nt": b_ = b_.replace(b"\r\n", b"\n")
        with open(os.path.join(d_, os.path.basename(a_)), "wb") as f_: f_.write(b_)
    for f in ("mqtt_demo.out", "mqtt_broker.log"): put_(os.path.join(HERE, "exp", f), os.path.join(kit, "exp"))
    for f in os.listdir(os.path.join(HERE, "in")): put_(os.path.join(HERE, "in", f), os.path.join(kit, "in"))
    for f in ("run.sh", "broker.py", "speed.py", "divlat.py", "layout.py", "README.txt"): put_(os.path.join(HERE, f), kit)
    r = subprocess.run([sys.executable, SIGN, "--asm", src("iot_demo"), "--target=linux", "--real-dev", "--real-db", "--charset=utf32", "--pi-bundle=" + os.path.join(kit, "iot")], capture_output=True, text=True)
    if r.returncode: raise SystemExit("iot_demo を組めません:\n" + r.stderr[-800:])
    t = os.path.join(out, "sign-pi-kit.tar.gz")
    with tarfile.open(t, "w:gz") as f: f.add(kit, "sign-pi-kit")
    print("作りました: %s(比べる %d 本、配線の要る %d 本、速さの比べ %d 本)" % (t, len(CHECK), len(WIRED) + 1, len(SPEED)))
    if bad: print("基準と違う答え: " + " ".join(bad)); return 1
    return 0


if __name__ == "__main__": sys.exit(main())
