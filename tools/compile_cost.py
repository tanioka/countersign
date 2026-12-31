#!/usr/bin/env python3
"""compile_cost.py — この機械で、コンパイル(Sign の源 → アセンブリ)にかかる時間とメモリを測る。Windows・Linux・Raspberry Pi・Mac で同じに使える。
使い方: python3 tools/compile_cost.py [--quick] [--rounds=3] [源.sn …]
  何も付けなければ、大きさの違う見本 9 本を 3 回ずつ測って、まん中の値を出す(1 回が 20 秒を超える物は 1 回だけ)。
  --quick     いちばん大きい見本(suika_flat)を抜く
  --rounds=N  測る回数
  源.sn …     見本の代わりに測る源
時間は、起動から終わりまでの実時間。メモリは、そのプロセスが実際に使った最大(Windows はピーク ワーキング セット、ほかは最大 RSS)。
測る物は、作業用の一時フォルダにだけ書く。clang・ld.lld は要らない(アセンブリまで)。"""
import json, os, platform, statistics, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REAL = ["--real-dev", "--charset=utf32"]
SET = [("fib_bench", []), ("lt", []), ("mt", []), ("sqlite_demo", []), ("aht25_demo", []), ("font_demo", []), ("star_catch", REAL), ("star_rain", REAL), ("suika_flat", [])]


def peak_mb():
    """このプロセスが今までに使った最大のメモリ(MB)"""
    if os.name == "nt":
        import ctypes
        from ctypes import wintypes as w
        class C(ctypes.Structure):
            _fields_ = [("cb", w.DWORD), ("PageFaultCount", w.DWORD)] + [(n, ctypes.c_size_t) for n in ("PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage", "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage")]
        c = C(); c.cb = ctypes.sizeof(c)
        k = ctypes.WinDLL("kernel32", use_last_error=True); k.GetCurrentProcess.restype = w.HANDLE
        f = k.K32GetProcessMemoryInfo; f.argtypes = [w.HANDLE, ctypes.POINTER(C), w.DWORD]; f.restype = w.BOOL
        return c.PeakWorkingSetSize / 2 ** 20 if f(k.GetCurrentProcess(), ctypes.byref(c), c.cb) else None
    import resource
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2 ** 20 if sys.platform == "darwin" else 1024)


def child(note, argv):
    """測られる側: sign.py と同じ入り方でコンパイルし、使ったメモリを note に書く。
    親から測ると、Windows の仮想環境では、間に入る python.exe のメモリを測ってしまうため、自分で測る"""
    sys.path.insert(0, HERE); sys.argv = [os.path.join(HERE, "sign.py")] + argv; rc = 0
    import sign_interp
    try: sign_interp._cli()
    except SystemExit as e: rc = e.code if isinstance(e.code, int) else 0 if e.code is None else 1
    with open(note, "w") as f: json.dump({"rc": rc, "mb": peak_mb()}, f)
    sys.exit(rc)


def one(src, flags, work, memo):
    """1 回コンパイルする → (秒, MB, 命令の数) か、断りの文(str)。memo: コンパイルの結果の覚えの置き場(空なら、初めての源と同じ)"""
    out, note = os.path.join(work, "out.s"), os.path.join(work, "note.json")
    for p in (out, note):
        if os.path.exists(p): os.remove(p)
    env = dict(os.environ, PYTHONIOENCODING="utf-8")
    for k in ("PYTHONDONTWRITEBYTECODE", "SIGN_NO_CACHE"): env.pop(k, None)
    env["SIGN_CACHE_DIR"] = os.path.join(work, memo); env["PYTHONPYCACHEPREFIX"] = os.path.join(work, "cache")      # 翻訳した物(.pyc)は、作業用の一時フォルダへ
    t = time.perf_counter()
    r = subprocess.run([sys.executable, os.path.abspath(__file__), "--child", note, "--asm", src, "--target=linux", "--no-lint", "-o", out] + flags, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, env=env)
    t = time.perf_counter() - t; said = [l for l in r.stderr.decode("utf-8", "replace").split("\n") if l.strip()]
    err = next((l for l in said if "エラー" in l or "出せません" in l), said[-1] if said else "")
    try:
        with open(note) as f: n = json.load(f)
    except (OSError, ValueError): return err or "途中で終わりました(終了コード %d)" % r.returncode
    if n["rc"] or not os.path.exists(out): return err or "出せませんでした"
    with open(out, encoding="utf-8") as f: ins = sum(1 for l in f if l[:1] in " \t" and l.strip() and l.strip()[0] not in "./#")
    return t, n["mb"], ins


def machine():
    """機械の説明(行の並び)"""
    def read(p):
        try:
            with open(p, encoding="utf-8", errors="replace") as f: return f.read()
        except OSError: return ""
    def ask(*c):
        try: return subprocess.run(c, capture_output=True, text=True, timeout=10).stdout.strip()
        except (OSError, subprocess.TimeoutExpired): return ""
    cpu = read("/proc/device-tree/model").strip("\0\n") or next((l.split(":", 1)[1].strip() for l in read("/proc/cpuinfo").split("\n") if l.startswith("model name")), "")
    if sys.platform == "darwin": cpu = ask("sysctl", "-n", "machdep.cpu.brand_string")
    if os.name == "nt":
        import winreg
        try:
            with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"HARDWARE\DESCRIPTION\System\CentralProcessor\0") as k: cpu = winreg.QueryValueEx(k, "ProcessorNameString")[0].strip()
        except OSError: cpu = platform.processor()
    mem = next((int(l.split()[1]) // 1024 for l in read("/proc/meminfo").split("\n") if l.startswith("MemTotal:")), None)
    out = ["機械: %s(%s、CPU %s 本%s)" % (cpu or "不明", platform.machine(), os.cpu_count(), "、メモリ %d MB" % mem if mem else ""), "OS: %s / Python %s" % (platform.platform(), platform.python_version())]
    hot = [x for x in (ask("vcgencmd", c) if len(c.split()) == 1 else ask("vcgencmd", *c.split()) for c in ("measure_temp", "get_throttled", "measure_clock arm")) if x]
    if hot: out.append("状態: " + "  ".join(hot))
    ver = ask("git", "-C", HERE, "log", "-1", "--date=short", "--format=%h %cd"); out.append("版: " + (ver or "不明(git の置き場でない)"))
    return out


def width(s): return sum(2 if ord(c) > 0x2E7F else 1 for c in s)
def cell(s, n, right=True): p = " " * max(0, n - width(s)); return p + s if right else s + p


def main(argv):
    if argv[:1] == ["--child"]: return child(argv[1], argv[2:])
    for f in (sys.stdout, sys.stderr):                     # Windows の画面の文字の表に無い字で止まらない
        try: f.reconfigure(errors="replace")
        except (AttributeError, ValueError): pass
    rounds, quick, files = 3, False, []
    for a in argv:
        if a in ("-h", "--help"): print(__doc__); return 0
        if a == "--quick": quick = True
        elif a.startswith("--rounds=") and a[9:].isdigit() and int(a[9:]) > 0: rounds = int(a[9:])
        elif a.startswith("-"): print("エラー: 知らないオプションです: %s\n%s" % (a, __doc__), file=sys.stderr); return 1
        else: files.append(a)
    jobs = [(os.path.basename(f), os.path.abspath(f), []) for f in files] or [(n, os.path.join(HERE, "samples", n + ".sn"), fl) for n, fl in SET if not (quick and n == "suika_flat")]
    print("\n".join(machine())); print("%s 本を %d 回ずつ測ります。ほかの重いプログラムは閉じておいてください\n" % (len(jobs), rounds), flush=True)
    bad = 0
    with tempfile.TemporaryDirectory(prefix="sign_cost_") as work:
        tiny = os.path.join(work, "tiny.sn")
        with open(tiny, "w", encoding="utf-8") as f: f.write("1 + 2\n")
        first = one(tiny, [], work, "m")                        # .pyc がまだ無い: コンパイラ自身の翻訳を含む
        if isinstance(first, str): print("エラー: コンパイラが動きません: " + first, file=sys.stderr); return 1
        head = ("源", "命令", "時間(秒)", "ぶれ(秒)", "メモリ(MB)", "2 度目(秒)"); w = (max([14] + [width(j[0]) for j in jobs]), 7, 9, 15, 11, 11)
        print("  ".join(cell(h, n, i > 0) for i, (h, n) in enumerate(zip(head, w))))
        def row(name, rs, again=None):
            ts = [r[0] for r in rs]; mb = [r[1] for r in rs if r[1] is not None]
            print("  ".join(cell(s, n, i > 0) for i, (s, n) in enumerate(zip((name, str(rs[0][2]), "%.2f" % statistics.median(ts), "%.2f-%.2f" % (min(ts), max(ts)) if len(ts) > 1 else "1 回だけ", "%.0f" % max(mb) if mb else "?", "-" if again is None else "%.2f" % again), w))), flush=True)
        row("初回だけ", [first])
        for k, (name, src, fl) in enumerate([("1 + 2 だけ", tiny, [])] + jobs):
            rs = []
            for i in range(rounds):
                r = one(src, fl, work, "m%d_%d" % (k, i))
                if isinstance(r, str): print("%s: 測れません: %s" % (name, r), flush=True); bad += 1; rs = []; break
                rs.append(r)
                if r[0] > 20: break
            if not rs: continue
            r = one(src, fl, work, "m%d_%d" % (k, i)); row(name, rs, None if isinstance(r, str) else r[0])
        end = [l for l in machine() if l.startswith("状態")]
        print("\n「初回だけ」は `1 + 2` を、コンパイラ自身の翻訳(.pyc)が無い所から出した時。2 回目からは「1 + 2 だけ」になる")
        print("「2 度目」は、何も変えずにもう一度コンパイルした時。前に覚えた結果を使う(使わないなら環境変数 SIGN_NO_CACHE=1)")
        if end: print("終わりの" + end[0])
    return 1 if bad else 0


if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
