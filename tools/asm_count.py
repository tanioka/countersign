#!/usr/bin/env python3
"""asm_count.py — コンパイラの出す命令の数と、模擬機で走った命令の数を、最適化の段ごとに比べる。
使い方: python3 tools/asm_count.py 〈プログラム.sn〉 [段…] [--only=関数名]
  段: base(既定のまま) noopt(--no-opt) nopeep(--no-peephole) peeponly(SIGN_OPT=0。窓の置き換えだけ) noshare(--no-share) nohoist(--no-hoist) nofuse(--no-fuse) norange(--no-range) sir(--via-sir) noearly(--no-early) nothread(--no-thread) nomul32(--no-mul32) nocopies(--no-copies) notrace(--no-trace)
      書かなければ base と noopt
  書いた数: アセンブリの中の命令の行(ラベル・注釈・指令は数えない)。--only を付けると、その関数だけ
  走った数: a64emu.py が実行した命令の数。時間ではない(速さは実機で測る)
  答え:     最後の値(x0。`!_` は !_)と、出力"""
import os, re, subprocess, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, ROOT)
VAR = {"base": ([], {}), "noopt": (["--no-opt"], {}), "nopeep": (["--no-peephole"], {}), "peeponly": ([], {"SIGN_OPT": "0"}),
       "noshare": (["--no-share"], {}), "nohoist": (["--no-hoist"], {}), "nofuse": (["--no-fuse"], {}), "norange": (["--no-range"], {}), "sir": (["--via-sir"], {}), "intmin": (["--intmin"], {}), "divconst": (["--divconst"], {}),
       "noearly": (["--no-early"], {}), "nothread": (["--no-thread"], {}), "nomul32": (["--no-mul32"], {}), "nocopies": (["--no-copies"], {}), "notrace": (["--no-trace"], {})}

def asm(path, var):
    args, env = VAR[var]
    r = subprocess.run([sys.executable, os.path.join(ROOT, "sign.py"), "--asm", path, "--no-lint", *args], capture_output=True, text=True, env=dict(os.environ, **env))
    if r.returncode: sys.exit(r.stderr.strip() or "出せません")
    return r.stdout

def static(text, only=None):
    n = 0; here = None; data = False
    for l in text.split("\n"):
        s = l.split("//")[0].rstrip()
        if not s: continue
        m = re.match(r"^([A-Za-z_][\w.$]*):", s)
        if m: here = m.group(1)
        st = s.strip()
        if st.startswith(".section") or st.startswith(".data") or st.startswith(".bss"): data = ".text" not in st
        elif st.startswith(".text"): data = False
        if s[0] in " \t" and st != "nop" and not st.startswith(".") and not data and (only is None or here == only): n += 1
    return n

def dynamic(text):
    import a64emu
    e = a64emu.Emu(text, b"", 2_000_000_000); e.prof = {}
    why = e.run(); x0 = a64emu.s64(e.r[0])
    out = bytes(e.out).decode("utf-8", "replace").strip()
    return sum(e.prof.values()), ("" if why == "ret" else str(why) + " ") + ("!_" if x0 == -(1 << 63) else str(x0)) + (" 出力 " + out.replace("\n", " ") if out else "")

def main(argv):
    only = next((a[7:] for a in argv if a.startswith("--only=")), None); a = [x for x in argv if not x.startswith("--only=")]
    if not a or any(v not in VAR for v in a[1:]): print(__doc__); return 1
    print("段        書いた数  走った数  答え")
    for v in a[1:] or ["base", "noopt"]:
        t = asm(a[0], v); d, ans = dynamic(t); print("%-9s %8d %9d  %s" % (v, static(t, only), d, ans))
    return 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
