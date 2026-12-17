import subprocess, json, sys, os
sys.path.insert(0, ".")
from cases import CASES
interp = sys.argv[1]
out = []
for i, (src, title, code, exp, note) in enumerate(CASES, 1):
    fn = f"c{i:03d}.sn"
    open(fn, "w", encoding="utf-8").write(code + "\n")
    p = subprocess.run([sys.executable, interp, fn], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    got = (p.stdout + p.stderr).strip()
    err = got.startswith("エラー") or "Traceback" in got or p.returncode != 0
    first = got.splitlines()[0] if got else ""
    if exp == "ERR": ok = err
    elif exp == "TRUTHY": ok = (not err) and got not in ("__", "!_", "")
    elif exp.startswith("MANUAL:"): ok = None
    else: ok = (not err) and (got == exp or (exp == "__" and got == "!_"))      # void の綴りは `!_` に変わった(R138)
    out.append(dict(no=i, src=src, title=title, code=code, exp=exp, note=note, got=got, first=first, err=err, ok=ok))
json.dump(out, open(sys.argv[2], "w", encoding="utf-8"), ensure_ascii=False, indent=1)
for r in out:
    mark = {True: "OK ", False: "NG ", None: "?? "}[r["ok"]]
    print(f'{mark}{r["no"]:3d} {r["src"]:<10} {r["title"]:<24} exp={r["exp"][:40]!s:<42} got={r["first"][:110]}')
