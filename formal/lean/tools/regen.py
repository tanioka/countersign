import re, subprocess, sys, os
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def run(fn, evals):
    src = open(os.path.join(here, fn)).read()
    lines = src.split("\n")
    last_imp = max(i for i, l in enumerate(lines) if l.startswith("import "))
    lines.insert(last_imp + 1, "import ItemsGen")
    body = "\n".join(lines)
    tail = "\n".join("open SirZT SirZF SirZStkArg SirZBody in\n#eval (\"@@%d@@\", %s)" % (i, e) for i, e in enumerate(evals))
    tmp = os.path.join(here, "_regen_tmp.lean")
    open(tmp, "w").write(body + "\n" + tail + "\n")
    env = dict(os.environ, LEAN_PATH=os.path.join(here, "ol") + os.pathsep + os.path.join(here, "ol_tools"))
    r = subprocess.run([os.path.expanduser("~/lean/bin/lean"), tmp], capture_output=True, text=True, env=env, cwd=here)
    os.remove(tmp)
    out = {}
    for m in re.finditer(r'\("@@(\d+)@@",\s*("(?:[^"\\]|\\.)*"|\d+)\)', r.stdout):
        v = m.group(2)
        if v.startswith('"'): v = v[1:-1]
        out[int(m.group(1))] = v
    return out, r.stdout
def main(fn):
    src = open(os.path.join(here, fn)).read()
    sizes = re.findall(r"theorem (\w+) : (\w+)\.size = (\d+) := by decide \+kernel", src)
    maps = sorted(set(re.findall(r"\(match (.+?) with \| some q => labOKbL (\w+) q \| none => false\)", src)))
    evals = ["%s.size" % s[1] for s in sizes] + ["(match %s with | some q => ItemsGen.items q true | none => \"none\")" % m[0] for m in maps]
    out, raw = run(fn, evals)
    for i, s in enumerate(sizes):
        if i in out and out[i] != s[2]:
            print("size", s[1], s[2], "->", out[i])
            src = src.replace("theorem %s : %s.size = %s := by" % s, "theorem %s : %s.size = %s := by" % (s[0], s[1], out[i]))
    for j, m in enumerate(maps):
        k = len(sizes) + j
        if k not in out or out[k] == "none": print("no items for", m); continue
        new = out[k].replace('\\"', '"')
        src2 = re.sub(r"def %s : List SirZF.Item := \[.*\]\n" % m[1], lambda _: "def %s : List SirZF.Item := %s\n" % (m[1], new), src)
        if src2 != src: print("items", m[1])
        src = src2
    open(os.path.join(here, fn), "w").write(src)
    if not out: print(raw[-3000:])
if __name__ == "__main__":
    for f in sys.argv[1:]: main(f)
