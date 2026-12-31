"""設計者の Lean(johnny-shaman/Sign)と、こちらの Lean(formal/lean)をつなぐ橋を組み立てる。エラー・sorry・余分な公理があれば失敗。

使い方: python3 formal/link/build_link.py [--olean /tmp/olean] [--out /tmp/olean-link] [--sign Sign の写し]
        python3 formal/link/build_link.py --latest      # 設計者の main で 2 ファイルが変わったかだけを見る(組み立てない)
- --olean: formal/lean を組み立てた所(build_tree.py の出力先)。橋が使う物が無ければ、ここで組み立てる
- --sign: 手元の写しから、決めた版のファイルを取る(git show)。無ければ GitHub から取る
設計者のファイルはこのリポジトリに写さない。版と SHA-256 は sign_version.json にあり、取ってきた中身が違えば止まる。
"""
import argparse, hashlib, json, os, re, subprocess, sys, time, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
OURS = os.path.join(os.path.dirname(HERE), "lean")
LINKS = ["SignLink", "SignLinkCall", "SignLinkRows", "SignLinkTail"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# 橋の定理と実例: 公理を必ず調べる物(ファイルの中の #print axioms から消えたら失敗)
MUST = ["compileR_designer", "compileS2_designer", "fnR_eval", "compileR2G_designer", "compileT_designer", "fact5", "g2", "sum5", "even4", "u1"]
LEAN = os.environ.get("LEAN", "lean")


def fetch(v, commit, path, sign):
    if sign:
        return subprocess.run(["git", "-C", sign, "show", "%s:%s" % (commit, path)], check=True, capture_output=True).stdout
    url = "https://raw.githubusercontent.com/%s/%s/%s" % (v["repo"], commit, path)
    for i in range(4):
        try:
            with urllib.request.urlopen(url, timeout=30) as r: return r.read()
        except OSError as e:
            if i == 3: sys.exit("取れない: %s(%s)" % (url, e))
            time.sleep(3 * (i + 1))


def imports(src):
    return re.findall(r"^import (\S+)", src, re.M)


def lean(root, src, out, name, path):
    """root/src を組み立てて out/name.olean に置き、出力を返す。エラーか sorry があれば止まる"""
    o = os.path.join(out, *name.split(".")) + ".olean"
    os.makedirs(os.path.dirname(o), exist_ok=True)
    r = subprocess.run([LEAN, "-R", root, "-o", o, os.path.join(root, src)], cwd=root, capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=path))
    log = r.stdout + r.stderr
    if r.returncode or re.search(r"(^|\s)error[:(]|declaration uses .sorry.|sorryAx", log): sys.exit("%s が通らない\n%s" % (name, log[-4000:]))
    print("ok  " + name, flush=True)
    return log


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--olean", default="/tmp/olean"); ap.add_argument("--out", default="/tmp/olean-link")
    ap.add_argument("--sign"); ap.add_argument("--latest", action="store_true")
    a = ap.parse_args()
    v = json.load(open(os.path.join(HERE, "sign_version.json")))
    if a.latest:
        new = [p for p, h in v["files"].items() if hashlib.sha256(fetch(v, "main" if not a.sign else "origin/main", p, a.sign)).hexdigest() != h]
        print("設計者の main で変わったファイル: " + (", ".join(new) if new else "無し(決めた版と同じ)")); return 1 if new else 0
    out = os.path.abspath(a.out); sdir = os.path.join(out, "src"); path = out + os.pathsep + os.path.abspath(a.olean)
    for p, h in v["files"].items():
        b = fetch(v, v["commit"], p, a.sign)
        if hashlib.sha256(b).hexdigest() != h: sys.exit("中身が決めた版と違う: " + p)
        f = os.path.join(sdir, os.path.relpath(p, "formal/lean")); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, "wb").write(b)
    if fetch(v, v["commit"], "formal/lean/lean-toolchain", a.sign).split() != open(os.path.join(OURS, "lean-toolchain"), "rb").read().split():
        print("注意: 設計者の lean-toolchain と版が違う(こちらの版で組み立てる)")
    print("設計者の版: %s %s" % (v["repo"], v["commit"][:8]))
    lean(sdir, "SignMath/Row.lean", out, "SignMath.Row", path); lean(sdir, "SignMath/Scope/Core.lean", out, "SignMath.Scope.Core", path)

    built = set()

    def ours(n):                                    # 橋が使う formal/lean の物。無ければ依存の順に組み立てる
        if n in built or os.path.exists(os.path.join(a.olean, n + ".olean")): return
        built.add(n)                                # --out に残っている前の物は使わない(中身が古いかもしれない)
        for m in imports(open(os.path.join(OURS, n + ".lean")).read()):
            if os.path.exists(os.path.join(OURS, m + ".lean")): ours(m)
        lean(OURS, n + ".lean", out, n, path)
    log = ""
    for n in LINKS:
        for m in imports(open(os.path.join(HERE, n + ".lean")).read()):
            if os.path.exists(os.path.join(OURS, m + ".lean")): ours(m)
        log += lean(HERE, n + ".lean", out, n, path)
    seen = {}
    for t, x in re.findall(r"'SignLink\.(\S+)' depends on axioms: \[([^\]]*)\]", log): seen[t] = set(re.split(r",\s*", x.strip()))
    for t in re.findall(r"'SignLink\.(\S+)' does not depend on any axioms", log): seen[t] = set()
    bad = ["%s: %s" % (t, sorted(x - AXIOMS)) for t, x in seen.items() if x - AXIOMS] + ["%s: 公理を調べた印が無い" % t for t in MUST if t not in seen]
    if bad: sys.exit("公理の確かめで失敗\n" + "\n".join(bad))
    print("橋 %d ファイル、公理を調べた定理 %d 個(どれも propext・Classical.choice・Quot.sound だけ)" % (len(LINKS), len(seen))); return 0


if __name__ == "__main__":
    sys.exit(main())
