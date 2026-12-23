#!/usr/bin/env python3
"""Sign Sentinel(sentinel/)の試験。判定 judge.sn を、手計算の基準・インタープリタ(既定・--strict)・AArch64(qemu があれば)で全数照合し、レポートが書けることを見る。python test_sentinel.py"""
import sample_path          # 試験の置き場と、最後の値の印字を用意する(最初に取り込む)
import os, sys, re, tempfile, shutil
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "sentinel"))
import make_report as M
bad = 0
def check(name, got, want):
    global bad
    ok = got == want; bad += not ok
    print(("ok  " if ok else "NG  ") + name)
    if not ok: print("    得た:", got); print("    期待:", want)

src = open(os.path.join(HERE, "sentinel", "judge.sn"), encoding="utf-8").read()
check("judge.sn は ASCII だけ(既定の文字集合でコンパイルできる)", all(ord(c) < 128 for c in src), True)
check("手計算の基準: 境目", [M.oracle(t, 3000) for t in (-4001, -4000, 3000, 3001, 8500, 8501)], [2, 0, 0, 1, 0 + 1, 2])
out = os.path.join(tempfile.mkdtemp(), "report.html")
ok = M.build(out)
html = open(out, encoding="utf-8").read()
check("レポート: 全数・境目・インタープリタ 2 つ(・qemu があれば AArch64)が基準と一致し、壊した判定も検出できた", ok, True)
# CI(SIGN_REQUIRE_QEMU=1)では qemu-aarch64 を必須にする。無いまま「未実施」で緑になると、機械語の全数の実行を確かめていないのに通ってしまう。
if os.environ.get("SIGN_REQUIRE_QEMU"):
    check("CI: qemu-aarch64 がある", shutil.which("qemu-aarch64") is not None, True)
    check("CI: 本体のレポートの表に、機械語の「未実施」の印が 1 つも無い(= AArch64 を全数で実行した)", '<span class="none">未実施' in html, False)
# 全しきい値の境目の 1 点ずつ(インタープリタ側)の、判定のしくみ: インタープリタ(strict)の出力が 112,007 点すべて基準と合い、1 点でも壊れれば見つかる
import subprocess
_t = tempfile.mkdtemp(); shutil.copy(os.path.join(M.ROOT, "std.sn"), _t); _p = os.path.join(_t, "b.sn")
open(_p, "w", encoding="utf-8").write("`std.sn`@~\n" + M.boundary_program(os.path.join(M.HERE, "judge.sn")))
_out = subprocess.run([sys.executable, M.SIGN, "--strict", _p], capture_output=True, text=True, timeout=900).stdout.split()
check("境目 7 点 × 16001 本(112,007 点)を、インタープリタ(strict)の出力が 1 点ずつ基準と照合して全部一致", M.boundary_check(_out), (112007, []))
_bad = list(_out); _bad[1234] = str(int(_bad[1234]) + 1)
check("境目の照合: 出力を 1 点壊すと見つかる", M.boundary_check(_bad)[1] != [], True)
shutil.rmtree(_t, ignore_errors=True)
check("レポート: 段ごとの報告(読む・SIR・機械語・最適化・観測の 5 段)がある", all(k in html for k in ("段ごとの報告", "1. 読む", "2. SIR へ下げる", "3. SIR 経由の機械語", "4. 最適化", "5. 観測")), True)
if os.environ.get("SIGN_REQUIRE_QEMU"):                      # CI の記録に、段ごとの結果をそのまま残す(落ちたとき、どの段か見えるように)
    for _m in re.finditer(r'<tr><td>([^<]*)</td><td><span class="[a-z]+">([^<]*)</span></td><td>([^<]*)</td></tr>', html): print("  段:", _m.group(1), "→", _m.group(2), "|", _m.group(3)[:300])
if os.environ.get("SIGN_REQUIRE_QEMU"): check("CI: 段ごとの報告の 5 段と全数の 4b・4c・境目の 4d がすべて ok(断り・未実施が無い)", "4b. 最適化(あり = なし)の全数" in html and "4c. 2 つ目の畳み方" in html and "4d. 全しきい値の境目" in html and html.count('<span class="ok">ok</span>') >= 8 and '<span class="none">断り</span>' not in html, True)
check("レポート: 生成の道は SIR 経由", ("SIR 経由" in html, "旧経路" in html), (True, False))
check("レポート: 保証の範囲の 3 つの枠(証明・試験・範囲外)が入っている", all(c in html for c in ("box proved", "box tested", "box none")), True)
check("レポート: しきい値のすべて × 温度のすべて(2 億 5603 万通り)の節がある", ("しきい値のすべて × 温度のすべて" in html, "256,032,001" in html or "256,032,001" in html.replace("，", ",")), (True, True))
check("レポート: 壊した判定の検出", "検出できました" in html, True)
check("レポート: 不一致は 0 件", html.count("不一致") == 0 or "総合: <b>すべて一致" in html and html.count('class="ng"') == 0, True)
# qemu-aarch64 が無い環境(CI の runner)の代役: 機械語は「未実施」と書き、「旧経路」とは書かない
_orig = shutil.which
shutil.which = lambda n, *a, **k: None if n == "qemu-aarch64" else _orig(n, *a, **k)
out2 = os.path.join(tempfile.mkdtemp(), "noq.html"); ok2 = M.build(out2); h2 = open(out2, encoding="utf-8").read()
shutil.which = _orig
check("qemu が無い環境: 照合は通り、機械語は「未実施」と書き、生成の道を「旧経路」と誤って書かない", (ok2, "未実施" in h2, "旧経路" in h2), (True, True, False))
# 左に深い `+` の鎖のコンパイルが指数時間に戻らない(61 項で数秒以内。戻ると 30 項で 5 分を超える)
import subprocess, time
_d = tempfile.mkdtemp(); _f = os.path.join(_d, "chain.sn")
open(_f, "w").write("f : x ?\n\tx + 1\n\n" + " + ".join("(f %d)" % i for i in range(1, 62)) + "\n")
_t = time.time()
_r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--asm", "--strict", "--target=linux", _f, "-o", os.path.join(_d, "c.s")], capture_output=True, timeout=120)
check("長い + の鎖(61 項)が出せて、20 秒以内", (_r.returncode == 0, time.time() - _t < 20), (True, True))
print("\n" + ("全部通った" if not bad else "%d 件 食い違い" % bad)); sys.exit(1 if bad else 0)
