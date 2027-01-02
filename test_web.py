"""test_web.py — ブラウザだけで動く版(web/)の試験。web/build.py で作ったサイトを Chromium で開く。
  1. 見本 10 個を、ブラウザの中(Pyodide)と手元の Python で 70 こまずつ動かし、毎こまの画面を比べる
  2. 画面の操作: 動かす・キー・画面のキー・動かしたまま直す・止める・見本の切り替え
  3. 落ちない: 終わらないくりかえし・深すぎる再帰・スタックを使い切る式の後も、作品が残り、もう一度動かせる
Playwright か Pyodide の用意が無ければ飛ばす(環境変数 SIGN_WEB_TEST=1 なら、飛ばさずに落ちる。CI の web.yml が使う)。"""
import sample_path          # 試験の置き場を用意する(最初に取り込む)
import json, os, re, subprocess, sys, tempfile, threading
from array import array
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, "web")]
MUST = os.environ.get("SIGN_WEB_TEST") == "1"
import build as web_build, sign_audio, sign_interp as si, webrun
import test_blocks_native as tb

bad = 0
def check(name, got, want):
    global bad
    ok = got == want
    if not ok: bad += 1
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"\n    得た: {str(got)[:400]}\n    期待: {str(want)[:400]}"), flush=True)

FRAMES = 70
SCRIPT = ",".join(f"{100 * i}:mm:{10 * i}:{90 - 9 * i}" for i in range(1, 9)) + ",200:kd:29,300:ku:29,310:kd:28,500:ku:28,520:kd:32,560:ku:32,700:md:1:48:48,760:mu:1:48:48"
FLAGS = {"net": ["--net"], "sense": ["--gpio", "--i2c"], "draw": ["--sound"]}

def native(src, flags):
    """手元の Python で同じ台本を動かし、毎こまの画素(0xRRGGBB)を返す。"""
    R = webrun.RUN; R.start(src, flags, True, SCRIPT); out = []; log = ""; snd = []
    for _ in range(FRAMES):
        r = json.loads(R.frame()); log += r["log"]; snd += r["sound"]; out.append(list(R.pixels())); R.timer.write(4, 16)
        if not r["go"]: break
    R.stop(); return out, log, snd

BENCH = """([src, flags, frames, script]) => new Promise(done => {
  const w = window.benchWorker ||= new Worker("./worker.mjs", {type: "module"});
  w.onmessage = ({data: m}) => { if (m.t === "fatal") done({fatal: m.message});
    if (m.t === "bench") done({log: m.log, sound: m.sound, pix: m.pix.map(b => { const a = new Uint32Array(b); return Array.from(a, c => (c & 255) << 16 | c & 0xff00 | c >>> 16 & 255); })}); };
  w.postMessage({t: "bench", src, flags, frames, script}); })"""

N = lambda v: {"t": "n", "v": str(v)}
V = lambda v: {"t": "v", "v": v}
def proj(init=(), tick=(), vars_=("x",), **k):
    return {"vars": list(vars_), "scripts": [{"id": 1, "x": 20, "y": 20, "hat": "init", "body": list(init)}, {"id": 2, "x": 20, "y": 200, "hat": "tick", "body": list(tick)}], **k}

def main():
    from playwright.sync_api import sync_playwright
    webrun.DIR = tempfile.mkdtemp(); webrun.PATH = os.path.join(webrun.DIR, "blocks_game.sn")
    out = web_build.build(os.path.join(tempfile.mkdtemp(), "site"))
    srv = web_build.server(os.path.dirname(out), 0);      # 公開の時(…github.io/countersign/)と同じく、下のフォルダで配る
    srv_ok = [True]; real = srv.verify_request; srv.verify_request = lambda *a: srv_ok[0] and real(*a); threading.Thread(target=srv.serve_forever, daemon=True).start(); url = f"http://127.0.0.1:{srv.server_address[1]}/site/"
    with sync_playwright() as p:
        b = p.chromium.launch(); pg = b.new_page(viewport={"width": 1366, "height": 768}); errs = []
        pg.on("pageerror", lambda e: errs.append(str(e))); pg.on("response", lambda r: r.status >= 400 and errs.append(f"{r.status} {r.url}")); pg.on("request", lambda r: r.url.startswith(("http", "ws")) and not r.url.startswith(url) and errs.append("外への通信: " + r.url))
        st, can = (lambda: pg.inner_text("#status")), "!document.getElementById('webGo').disabled"
        wait = lambda js, t=60: pg.wait_for_function(js, timeout=t * 1000)
        shot = lambda: pg.evaluate("Array.from(new Uint32Array(document.getElementById('webcv').getContext('2d').getImageData(0, 0, 96, 96).data.buffer), c => (c & 255) << 16 | c & 0xff00 | c >>> 16 & 255)")
        pg.add_init_script("window.rang = 0; const s0 = AudioBufferSourceNode.prototype.start; AudioBufferSourceNode.prototype.start = function (...a) { if (this.buffer && this.context.state === 'running') window.rang++; return s0.apply(this, a); };")
        pg.goto(url); wait(can)
        check("開く: 準備ができると「動かす」が押せる。サーバー用の物(自動の反映・プレビュー・命令の行)は出ない",
              ("動かす" in st(), [pg.is_visible(x) for x in ("#autolbl", "#btnPrev", "#cmdline")]), (True, [False] * 3))
        check("開く: run.js の文字がページに見えない", "use strict" in pg.inner_text("body"), False)

        ab = b.new_page(); ab.on("response", lambda r: r.status >= 400 and errs.append(f"{r.status} {r.url}")); ab.goto(pg.evaluate("[...document.querySelectorAll('#side a')].find(a => a.href.endsWith('about.html')).href")); text = ab.inner_text("body")
        check("このサイトについて: 作品の扱いと、使っている物の出典が読める", [w in text for w in ("外へは送りません", "『CEFR-J Wordlist Version 1.6』 東京外国語大学投野由紀夫研究室", "Sign Language License", "johnny-shaman/Sign", web_build.PYODIDE)], [True] * 5)
        for a in ("./index.html", "./license/sign-language-license.ja-jp.md"): check(f"このサイトについて: {a} がある", ab.evaluate("a => fetch(a).then(r => r.status)", a), 200)
        ab.close()

        # --- 1. 見本 ---
        for k, name, src in tb.examples(open(os.path.join(HERE, "sign_scratch.html"), encoding="utf-8").read()):
            fl = FLAGS.get(k, []); want, wlog, snd = native(src, fl); got = pg.evaluate(BENCH, [src, fl, FRAMES, SCRIPT])
            diff = [i for i, (x, y) in enumerate(zip(got.get("pix", []), want)) if x != y]
            check(f"見本 {name}: {len(want)} こまの画面が手元の Python と同じ・知らせと鳴らす音({len(snd)} 個)も同じ", (got.get("fatal"), len(got.get("pix", [])), diff[:5], got.get("log"), got.get("sound")), (None, FRAMES, [], wlog, snd))
            check(f"見本 {name}:   {'画面が途中で変わる(比べる意味がある)' if k != 'sense' else '練習用のセンサーはいつも同じ温度なので、画面も同じ'}", len({tuple(x) for x in want}) > 1, k != "sense")
        pg.evaluate("window.benchWorker.terminate()")

        # --- 2. 操作 ---
        def load(P):
            pg.set_input_files("#file", files=[{"name": "p.json", "mimeType": "application/json", "buffer": json.dumps(P).encode()}]); pg.wait_for_timeout(500)
        mark = lambda x, c="#ffff00": {"t": "rect", "x": x, "y": N(40), "w": N(4), "h": N(4), "c": {"t": "c", "v": c}}
        clear = {"t": "clear", "c": {"t": "c", "v": "#000000"}}
        IF = lambda c, *body: {"t": "if", "c": c, "then": list(body), "else": []}
        game = proj([{"t": "set", "v": "x", "e": N(10)}], [clear, IF({"t": "key", "k": "right"}, {"t": "set", "v": "x", "e": N(60)}), IF({"t": "key", "k": "a"}, {"t": "set", "v": "x", "e": N(30)}), mark(V("x"))])
        at = lambda x, c=0xFFFF00: f"(() => {{ const d = document.getElementById('webcv').getContext('2d').getImageData({x}, 40, 1, 1).data; return (d[0] << 16 | d[1] << 8 | d[2]) === {c}; }})()"
        load(game); check("画面のキー: その作品が使うキーだけ出る", pg.locator("#webkeys button").all_inner_texts(), ["→", "A"])
        pg.click("#webGo"); wait(at(10)); check("動かす: 画面が出る", "動いています" in st(), True)
        pg.keyboard.down("ArrowRight"); wait(at(60)); pg.keyboard.up("ArrowRight"); check("キー: → で動く", True, True)
        pg.locator("#webkeys button").nth(1).click(delay=200); wait(at(30)); check("画面のキー: A で動く", True, True)
        wait("/こま/.test(document.getElementById('webfps').textContent)"); check("こまの数が出る", True, True)
        box = pg.locator("#wsin .blk.cmd", has_text="四角").last.locator("input[type=number], input.num, input").nth(0); box.fill("41"); box.press("Enter"); pg.wait_for_timeout(600)      # y 40 → 41
        wait(f"!({at(30)})"); p2 = shot(); check("動かしたまま直す: 四角が 1 画素下がり、x は前のまま(初めからにならない)", (p2[44 * 96 + 30], p2[44 * 96 + 10]), (0xFFFF00, 0))
        pg.click("#webStop"); pg.wait_for_timeout(200); f1 = shot(); pg.keyboard.press("ArrowRight"); pg.wait_for_timeout(300)
        check("止める: 画面が止まり、もう一度動かせる", (shot() == f1, st(), pg.is_enabled("#webGo"), pg.is_enabled("#webStop")), (True, "止めました", True, False))
        pg.click("#webGo"); wait("document.getElementById('webfps').textContent"); pg.select_option("#exSel", "shoot"); pg.wait_for_timeout(1500)
        check("見本の切り替え: 動かしたまま選ぶと、その見本が初めから動く", ("動いています" in st(), 0x3FB950 in shot() or len(set(shot())) > 2), (True, True))
        load(proj([], [clear, {"t": "stop"}])); pg.wait_for_timeout(300); check("おわる: ゲームが終わると知らせる", (st(), pg.is_enabled("#webGo")), ("ゲームが終わりました", True))

        # --- 音・練習用の装置 ---
        T = json.loads(webrun.timbres()); tones = [(440, 200, 100, t) for t in range(8)] + [(20, 30, 100, 0), (20000, 30, 50, 2), (1234, 1, 7, 3), (40, 50, 0, 1), (41, 1500, 33, 4)]
        for t in tones:
            js = pg.evaluate("([T, t]) => Array.from(SignWeb.tone(T, ...t))", [T, list(t)]); py = sign_audio.tone_samples(*t)
            check(f"音: {t[0]} Hz・{t[1]} ミリ秒・音量 {t[2]}・{sign_audio.TIMBRES[t[3]][0]} の標本 {len(py)} 個が sign_audio.py と同じ", next((i for i, (x, y) in enumerate(zip(js, py)) if x != y), len(js)), len(py))
        pg.select_option("#exSel", "draw"); pg.wait_for_timeout(400); pg.click("#webGo"); wait("document.getElementById('webfps').textContent")
        pg.mouse.move(*(lambda q: (q["x"] + q["width"] / 2, q["y"] + q["height"] / 2))(pg.locator("#webcv").bounding_box())); pg.mouse.down(); wait("window.rang > 0"); pg.mouse.up()
        check("音: 音の見本の画面を押すと、ブラウザの音の仕組みで鳴る(エラーの知らせも無い)", pg.is_visible("#weblog"), False)
        pg.select_option("#exSel", "sense"); pg.wait_for_timeout(400); pg.click("#webGo"); wait("document.querySelector('#webdev [data-pin=\"27\"]')")
        led = lambda s: f"document.getElementById('webdev').textContent.includes('LED(ピン 17) {s}')"
        slide = lambda v: pg.evaluate("v => { const i = document.getElementById('web_t'); i.value = v; i.dispatchEvent(new Event('input')); }", v)
        wait(led("OFF")); slide(35); wait(led("ON")); slide(20); wait(led("OFF")); check("練習用の装置: 温度のつまみを 28 ℃ より上げると LED が点き、下げると消える", True, True)
        bar = lambda on: f"(() => {{ const d = document.getElementById('webcv').getContext('2d').getImageData(50, 90, 1, 1).data; return (d[0] > 200) === {str(on).lower()}; }})()"
        btn = pg.locator('#webdev [data-pin="27"]'); bx = btn.bounding_box(); wait(bar(False))
        pg.mouse.move(bx["x"] + 10, bx["y"] + 10); pg.mouse.down(); wait(bar(True)); pg.mouse.up(); wait(bar(False)); btn.focus(); pg.keyboard.down(" "); wait(bar(True)); pg.keyboard.up(" "); wait(bar(False))
        check("練習用の装置: ボタン(マウスでもキーでも)を押している間だけ、帯が出る", True, True)
        pg.click("#webStop")

        # --- フロー型・オフライン・新しい版 ---
        fl = b.new_context(); pf = fl.new_page(); pf.on("pageerror", lambda e: errs.append(str(e))); wf = lambda js, t=60: pf.wait_for_function(js, timeout=t * 1000)
        pf.goto(url); wf("navigator.serviceWorker.controller"); check("アプリ: 入れられる条件のエラーが無い", fl.new_cdp_session(pf).send("Page.getInstallabilityErrors")["installabilityErrors"], [])
        fl.set_offline(True); srv_ok[0] = False
        pf.goto(url); wf(can); pf.click("#webGo"); wf("document.getElementById('webfps').textContent"); check("オフライン: サーバーが止まっていても、開いて動く", True, True)
        pf.click("#toFlow"); wf("document.title.includes('フロー')"); wf(can); pf.click("#webGo"); wf(led("OFF")); pf.evaluate("(() => { const i = document.getElementById('web_t'); i.value = 45; i.dispatchEvent(new Event('input')); })()"); wf(led("ON"))
        check("フロー型: ブロック型から移れて、オフラインでも動き、温度を上げると LED が点く", "動いています" in pf.inner_text("#status"), True)
        fl.set_offline(False); srv_ok[0] = True
        with open(os.path.join(out, "index.html"), "a", encoding="utf-8") as f: f.write("<!-- new -->")
        os.remove(os.path.join(out, "sw.js"))                          # 版の計算に入れないように、消してから作る
        with open(os.path.join(out, "sw.js"), "w", encoding="utf-8", newline="\n") as f: f.write(web_build.worker_js(out))
        reqs = []; fl.on("request", lambda r: reqs.append(r.url)); pf.goto(url); wf("/新しい版/.test(document.getElementById('status').textContent)")
        names = pf.evaluate("caches.keys()"); old = "<!-- new -->" not in pf.evaluate("fetch('./index.html').then(r => r.text())")
        check("新しい版: 知らせが出て、開いている間は前の版のまま。Pyodide は取り直さない", (old, len([n for n in names if "site" in n]), len([n for n in names if "pyodide" in n])), (True, 2, 1))
        pf.close(); pf = fl.new_page(); pf.wait_for_timeout(500); pf.goto(url); pf.wait_for_timeout(1500)
        check("新しい版: 全部閉じて開き直すと、新しくなる", ("<!-- new -->" in pf.evaluate("fetch('./index.html').then(r => r.text())"), len([n for n in pf.evaluate("caches.keys()") if "site" in n])), (True, 1)); fl.close()

        # --- 本の作品 ---
        for path, flow in (("", False), ("flow.html", True)):
            pb = b.new_page(); pb.on("pageerror", lambda e: errs.append(str(e))); pb.goto(url + path); pb.wait_for_function(can, timeout=60000)
            for k, name, _ in web_build.book(flow):
                pb.select_option("#exSel", k); pb.wait_for_timeout(300)
                pb.click("#webGo"); pb.wait_for_function("document.getElementById('webfps').textContent", timeout=30000)
                check(f"本の作品 {name}: 選んで動かせる(エラーの知らせが無い)", ("動いています" in pb.inner_text("#status"), pb.is_visible("#weblog")), (True, False)); pb.click("#webStop"); pb.wait_for_timeout(100)
            pb.close()

        # --- 文字で書く頁: 端末の sign.py と同じ出力か ---
        pt = b.new_page(); pt.on("pageerror", lambda e: errs.append(str(e))); idle = "!document.getElementById('run').disabled"
        pt.goto(url); pt.wait_for_function(can, timeout=60000); pt.click("#toText"); pt.wait_for_function(idle, timeout=60000)
        plain = {k: v for k, v in os.environ.items() if k != "SIGN_SHOW_LAST"}      # 試験用の「最後の行の値も出す」は外す(利用者が端末で打つ時と同じに)
        def typed(lines, *flags):
            """(ブラウザの答え, 端末の答え)。知らせは別の口に出るので、行を並べかえて比べる"""
            pt.click("#reset"); pt.wait_for_function(idle)
            for l in lines: pt.fill("#in", l); pt.press("#in", "Enter"); pt.wait_for_function(idle, timeout=60000)
            web = [l for l in pt.evaluate("[...document.getElementById('log').children].filter(x => x.className !== 'you').map(x => x.textContent).join('')").split("\n") if l]
            r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *flags], input="\n".join(lines) + "\n", capture_output=True, text=True, encoding="utf-8", cwd=tempfile.mkdtemp(), env={**plain, "HOME": tempfile.mkdtemp(), "PYTHONIOENCODING": "utf-8"})
            return sorted(web), sorted(l for l in (r.stdout.replace("sign> ", "").replace("  ... ", "") + r.stderr).split("\n") if l)
        L = ["2 + 3", "7 / 2", "2 ^ 70", "v : 0x200000", "v # 7", "@v", "fact : n ?", "\tn < 2 : 1", "\tn * (fact (n - 1))", "", "fact 5", "fact 21", "g : x ?", "\tx + 1", "g 4", "sqare 3", "1 +", "[1 2 3]", "[* 2,] [1 2 3]~", "1 / 0", "`abc`"]
        got, want = typed(L); check(f"文字で書く: REPL に {len(L)} 行打った答えと知らせが、端末と同じ", got, want); check("文字で書く:   比べる答えがある(120・51090942171709440000)", ("120" in want, "51090942171709440000" in want), (True, True))
        pt.check("#strict"); pt.wait_for_function(idle); got, want = typed(L, "--strict"); check("文字で書く: 「仕様どおり」は --strict と同じ", got, want); check("文字で書く:   仕様どおりの fact 21 は !_", "51090942171709440000" in got, False); pt.uncheck("#strict"); pt.wait_for_function(idle)
        pt.click("#reset"); pt.wait_for_function(idle); pt.fill("#in", "a : n ? 1 + (a (n + 1))"); pt.press("#in", "Enter"); pt.wait_for_function(idle); pt.fill("#in", "a 1"); pt.press("#in", "Enter"); pt.wait_for_function(idle); pt.fill("#in", "40 + 2"); pt.press("#in", "Enter"); pt.wait_for_function(idle)
        check("文字で書く: 終わらない再帰の後も、続けて打てる", ("resource-depth" in pt.inner_text("#log"), pt.inner_text("#log").rstrip().endswith("42")), (True, True))
        def filed(src, *flags):
            pt.fill("#src", src); pt.click("#run"); pt.wait_for_function("document.getElementById('status').textContent.includes('終わりました')", timeout=60000)
            d = tempfile.mkdtemp(); open(os.path.join(d, "program.sn"), "w", encoding="utf-8").write(src)
            r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), *flags, "program.sn"], capture_output=True, text=True, encoding="utf-8", cwd=d, env={**plain, "PYTHONIOENCODING": "utf-8"})
            return pt.evaluate("document.getElementById('fileOut').textContent"), r.stdout + r.stderr
        progs = re.findall(r"<!-- 例[^\n]*-->\n```\n(`std\.sn`@~\n.*?)```", open(os.path.join(HERE, "books", "junior", "10_write-sign.md"), encoding="utf-8").read(), re.S)
        check("文字で書く: 第 10 章のプログラムを取り出せた", len(progs) >= 4, True)
        for i, src in enumerate(progs + ["println 5\n", "1 +\n"]): got, want = filed(src); check(f"文字で書く: ファイル {i + 1} の出力と知らせが、端末と同じ({want.strip()[:20]!r})", got, want)
        pt.check("#utf"); pt.wait_for_function(idle); got, want = filed("`std.sn`@~\nprintln `こんにちは`\n", "--charset=utf32"); check("文字で書く: 「日本語の文字を使う」は --charset=utf32 と同じ", (got, "こんにちは" in got), (want, True)); pt.uncheck("#utf"); pt.wait_for_function(idle)
        pt.fill("#src", "f : n ? f (n + 1)\n\nf 1\n"); pt.click("#run"); pt.wait_for_timeout(1000); pt.click("#stop"); pt.wait_for_function(idle, timeout=60000); pt.fill("#in", "6 * 7"); pt.press("#in", "Enter"); pt.wait_for_function(idle)
        check("文字で書く: 終わらないプログラムを止めて、また使える。書いた物は残る", (pt.inner_text("#log").rstrip().endswith("42"), pt.input_value("#src")[:5]), (True, "f : n")); pt.close()

        # --- 3. 落ちない ---
        keep = lambda: pg.locator("#wsin .script").count()
        def again(name, P):
            n = keep(); wait(can); load(game); pg.click("#webGo"); wait(at(10)); check(f"{name}: 作品が残り({n} つ)、処理系を読み直した後も動く", n > 0, True); pg.click("#webStop"); pg.wait_for_timeout(100)
        OP = lambda o, a, b: {"t": "op", "o": o, "a": a, "b": b}
        P = proj([{"t": "set", "v": "x", "e": {"t": "fcall", "f": "f", "a0": N(1)}}], [clear, mark(N(10))], funcs=[{"name": "f", "params": ["n"], "val": True}])      # f n = 1 + f (n + 1)。終わらない
        P["scripts"].append({"id": 3, "x": 300, "y": 20, "hat": "def", "f": "f", "body": [], "e": OP("+", N(1), {"t": "fcall", "f": "f", "a0": OP("+", {"t": "arg", "f": "f", "a": "n"}, N(1))})})
        load(P); pg.click("#webGo"); wait("/止まっています/.test(document.getElementById('status').textContent)")
        check("終わらない再帰: 理由を知らせて止まる(処理系は落ちない)", ("深くなりすぎた" in pg.inner_text("#weblog"), pg.is_enabled("#webGo")), (True, True))
        P["scripts"][0]["body"] = []; P["scripts"] = P["scripts"][:2]; P["funcs"] = []
        again("終わらない再帰", P)
        load(proj([], [{"t": "for", "v": "x", "n": N(1000000000), "body": []}, clear])); pg.click("#webGo"); wait("/終わらない/.test(document.getElementById('status').textContent)", 40)
        check("終わらないくりかえし: 8 秒で止めて知らせる", "終わらないくりかえし" in st(), True); again("終わらないくりかえし", None)
        src = "x : " + "1 + " * 6000 + "1\n\ntick : z ? 0\n"
        r = pg.evaluate("""src => new Promise(done => { const w = new Worker("./worker.mjs", {type: "module"}); w.onmessage = ({data: m}) => { if (m.t !== "ready") { w.terminate(); done([m.t, m.why || ""]); } }; w.postMessage({t: "start", src, flags: []}); })""", src)
        check("スタックを使い切る長い式: 黙って止まらず、落ちたこと(と理由)か、エラーの知らせが届く", r, ["fatal", "stack"])
        check("ページのエラー・読めないファイル・外への通信が無い", errs, [])
        # --- HTML 1 個の形(ファイルを直に開く。通信を切って)---
        one = web_build.single(os.path.join(tempfile.mkdtemp(), "sign-blocks.html")); pg = b.new_context(offline=True).new_page(); errs = []; pg.on("pageerror", lambda e: errs.append(str(e)))
        pg.goto("file://" + one); wait(can); load(game); pg.click("#webGo"); wait(at(10)); pg.keyboard.down("ArrowRight"); wait(at(60)); pg.keyboard.up("ArrowRight")
        check("HTML 1 個の形: ファイルを開くだけで、通信なしで動く", (errs, "動いています" in st()), ([], True))
        load(proj([], [{"t": "for", "v": "x", "n": N(1000000000), "body": []}, clear])); wait("/終わらない/.test(document.getElementById('status').textContent)", 40); wait(can); load(game); pg.click("#webGo"); wait(at(10))
        check("HTML 1 個の形: 止まらない作品の後も、処理系を作り直して動く", errs, [])
        b.close()
    srv.shutdown()

if __name__ == "__main__":
    try:
        import playwright.sync_api; web_build.pyodide()
    except (ImportError, OSError) as e:
        print(f"(用意が無いので飛ばします: {type(e).__name__}: {e})"); sys.exit(1 if MUST else 0)
    si.run_with_big_stack(lambda: None); sys.setrecursionlimit(20000)
    main()
    print("\n" + ("全部通った" if not bad else f"{bad} 件 食い違い")); sys.exit(1 if bad else 0)
