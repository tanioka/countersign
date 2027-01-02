"""test_flow.py — sign_flow.html(データフロー型。ノードを線でつなぎ、数の流れを流す)の試験。
  1. フロー → ブロックの作品 → Sign(ページの FLOW と、sign_scratch.html の GEN を node で走らせる)を、本物のゲーム機で動かして値を確かめる
     (偽の GPIO・温湿度センサー、練習用の MQTT ブローカー iot_broker.py)
  2. 画面の操作(Playwright と Chromium があれば。ノードを置く・線を引く・輪と 2 本目の線を断る・消す・ブロックで開く・見本)
"""
import sample_path          # 試験の置き場と、最後の値の印字を用意する(最初に取り込む)
import io, json, os, re, shutil, socket, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import sign_interp as si, sign_console as sc

bad = 0
def check(name, got, want):
    global bad
    ok = got == want
    if not ok: bad += 1
    print(("ok  " if ok else "NG  ") + name + ("" if ok else f"\n    得た: {got!r}\n    期待: {want!r}"))

NODE = shutil.which("node")
SCR = open(os.path.join(HERE, "sign_scratch.html"), encoding="utf-8").read()
FLW = open(os.path.join(HERE, "sign_flow.html"), encoding="utf-8").read()
GENJS = re.search(r'<script id="gen">([\s\S]*?)</script>', SCR).group(1)
FLOWJS = re.search(r'<script id="flow">([\s\S]*?)</script>', FLW).group(1)
RUNNER = (GENJS.replace('if (typeof module !== "undefined") module.exports = GEN;', "") + "\n"
          + FLOWJS.replace('if (typeof module !== "undefined") module.exports = FLOW;', "")
          + "\nlet s='';process.stdin.on('data',d=>s+=d).on('end',()=>{const q=JSON.parse(s);"
            "if(q.cycle)return process.stdout.write(JSON.stringify(FLOW.makesCycle(q.flow,q.cycle[0],q.cycle[1])));"
            "const r=FLOW.toProject(q.flow);process.stdout.write(JSON.stringify({project:r.project,warn:r.warn,code:GEN.generate(r.project)}));});")

def node_run(q):
    with tempfile.NamedTemporaryFile("w", suffix=".js", delete=False, encoding="utf-8") as f: f.write(RUNNER); n = f.name
    try: return json.loads(subprocess.run([NODE, n], input=json.dumps(q), capture_output=True, text=True, timeout=30, check=True).stdout)
    finally: os.unlink(n)

def conv(flow): return node_run({"flow": flow})

def nd(i, t, **p): return {"id": i, "type": t, "x": 0, "y": 0, "props": p}
def W(a, b, port=0): return {"from": a, "port": port, "to": b}

def vcell(i): return 0x200000 + 8 * i

def play(code, nv, frames=3, gpio=None, i2c=None, net=None, press_at=None, realtime=0):
    """生成した Sign をゲーム機で動かし、変数(vars の並び)の値・出したピン・知らせを返す。"""
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(code)
    kw = {k: v for k, v in (("gpio", gpio), ("i2c", i2c), ("net", net)) if v is not None}
    disp, timer, inp = sc.setup("null:96x96", True, "", **kw)
    g = [x for x in si.DEVICES if type(x).__name__ == "Gpio"]
    out = io.StringIO(); con = sc.Console(path, 60, False, out); con.display, con.timer = disp, timer
    t0 = time.time(); i = 0
    while (i < frames) if not realtime else (time.time() - t0 < realtime):
        if press_at is not None and i == press_at and g: g[0].be.inputs[27] = 0
        if not con.frame(): break
        timer.write(4, 16); i += 1
        if realtime: time.sleep(0.02)
    return [si.MEMORY.get(vcell(k)) for k in range(nv)], (dict(g[0].be.levels) if g else None), out.getvalue()

def strict_ok(code):
    d = tempfile.mkdtemp(); path = os.path.join(d, "g.sn"); open(path, "w", encoding="utf-8").write(code)
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), "--strict", path], capture_output=True, text=True, timeout=120)
    return ("エラー" in r.stderr, r.returncode)

def main():
    # --- 置いてある作品(本の 9 章)---
    PJ = os.path.join(HERE, "sign_projects"); rd = lambda f: open(os.path.join(PJ, f), encoding="utf-8").read()
    check("作品: 置いてあるフロー型の .sn は今の生成と同じ", [f for f in sorted(os.listdir(PJ)) if re.fullmatch(r"jr.*\.json", f) and "nodes" in json.loads(rd(f)) and conv(json.loads(rd(f)))["code"] != rd(f[:-5] + ".sn")], [])
    # --- 範囲 → 写像 → 絞り込み → 畳み込み(合計)→ 画面、写像 → 畳み込み(最大)→ 画面 ---
    f1 = {"nodes": [nd(1, "range", a=1, b=10), nd(2, "map", o="*", k=2), nd(3, "filter", o=">=", k=10), nd(4, "fold", f="sum"), nd(5, "screen", text="SUM"),
                    nd(6, "fold", f="max"), nd(7, "screen", text="MAX")],
          "wires": [W(1, 2), W(2, 3), W(3, 4), W(4, 5), W(2, 6), W(6, 7)]}
    r = conv(f1); p = r["project"]
    check("作品: 処理・出口のノードは引数の無い手続き(関数のブロック)、出口ごとにリスト、入口は はじめに の帽子の中",
          ([f["name"] for f in p["funcs"]], p["lists"], [s["hat"] for s in p["scripts"]]),
          (["写像2", "絞り込み3", "畳み込み4", "画面5", "畳み込み6", "画面7"], ["範囲1", "写像2", "絞り込み3", "畳み込み4", "畳み込み6"], ["init", "tick", "def", "def", "def", "def", "def", "def"]))
    vals, _, err = play(r["code"], 3)
    check("流れ: 1〜10 を 2 倍し、10 以上だけ足すと 90、2 倍の最大は 20", (vals[1:], err), ([90, 20], ""))
    check("流れ: 段は Sign の流れの節(写像 [* 2,]・絞り込み [>= 10,]・畳み込み [+]・[mx2])になる",
          all(x in r["code"] for x in ["([* 2,] (lv L1 1 @L1)~)", "([>= 10,] (lv L2 1 @L2)~)", "([+] (lv L3 1 @L3)~) | 0", "([mx2] (lv L2 1 @L2)~) | 0"]), True)
    check("流れ: 生成した Sign は --strict でもエラーなし", strict_ok(r["code"]), (False, 0))

    # --- 温湿度センサー → 窓 → 平均 → ヒステリシス → LED、→ 画面、→ 変わったときだけ、ボタン → 振り分け → 明るさ ---
    f2 = {"nodes": [nd(1, "sensor", ms=100, kind="t"), nd(2, "window", n=3), nd(3, "avg"), nd(4, "hyst", hi=28, lo=26), nd(5, "led", pin=17), nd(6, "screen", text="TEMP"),
                    nd(7, "button", pin=27), nd(8, "switch", o="=", k=1), nd(9, "pwm", pin=18), nd(10, "map", o="+", k=40), nd(11, "pwm", pin=19), nd(12, "rbe"), nd(13, "screen", text="HYS")],
          "wires": [W(1, 2), W(2, 3), W(3, 4), W(4, 5), W(3, 6), W(7, 8), W(8, 9, 0), W(8, 10, 1), W(10, 11), W(4, 12), W(12, 13)]}
    r = conv(f2); vn = r["project"]["vars"]
    vals, pins, err = play(r["code"], len(vn), frames=60, gpio="fake:quiet", i2c="aht25:29.0,50", press_at=30)
    v = dict(zip(vn, vals))
    check("計測・制御: 29 ℃の平均が 28 以上 → ヒステリシス 1 → ピン 17 が ON、画面に 29、変わったときだけ 1。ボタンを押す(1)→ 振り分けの「合う」→ ピン 18 に 1 %",
          (v["画面6の値"], v["ヒステリシス4の状態"], v["画面13の値"], pins, err), (29, 1, 1, {17: 1, 18: 10}, ""))
    vals, pins, err = play(r["code"], len(vn), frames=60, gpio="fake:quiet", i2c="aht25:24.0,50")
    v = dict(zip(vn, vals))
    check("計測・制御: 24 ℃ならヒステリシス 0 → ピン 17 は OFF。ボタンを押さなければ明るさの出口は動かない", (v["画面6の値"], v["ヒステリシス4の状態"], pins, err), (24, 0, {17: 0}, ""))
    check("計測・制御: 案内に --gpio --i2c。--strict でもエラーなし", ("96x96 --gpio --i2c`" in r["code"], strict_ok(r["code"])), (True, (False, 0)))
    # ヒステリシスの間(27 ℃)は前のまま: 29 → 27 と下がっても 1 のまま、25 で 0
    f2h = {"nodes": [nd(1, "range", a=0, b=0), nd(2, "map", o="+", k=29), nd(3, "hyst", hi=28, lo=26), nd(4, "screen", text="A"),
                     nd(5, "range", a=0, b=0), nd(6, "map", o="+", k=27), nd(7, "hyst", hi=28, lo=26), nd(8, "screen", text="B")],
           "wires": [W(1, 2), W(2, 3), W(3, 4), W(5, 6), W(6, 7), W(7, 8)]}
    r = conv(f2h); vals, _, err = play(r["code"], len(r["project"]["vars"]))
    v = dict(zip(r["project"]["vars"], vals))
    check("ヒステリシス: 29 は 1、27(しきい値の間)は前のまま 0", (v["画面4の値"], v["画面8の値"], err), (1, 0, ""))

    # --- MQTT: はじめに → 送る、受信 → 絞り込み(> 10)→ 写像(× 3)→ 送る、受信 → 画面 ---
    s_ = socket.socket(); s_.bind(("127.0.0.1", 0)); bport = s_.getsockname()[1]; s_.close()
    f3 = {"nodes": [nd(1, "mqttin", tp="t/in"), nd(2, "filter", o=">", k=10), nd(3, "map", o="*", k=3), nd(4, "mqttout", tp="t/out"), nd(5, "screen", text="IN"),
                    nd(6, "start", k=7), nd(7, "mqttout", tp="t/hello")],
          "wires": [W(1, 2), W(2, 3), W(3, 4), W(1, 5), W(6, 7)], "mqtt": {"host": "127.0.0.1", "port": bport}}
    r = conv(f3); vn = r["project"]["vars"]
    br = subprocess.Popen([sys.executable, os.path.join(HERE, "iot_broker.py"), "--port", str(bport), "--inject", "1.5:t/in:21", "--inject", "2.0:t/in:5"],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    time.sleep(0.5)
    try: vals, _, err = play(r["code"], len(vn), net="local", realtime=3.2)
    finally:
        time.sleep(0.3); br.terminate(); blog = br.communicate()[0]
    v = dict(zip(vn, vals))
    check("MQTT: はじめに 7 を送る・21 が届くと 10 より大きいので 3 倍の 63 を送る・5 は絞り込みで止まる・画面は最後に届いた 5",
          ("t/hello = 7" in blog, "t/out = 63" in blog, "t/out = 15" in blog, v["画面5の値"], err), (True, True, False, 5, ""))
    check("MQTT: 案内に --net。--strict でもエラーなし", ("96x96 --net`" in r["code"], strict_ok(r["code"])), (True, (False, 0)))

    # --- 形の誤り ---
    r = conv({"nodes": [nd(1, "start", k=1), nd(2, "map", o="*", k=2), nd(3, "led", pin=17)], "wires": [W(1, 3)]})
    check("形: 入口のつながっていないノードは作らず、知らせる", (r["warn"], [f["name"] for f in r["project"]["funcs"]]), (["写像2 は入口がつながっていません"], ["LED3"]))
    loop = {"nodes": [nd(1, "start"), nd(2, "map"), nd(3, "map")], "wires": [W(1, 2), W(2, 3)]}
    check("形: 線が輪になるつなぎ方を見分ける(3 → 2 は輪、1 → 3 は輪でない、自分へは輪)",
          (node_run({"flow": loop, "cycle": [3, 2]}), node_run({"flow": loop, "cycle": [1, 3]}), node_run({"flow": loop, "cycle": [2, 2]})), (True, False, True))
    r = conv({"nodes": [], "wires": []})
    check("形: 空のフローでも Sign ができる(エラーなし)", ("tick : z ?" in r["code"], play(r["code"], 1)[2]), (True, ""))

def ui():
    try:
        from playwright.sync_api import sync_playwright
    except ImportError:
        print("(Playwright が無いので、画面の操作の試験は飛ばします)"); return
    s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    srv = subprocess.Popen([sys.executable, os.path.join(HERE, "sign_editor.py"), "--port", str(port), "--no-open"], stdout=subprocess.DEVNULL)
    time.sleep(1.0)
    game = os.path.join(HERE, "sign_projects", "blocks_game.sn"); had = os.path.exists(game)
    old = open(game, encoding="utf-8").read() if had else None
    try:
        with sync_playwright() as p:
            b = p.chromium.launch(); ctx = b.new_context(viewport={"width": 1500, "height": 1000}); pg = ctx.new_page()
            errs = []; pg.on("pageerror", lambda e: errs.append(str(e)))
            pg.goto(f"http://127.0.0.1:{port}/flow"); pg.wait_for_timeout(600)
            pg.evaluate("localStorage.clear()"); pg.select_option("#exSel", "range"); pg.wait_for_timeout(500)
            code = lambda: pg.text_content("#tools") + pg.text_content("#code")
            check("画面: /flow で生成器が入り、見本のフローから Sign ができる", ("tick : z ?" in code(), "[* 2,]" in code()), (True, True))
            pg.click("#tabCode"); shown = [bool(re.search(r"^`変数 |^`リスト ", code(), re.M))]; pg.uncheck("#showCm"); pg.wait_for_timeout(100); shown.append(bool(re.search(r"^`", code(), re.M)))
            pg.check("#showCm"); pg.click("#tabSet")
            check("画面: できた Sign に説明の行が出て、「説明の行も見せる」を外すと消える", shown, [True, False])
            check("画面: 見本のノードと線が描かれる", (pg.locator("#nodes .node").count(), pg.locator("#wires path.hit").count()), (7, 6))
            # ノードを置く(棚をクリック)→ 線を引く
            n0 = pg.locator("#nodes .node").count()
            pg.click("#pal .pitem[data-type=led]"); pg.wait_for_timeout(300)
            check("画面: 棚をクリックするとノードが増え、選ばれて設定が出る", (pg.locator("#nodes .node").count(), "ピン(BCM)" in pg.inner_text("#paneSet")), (n0 + 1, True))
            def drag_wire(src, dst):
                a = src.bounding_box(); c = dst.bounding_box()
                pg.mouse.move(a["x"] + 7, a["y"] + 7); pg.mouse.down(); pg.mouse.move(a["x"] + 60, a["y"] + 20, steps=4)
                pg.mouse.move(c["x"] + 7, c["y"] + 7, steps=10); pg.mouse.up(); pg.wait_for_timeout(300)
            led = pg.locator("#nodes .node").last
            led.scroll_into_view_if_needed()
            drag_wire(pg.locator('#nodes .node[data-id="4"] .port.pout'), led.locator(".port.pin"))
            check("画面: 出口から入口へ線を引くと、つながって Sign に LED の手続きが入る", (pg.locator("#wires path.hit").count(), "GPIO :" in code()), (7, True))
            drag_wire(pg.locator('#nodes .node[data-id="6"] .port.pout'), led.locator(".port.pin"))
            check("画面: 入口に 2 本目の線はつなげない", (pg.locator("#wires path.hit").count(), "1 本だけ" in pg.inner_text("#status")), (7, True))
            led.click(); pg.wait_for_timeout(200); pg.keyboard.press("Delete"); pg.wait_for_timeout(300)
            check("画面: 選んだノードを Delete で消すと、線も消える", (pg.locator("#nodes .node").count(), pg.locator("#wires path.hit").count(), "GPIO :" in code()), (n0, 6, False))
            pg.click("#pal .pitem[data-type=map]"); pg.wait_for_timeout(200); pg.click("#pal .pitem[data-type=map]"); pg.wait_for_timeout(300)
            ma, mb = pg.locator("#nodes .node").nth(n0), pg.locator("#nodes .node").nth(n0 + 1)
            mb.scroll_into_view_if_needed(); drag_wire(ma.locator(".port.pout"), mb.locator(".port.pin"))
            drag_wire(mb.locator(".port.pout"), ma.locator(".port.pin"))
            check("画面: 輪になる線はつなげない(A → B のあとの B → A)", (pg.locator("#wires path.hit").count(), "輪" in pg.inner_text("#status")), (7, True))
            for loc in (mb, ma): loc.locator(".hd").click(); pg.wait_for_timeout(150); pg.keyboard.press("Delete"); pg.wait_for_timeout(250)
            # ブロックで開く: 同じプログラムがブロックのエディタに出る
            with ctx.expect_page() as np_:
                pg.click("#btnBlocks")
            bp = np_.value; bp.wait_for_timeout(1200)
            check("画面: ブロックで開くと、ブロックのエディタに定義の帽子(写像2・絞り込み3 …)が出て、同じ Sign になる",
                  (bp.locator("#wsin .blk.hat.fndef", has_text="写像2").count(), "[* 2,]" in bp.text_content("#code")), (1, True))
            bp.close()
            # 見本: どれも Sign ができ、ノードが重ならない
            ids = pg.evaluate("[...document.querySelectorAll('#exSel option')].map(o => o.value)")
            check("画面: 見本が 3 つ選べる", ids, ["temp", "range", "net"])
            for ex in ids:
                pg.select_option("#exSel", ex); pg.wait_for_timeout(500)
                ov = pg.evaluate("""(() => { const bs = [...document.querySelectorAll('#nodes .node')].map(b => b.getBoundingClientRect()); let o = 0;
                    for (let i = 0; i < bs.length; i++) for (let j = i + 1; j < bs.length; j++) { const a = bs[i], c = bs[j]; if (a.left < c.right && c.left < a.right && a.top < c.bottom && c.top < a.bottom) o++; } return o; })()""")
                fl = json.loads(pg.evaluate("localStorage.getItem('sign_flow_project')"))
                r = conv(fl)
                check(f"見本 {ex}: ノードが重ならず、Sign ができ、知らせが無い", (ov, "tick : z ?" in r["code"], r["warn"]), (0, True, []))
                if ex == "temp":
                    vn = r["project"]["vars"]; vals, pins, err = play(r["code"], len(vn), frames=130, gpio="fake:quiet", i2c="aht25:30.0,50")
                    check("見本 temp: 30 ℃ → 平均 30 → LED が点き、画面に 30", (dict(zip(vn, vals))["画面6の値"], pins, err), (30, {17: 1}, ""))
                if ex == "range":
                    vn = r["project"]["vars"]; vals, _, err = play(r["code"], len(vn))
                    check("見本 range: 合計 90・最大 20", ([dict(zip(vn, vals))[k] for k in ["画面5の値", "画面7の値"]], err), ([90, 20], ""))
            fav = """(async () => { const l = document.querySelector('link[rel=icon]'); if (!l) return null;
                const im = new Image(); im.src = l.href; await im.decode(); return [im.naturalWidth, im.naturalHeight]; })()"""
            sizes = []
            for path in ("/flow", "/scratch", "/"):
                pg.goto(f"http://127.0.0.1:{port}{path}"); pg.wait_for_timeout(400); sizes.append(pg.evaluate(fav))
            check("画面: フロー・ブロック・ブロックエディタのタブのアイコンは countersign のロゴ(64 ピクセルの PNG を埋めた物)", sizes, [[64, 64]] * 3)
            check("画面: ページにエラーがない", errs, [])
            b.close()
    finally:
        srv.terminate()
        if had: open(game, "w", encoding="utf-8").write(old)
        elif os.path.exists(game): os.unlink(game)

if NODE is None:
    print("(node が無いので、フローの試験は飛ばします)")
else:
    def guarded():
        global bad
        try: main()
        except Exception:
            import traceback; traceback.print_exc(); bad += 1
    si.run_with_big_stack(guarded)
    if os.environ.get("SIGN_NO_UI") != "1":
        try: ui()
        except Exception:
            import traceback; traceback.print_exc(); bad += 1
print("\n" + ("全部通った" if not bad else f"{bad} 件 食い違い")); sys.exit(1 if bad else 0)
