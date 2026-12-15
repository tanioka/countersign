"""test_asm_net.py — ネットワーク・IoT の見本を、処理系と asm 版(エミュレータ+同じ仮想装置。ソケットは本物)で走らせて突き合わせる。
echo_server・http_get・mqtt_demo・iot_demo は charset: utf32(日本語の文字列を含む)。実機では未実行。"""
import os, sys, threading, time, socket, subprocess, tempfile, sqlite3, http.server, socketserver
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault("EMU_LIMIT", "4000000000")
import emu_dev, sign_asm, sign_interp, fake_mqtt

fails = 0
def check(name, want, got):
    global fails
    if want == got: print("ok ", name)
    else: fails += 1; print("NG ", name, "\n    want", repr(want)[:300], "\n    got ", repr(got)[:300])

def interp(path, flags, cwd=None):
    r = subprocess.run([sys.executable, os.path.join(HERE, "sign.py"), path] + flags, capture_output=True, timeout=120, stdin=subprocess.DEVNULL, cwd=cwd or HERE)
    return r.stdout.decode("utf-8", "replace")
def emulate(src, specs, wd=None, strict=False):
    tree = sign_interp.parse_source(src)
    if strict:                                   # --asm --strict と同じ道(書き換え + strict の断り)。取り込んだ std.sn なども V10 の道で出す
        sign_asm.STRICT[0] = True
        tree, _rest = sign_asm.strict_rewrite(tree)
    try: asm = sign_asm.generate(tree, "linux", charset="utf32")
    finally: sign_asm.STRICT[0] = False
    old = os.getcwd()
    if wd: os.chdir(wd)
    try: return emu_dev.run_emulated(asm, specs + ["charset=utf32"], b"", wd)
    finally: os.chdir(old)
def tmp_src(name, src):
    d = tempfile.mkdtemp(); p = os.path.join(d, name)
    for f in ("std.sn", "aht25.sn", "sqlite.sn", "mqtt.sn", "sentinel"):          # `名前`@~ は同じフォルダを見る(sentinel/judge.sn は iot_demo が使う)
        os.symlink(os.path.join(HERE, f), os.path.join(d, f))
    open(p, "w", encoding="utf-8").write(src); return p

# ---- echo_server: 日本語を送って、そのまま返ってくる ----
def echo_client(payload, got):
    for _ in range(200):
        try: s = socket.create_connection(("127.0.0.1", 9000), timeout=5); break
        except OSError: time.sleep(0.05)
    else: got.append(b"NOCONN"); return
    s.sendall(payload); s.shutdown(socket.SHUT_WR); buf = b""
    while True:
        d = s.recv(4096)
        if not d: break
        buf += d
    got.append(buf); s.close()
src = open(os.path.join(HERE, "echo_server.sn"), encoding="utf-8").read()
payload = "こんにちは hello\n".encode()
res = []
for kind in ("interp", "emu"):
    got = []; t = threading.Thread(target=echo_client, args=(payload, got)); t.start()
    out = interp(os.path.join(HERE, "echo_server.sn"), ["--net=local"]) if kind == "interp" else emulate(src, ["net=local"])
    t.join(); res.append((out, got))
check("echo_server: 標準出力と、返ってきたバイトが処理系と一致", res[0], res[1])
check("echo_server: 日本語がそのまま返った", res[1][1], [payload])

# ---- http_get: 本文は UTF-8(日本語)。Date は固定 ----
BODY = "<html>こんにちは world</html>\n".encode()
class H(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.0"
    def version_string(self): return "T"
    def date_time_string(self, t=None): return "Mon, 01 Jan 2026 00:00:00 GMT"
    def do_GET(self):
        self.send_response(200); self.send_header("Content-Type", "text/html; charset=utf-8"); self.send_header("Content-Length", str(len(BODY))); self.end_headers(); self.wfile.write(BODY)
    def log_message(self, *a): pass
srv = socketserver.TCPServer(("127.0.0.1", 0), H); port = srv.server_address[1]
threading.Thread(target=srv.serve_forever, daemon=True).start()
src = open(os.path.join(HERE, "http_get.sn"), encoding="utf-8").read().replace("HOST : `example.com`", "HOST : `127.0.0.1`").replace("PORT : 80", "PORT : %d" % port)
p = tmp_src("hg.sn", src)
a, b = interp(p, ["--net=local"]), emulate(src, ["net=local"])
check("http_get: 標準出力(ヘッダと日本語の本文)が処理系と一致", a, b)
check("http_get: 本文の日本語が UTF-8 のまま出た", "こんにちは world" in b, True)
srv.shutdown()

# ---- mqtt_demo: 購読して、来た日本語を出し、sign/count を 5 回出す ----
def mqtt_run(kind):
    br = fake_mqtt.Broker()
    src = open(os.path.join(HERE, "mqtt_demo.sn"), encoding="utf-8").read().replace("PORT : 1883", "PORT : %d" % br.port)
    p = tmp_src("md.sn", src)
    def push(): br.wait(lambda: br.subs); time.sleep(0.3); br.publish_all("sign/in", "こんにちは".encode())
    threading.Thread(target=push, daemon=True).start()
    out = interp(p, ["--net=local"]) if kind == "i" else emulate(src, ["net=local"])
    pubs = [(t, pl) for t, pl, q, r in br.pubs]; br.stop(); return out, pubs
a, b = mqtt_run("i"), mqtt_run("e")
check("mqtt_demo: 標準出力と、ブローカーが受けた PUBLISH が処理系と一致", a, b)
check("mqtt_demo: 日本語を受けて出した・5 回出した", ("受信 sign/in: こんにちは" in b[0], len(b[1])), (True, 5))

# ---- iot_demo: AHT25(偽)・SQLite・MQTT・GPIO(偽)。命令でしきい値を変える ----
def iot_run(kind):
    br = fake_mqtt.Broker(); wd = tempfile.mkdtemp()
    src = open(os.path.join(HERE, "iot_demo.sn"), encoding="utf-8").read().replace("PORT : 1883", "PORT : %d" % br.port)
    p = tmp_src("iot.sn", src)
    def push(): br.wait(lambda: br.subs); br.publish_all("sign/iot/cmd/threshold", b"2000")
    threading.Thread(target=push, daemon=True).start()
    if kind == "i": out = interp(p, ["--i2c=aht25:23.5,61", "--gpio=fake:quiet", "--db=" + wd, "--net=local"], cwd=wd)
    else:
        # iot_demo は番地の定数に数を足す(`ST + 24`)。alpha1 の R62 では番地と数の混ぜは !_ で、strict の処理系もそう答える。ここで見たいのは
        # V10 の末尾呼びの道(std.sn・mqtt.sn)なので、strict の読みの番地の型づけ(補正 14)だけ切って、処理系の既定と同じ答えになることを確かめる
        if kind == "s": os.environ["SIGN_NOPATCH"] = "14"
        try: out = emulate(src, ["i2c=aht25:23.5,61", "gpio=fake:quiet", "db=" + wd, "net=local", "rtimer"], wd, strict=(kind == "s"))
        finally: os.environ.pop("SIGN_NOPATCH", None)
    try: rows = [r[1:] for r in sqlite3.connect(os.path.join(wd, "iot.db")).execute("select * from readings")]     # 時刻(ms)は実時間なので比べない
    except Exception as ex: rows = [str(ex)]
    pubs = list(br.pubs); br.stop(); return out, rows, pubs
a, b, c = iot_run("i"), iot_run("e"), iot_run("s")
check("iot_demo: 標準出力・DB の行・MQTT へ出したものが処理系と一致", a, b)
check("iot_demo: --strict で出した機械語も同じ(std.sn・mqtt.sn などが V10 の末尾呼びの道で出る。番地の型づけ=補正 14 は切る)", a, c)
check("iot_demo: しきい値が変わり、6 件記録した", ("しきい値を変えた(×100): 2000" in b[0], len(b[1])), (True, 6))

# ---- 乱数: rand_seed を呼ばない(種の番地が書かれていない)ときも、インタープリタと機械語で同じ値(未書込みの読みは、インタープリタでは単位・機械語では 0) ----
rsrc = "`std.sn`@~\nseq3 (println_int (rand_int 1000)) (println_int (rand_int 1000)) (println_int (rand_int 1000))\n"
p = tmp_src("rnd.sn", rsrc)
a, b = interp(p, []), emulate(rsrc, [], os.path.dirname(p))
check("rand_int: 種を決めない最初の値が、インタープリタと機械語で一致", a.split()[:3], b[0].split()[:3] if isinstance(b, tuple) else b.split()[:3])
check("rand_int: 種を決めない最初の値は、既定の種 12345 から(rand_seed 12345 と同じ)", a.split()[0], interp(tmp_src("rnd2.sn", "`std.sn`@~\nseq2 (rand_seed 12345) (println_int (rand_int 1000))\n"), []).split()[0])

print("\n全部 ok" if not fails else "\n失敗 %d 件" % fails)
sys.exit(1 if fails else 0)
