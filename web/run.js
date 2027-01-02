// run.js — ブロックのエディタ(sign_scratch.html)とフロー型のページ(sign_flow.html)の右の欄に、その場で動くゲームの画面を付ける。web/build.py がページに入れる。
// 処理系は web/worker.mjs(別のスレッド)で動く。ここは画面・キー・ボタンと、止まらなくなった時に Worker を作り直す見張りだけ。
window.SignWeb = (() => {
  "use strict";
  const HANG = 8;                                  // 秒。1 こまがこれより長く終わらなければ、止まらない作品とみなす
  const KEY = {ArrowLeft: 28, ArrowRight: 29, ArrowUp: 30, ArrowDown: 31, Escape: 27, Enter: 13, Backspace: 8, Tab: 9, " ": 32};
  const NAME = {28: "←", 29: "→", 30: "↑", 31: "↓", 32: "スペース"};
  const CSS = `#web{display:flex;flex-direction:column;gap:6px}
#web .row{display:flex;flex-wrap:wrap;gap:6px;align-items:center}
#webcv{width:100%;max-width:min(384px,52vh);aspect-ratio:1/1;image-rendering:pixelated;background:#000;border:1px solid var(--line);border-radius:6px;touch-action:none}
#webkeys .btn{min-width:44px;min-height:40px;touch-action:none;user-select:none;-webkit-user-select:none}
#webfps{font-size:12px;color:var(--muted)}
#weblog{margin:0;font-family:var(--mono);font-size:12px;white-space:pre-wrap;word-break:break-all;color:var(--bad);max-height:140px;overflow:auto}
#web.small #webcv{max-width:min(240px,32vh)}
#webdev{display:flex;flex-direction:column;gap:6px;font-size:13px;border:1px solid var(--line);border-radius:6px;padding:6px 8px}
#webdev label{display:flex;align-items:center;gap:8px} #webdev input{flex:1;min-width:0} #webdev output{min-width:58px;text-align:right}
#webdev .pin{display:inline-flex;align-items:center;gap:6px} #webdev .btn{min-height:40px;touch-action:none;user-select:none;-webkit-user-select:none}
#webdev .btn[aria-pressed=true]{outline:2px solid var(--accent)}
#webdev .led{width:18px;height:18px;border-radius:50%;border:2px solid #8a8a8a;background:rgba(255,45,30,var(--v,0));box-shadow:0 0 calc(var(--v,0)*14px) rgba(255,45,30,var(--v,0))}`;
  const code = e => KEY[e.key] || (e.key.length === 1 && e.key.charCodeAt(0) < 128 ? e.key.charCodeAt(0) : 0);

  // --- 音 ---
  // TONE の標本を作る。sign_audio.py の tone_samples と同じ手順で、1 標本ずつ同じ数になる(test_web.py で比べる)。T は webrun.timbres() の表
  const RATE = 48000, TN = 1024, BANDS = Array.from({length: 10}, (_, j) => 40 << j), HTOP = 23000, tables = new Map();
  const SM = Array.from({length: 257}, (_, j) => Math.round(32768 * (1 - Math.cos(Math.PI * j / 256)) / 2));
  const shr = (x, n) => Math.floor(x / 2 ** n);      // 負の数も切り捨てる右シフト(>> は 32 ビットまで)
  function table(harm, j) {
    const key = JSON.stringify(harm) + j; if (tables.has(key)) return tables.get(key);
    let hs = harm.filter(([h]) => h * BANDS[j] <= HTOP); if (!hs.length) hs = [[1, 1]];
    const s = Array.from({length: TN}, (_, k) => hs.reduce((z, [h, a]) => z + a * Math.sin(2 * Math.PI * h * k / TN), 0)), peak = s.reduce((m, v) => Math.max(m, Math.abs(v)), 0) || 1;
    const t = s.map(v => Math.round(32767 * v / peak)); t.push(t[0]); tables.set(key, t); return t;
  }
  function tone(T, freq, ms, vol, timbre) {
    const {a, b, p: [na, nr, kd, s30, km]} = T[timbre], n = Math.max(1, Math.floor(RATE * ms / 1000)), amp = Math.floor(Math.floor(32767 * vol / 100) * 4 / 5);
    const j = BANDS.findIndex(x => freq <= x), ta = table(a, j), tb = table(b || a, j), inc = Math.floor(freq * 2 ** 32 / RATE), out = new Int16Array(n);
    let ph = 0, d = 2 ** 30, m = 2 ** 30;
    for (let i = 0; i < n; i++) {
      const x = ph >>> 22, fr = ph >>> 6 & 0xffff, va = ta[x] + shr((ta[x + 1] - ta[x]) * fr, 16), vb = tb[x] + shr((tb[x + 1] - tb[x]) * fr, 16);
      const w = vb + shr((va - vb) * m, 30), jr = n - 1 - i, ea = i < na ? SM[Math.floor(i * 256 / na)] : 32768, er = jr < nr ? SM[Math.floor(jr * 256 / nr)] : 32768;
      const e = shr(shr(ea * er, 15) * shr(d, 15), 15);
      out[i] = shr(shr(w * amp, 15) * e, 15);
      d += shr((s30 - d) * kd, 30); m -= shr(m * km, 30); ph = (ph + inc) >>> 0;
    }
    return out;
  }
  const MAXV = 8;                                  // 重ねて鳴らせる数(sign_audio.py と同じ)
  function speaker() {
    let ctx = null, voices = [], T = null;
    const made = new Map();
    const stop = () => { for (const v of voices) v.stop(); voices = []; };
    return {
      set: t => { T = t; },
      wake() { try { ctx ||= new AudioContext({sampleRate: RATE}); if (ctx.state === "suspended") ctx.resume(); } catch (e) { ctx = null; } },      // 押した時に呼ぶ(ブラウザは、押されるまで音を出させない)
      play(list) {
        if (!ctx || !T) return;
        for (const x of list) {
          if (!x) { stop(); continue; }
          const key = x.join(); let buf = made.get(key);
          if (!buf) { const s = tone(T, ...x), f = new Float32Array(s.length); for (let i = 0; i < s.length; i++) f[i] = s[i] / 32768; buf = ctx.createBuffer(1, f.length, RATE); buf.copyToChannel(f, 0); made.set(key, buf); if (made.size > 32) made.delete(made.keys().next().value); }
          while (voices.length >= MAXV) voices.shift().stop();
          const v = ctx.createBufferSource(); v.buffer = buf; v.connect(ctx.destination); v.onended = () => { voices = voices.filter(o => o !== v); }; v.start(); voices.push(v);
        }
      },
      stop,
    };
  }

  // --- 練習用の装置(LED・ボタン・温湿度)---
  const OUT = 1, IN_UP = 2, PWM = 4;
  function bench(el, send) {                       // 装置の並ぶ台。動かすまでピンの使い道は分からないので、届いた分から並べる
    const air = el("div"), row = el("div", {className: "row"}), box = el("div", {id: "webdev", hidden: true}, el("span", {textContent: "練習用の装置(本物の代わり)", style: "color:var(--muted);font-size:12px"}), air, row);
    const val = {t: 23.5, h: 61}, pins = new Map(); let airOn = false;
    const sendAir = () => send("air", val.t, val.h);
    for (const [k, name, min, max, step, unit] of [["t", "温度", -10, 50, 0.5, " ℃"], ["h", "湿度", 0, 100, 1, " %"]]) {
      const i = el("input", {type: "range", min, max, step, value: val[k], id: "web_" + k}), o = el("output", {textContent: val[k] + unit});
      i.oninput = () => { val[k] = +i.value; o.textContent = val[k] + unit; sendAir(); }; air.append(el("label", {}, name, i, o));
    }
    const show = () => { air.hidden = !airOn; box.hidden = !airOn && !pins.size; };
    return {
      box,
      start(flags) { airOn = flags.includes("--i2c"); pins.clear(); row.textContent = ""; show(); if (airOn) sendAir(); },
      pins(list) {
        for (const [p, [mode, v]] of Object.entries(list)) {
          const kind = mode === OUT || mode === PWM ? "led" : "button"; let x = pins.get(p);
          if (!x || x.kind !== kind) {
            if (x) x.node.remove();
            if (kind === "led") { const led = el("span", {className: "led"}), text = el("span"); x = {kind, led, text, node: el("span", {className: "pin"}, led, text)}; }
            else {
              const up = mode === IN_UP, b = el("button", {className: "btn", textContent: `ボタン(ピン ${p})`}); b.dataset.pin = p; b.setAttribute("aria-pressed", "false");
              const put = on => { if ((b.getAttribute("aria-pressed") === "true") === on) return; b.setAttribute("aria-pressed", String(on)); send("pin", +p, on === up ? 0 : 1); };      // プルアップのピンは、押すと 0(LOW)になる
              b.onpointerdown = e => { b.setPointerCapture(e.pointerId); put(true); }; b.onpointerup = b.onpointercancel = b.onblur = () => put(false); b.oncontextmenu = e => e.preventDefault();
              b.onkeydown = e => { if (e.key === " " || e.key === "Enter") { e.preventDefault(); put(true); } }; b.onkeyup = e => { if (e.key === " " || e.key === "Enter") put(false); };
              x = {kind, node: b};
            }
            pins.set(p, x); [...pins].sort((a, b) => a[0] - b[0]).forEach(([, y]) => row.append(y.node));
          }
          if (kind === "led") { const k = mode === PWM ? v / 1000 : v; x.led.style.setProperty("--v", k); x.text.textContent = `LED(ピン ${p})${mode === PWM ? " " + Math.round(k * 100) + " %" : k ? " ON" : " OFF"}`; }
        }
        show();
      },
      stop() { for (const x of pins.values()) if (x.kind === "led") x.led.style.setProperty("--v", 0); },
    };
  }

  // --- アプリとして入れる・オフライン(web/build.py が作る sw.js)---
  function app(el, place, status) {
    if (window.SIGN_WORKER || !/^https?:$/.test(location.protocol) || !navigator.serviceWorker) return;      // HTML 1 個の形には要らない
    const b = el("button", {className: "btn", id: "webInstall", textContent: "アプリとして入れる", hidden: true}); let ask = null; place.append(b);
    addEventListener("beforeinstallprompt", e => { e.preventDefault(); ask = e; b.hidden = false; });
    addEventListener("appinstalled", () => { b.hidden = true; });
    b.onclick = async () => { if (!ask) return; b.hidden = true; ask.prompt(); ask = null; };
    navigator.serviceWorker.register("./sw.js").then(r => r.addEventListener("updatefound", () => { const n = r.installing; n.addEventListener("statechange", () => { if (n.state === "installed" && navigator.serviceWorker.controller) status("新しい版を用意しました。このページを全部閉じて開き直すと、新しくなります", "ok"); }); })).catch(() => {});
  }

  function mount(side, {get, status, small}) {     // get(): {code, flags, restart}。small: 画面を小さめに出す(フロー型)
    const el = (t, a = {}, ...c) => { const x = Object.assign(document.createElement(t), a); x.append(...c); return x; };
    document.head.append(el("style", {textContent: CSS}));
    const go = el("button", {className: "btn", id: "webGo", textContent: "▶ 動かす", disabled: true}), stop = el("button", {className: "btn", id: "webStop", textContent: "■ 止める", disabled: true});
    const fps = el("span", {id: "webfps"}), keys = el("div", {className: "row", id: "webkeys"}), log = el("pre", {id: "weblog", hidden: true});
    const cv = el("canvas", {id: "webcv", width: 96, height: 96, tabIndex: 0}); cv.setAttribute("aria-label", "ゲームの画面");
    const g = cv.getContext("2d");
    const spk = speaker(), dev = bench(el, (...e) => ev(...e)), bar = el("div", {className: "row"}, go, stop, fps);
    side.prepend(el("div", {id: "web", className: small ? "small" : ""}, bar, cv, keys, dev.box, log));
    if (!window.SIGN_WORKER) side.append(el("a", {href: "./about.html", textContent: "このサイトについて(作品の扱い・使っている物)", style: "font-size:12px;color:var(--muted)"})); app(el, bar, status);
    let w = null, ok = false, playing = false, quiet = 0, last = {}, shown = "", held = new Set(), logs = "";
    const send = m => w.postMessage(m);
    const ev = (...e) => { if (playing) send({t: "ev", e}); };
    const buttons = () => { go.disabled = !ok; go.textContent = playing ? "▶ 初めから" : "▶ 動かす"; stop.disabled = !playing; };
    const halt = () => { playing = false; held.clear(); spk.stop(); dev.stop(); fps.textContent = ""; buttons(); };
    const say = t => { logs = t ? (logs + t).slice(-3000) : ""; log.textContent = logs.trim(); log.hidden = !logs.trim(); log.scrollTop = log.scrollHeight; };

    function boot(msg) {
      if (w) w.terminate();
      ok = false; halt(); status(msg || "処理系を読み込んでいます(初めての時は、少しかかります)…", msg && "bad");
      w = window.SIGN_WORKER ? window.SIGN_WORKER() : new Worker("./worker.mjs", {type: "module"});      // SIGN_WORKER: HTML 1 個にまとめた形
      w.onerror = e => { e.preventDefault(); halt(); status("ブラウザの中の処理系を始められませんでした。ページを開き直してください。(" + (e.message || "Worker") + ")", "bad"); };
      w.onmessage = ({data: m}) => {
        quiet = 0;
        if (m.t === "ready") { ok = true; spk.set(m.timbres); buttons(); if (!msg) status("「動かす」を押すと、ここで動きます", "ok"); }
        else if (m.t === "fatal") {
          const was = m.why === "stack" ? "作品の中の呼び出しか式が深すぎて、続けられませんでした。自分を呼び続ける関数が無いか見てください。" : "処理系が続けられなくなりました。(" + m.message + ")";
          if (!ok && m.why !== "stack") { halt(); status("ブラウザの中の処理系を始められませんでした。ページを開き直してください。(" + m.message + ")", "bad"); return; }
          boot(was + "作品は残っています。");
        } else if (!playing) return;               // 止めた後に届いた分
        else if (m.t === "pix") g.putImageData(new ImageData(new Uint8ClampedArray(m.b), 96, 96), 0, 0);
        else if (m.t === "fps") fps.textContent = `1 秒に ${Math.round(m.fps)} こま`;
        else if (m.t === "sound") spk.play(m.list);
        else if (m.t === "pins") dev.pins(m.pins);
        else if (m.t === "log") say(m.log);
        else if (m.t === "reload") say("");         // 直した物を読み込めた: 前のエラーを消す
        else if (m.t === "paused") { if (m.on) { fps.textContent = ""; status("止まっています。作品を直すと、続きから動きます", "bad"); } else { say(""); status("動いています", "ok"); } }
        else if (m.t === "end") { halt(); status("ゲームが終わりました", "ok"); }
      };
    }
    // 見張り: 目が覚めている間だけ数える(タブが隠れている間や、ふたを閉じていた間を数えない)
    setInterval(() => { if (playing && !document.hidden && ++quiet >= HANG) boot(`1 こまが ${HANG} 秒たっても終わらないので、止めました。終わらないくりかえしが無いか見てください。作品は残っています。`); }, 1000);

    function start() {
      if (!ok) return;
      last = get(); say(""); held.clear(); spk.stop(); playing = true; quiet = 0; buttons(); send({t: "start", src: last.code, flags: last.flags}); dev.start(last.flags);
      status("動いています" + (last.flags.includes("--net") ? "。ブラウザ版では、まだネットにはつながりません" : ""), "ok");
    }
    go.onclick = () => { spk.wake(); start(); cv.focus({preventScroll: true}); };
    stop.onclick = () => { send({t: "stop"}); halt(); status("止めました"); };

    // --- キーとマウス ---
    const down = c => { if (c && !held.has(c)) { held.add(c); ev(1, c, 0, 0); } }, up = c => { if (held.delete(c)) ev(2, c, 0, 0); };
    const typing = () => document.activeElement && document.activeElement.matches("input,select,textarea,[contenteditable],[data-pin]") || document.querySelector("dialog[open]");
    addEventListener("keydown", e => { const c = code(e); if (!playing || !c || e.ctrlKey || e.metaKey || e.altKey || typing() || /^(Tab|Backspace|Escape|Enter)$/.test(e.key) && document.activeElement !== cv) return; e.preventDefault(); e.stopImmediatePropagation(); down(c); }, true);
    addEventListener("keyup", e => { const c = code(e); if (!playing || !c) return; if (held.has(c)) { e.preventDefault(); e.stopImmediatePropagation(); } up(c); }, true);
    addEventListener("blur", () => [...held].forEach(up));      // 押したまま別の窓へ移ると、離したことが届かない
    const xy = e => { const r = cv.getBoundingClientRect(), f = (p, a, s) => Math.max(0, Math.min(95, Math.floor((p - a) * 96 / s))); return [f(e.clientX, r.left, r.width), f(e.clientY, r.top, r.height)]; };
    cv.onpointermove = e => ev(3, 0, ...xy(e));
    cv.onpointerdown = e => { cv.setPointerCapture(e.pointerId); const p = xy(e); ev(3, 0, ...p); ev(4, e.button + 1, ...p); };
    cv.onpointerup = e => ev(5, e.button + 1, ...xy(e));
    cv.oncontextmenu = e => e.preventDefault();
    // 画面のキー: その作品が使うキーだけ出す(タブレットの形で使う時のため)
    function showKeys(src) {
      const ks = [...new Set([...src.matchAll(/^KEY_\w+ : (\d+)$/gm)].map(m => +m[1]))].sort((a, b) => a - b);
      if (ks.join() === shown) return; shown = ks.join(); keys.textContent = "";
      for (const c of ks) {
        const b = el("button", {className: "btn", textContent: NAME[c] || String.fromCharCode(c).toUpperCase()}); b.dataset.code = c;
        b.onpointerdown = e => { e.preventDefault(); b.setPointerCapture(e.pointerId); down(c); }; b.onpointerup = b.onpointercancel = () => up(c); b.oncontextmenu = e => e.preventDefault();
        keys.append(b);
      }
    }
    const tools = document.querySelector(".tools");
    if (!window.SIGN_WORKER && tools) tools.append(el("a", {className: "btn", id: "toText", href: "./repl.html", textContent: "文字で書く", title: "Sign の文を自分で打って動かす(電卓としても使える)", style: "text-decoration:none;display:inline-flex;align-items:center;color:inherit"}));
    boot();
    return {
      update() {                                   // ブロックが変わった
        const now = get(); showKeys(now.code);
        if (!playing || now.code === last.code) return;
        if (now.restart !== last.restart || now.flags.join() !== last.flags.join()) start(); else { last = now; send({t: "put", src: now.code}); }
      },
    };
  }
  return {mount, tone};
})();
