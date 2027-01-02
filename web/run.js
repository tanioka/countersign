// run.js — ブロックのエディタ(sign_scratch.html)の右の欄に、その場で動くゲームの画面を付ける。web/build.py がページに入れる。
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
#weblog{margin:0;font-family:var(--mono);font-size:12px;white-space:pre-wrap;word-break:break-all;color:var(--bad);max-height:140px;overflow:auto}`;
  const code = e => KEY[e.key] || (e.key.length === 1 && e.key.charCodeAt(0) < 128 ? e.key.charCodeAt(0) : 0);

  function mount(side, {get, status}) {            // get(): {code, flags, restart}
    const el = (t, a = {}, ...c) => { const x = Object.assign(document.createElement(t), a); x.append(...c); return x; };
    document.head.append(el("style", {textContent: CSS}));
    const go = el("button", {className: "btn", id: "webGo", textContent: "▶ 動かす", disabled: true}), stop = el("button", {className: "btn", id: "webStop", textContent: "■ 止める", disabled: true});
    const fps = el("span", {id: "webfps"}), keys = el("div", {className: "row", id: "webkeys"}), log = el("pre", {id: "weblog", hidden: true});
    const cv = el("canvas", {id: "webcv", width: 96, height: 96, tabIndex: 0}); cv.setAttribute("aria-label", "ゲームの画面");
    const g = cv.getContext("2d");
    side.prepend(el("div", {id: "web"}, el("div", {className: "row"}, go, stop, fps), cv, keys, log));
    let w = null, ok = false, playing = false, quiet = 0, last = {}, shown = "", held = new Set(), logs = "";
    const send = m => w.postMessage(m);
    const ev = (...e) => { if (playing) send({t: "ev", e}); };
    const buttons = () => { go.disabled = !ok; go.textContent = playing ? "▶ 初めから" : "▶ 動かす"; stop.disabled = !playing; };
    const halt = () => { playing = false; held.clear(); fps.textContent = ""; buttons(); };
    const say = t => { logs = t ? (logs + t).slice(-3000) : ""; log.textContent = logs.trim(); log.hidden = !logs.trim(); log.scrollTop = log.scrollHeight; };

    function boot(msg) {
      if (w) w.terminate();
      ok = false; halt(); status(msg || "処理系を読み込んでいます(初めての時は、少しかかります)…", msg && "bad");
      w = window.SIGN_WORKER ? window.SIGN_WORKER() : new Worker("./worker.mjs", {type: "module"});      // SIGN_WORKER: HTML 1 個にまとめた形
      w.onerror = e => { e.preventDefault(); halt(); status("ブラウザの中の処理系を始められませんでした。ページを開き直してください。(" + (e.message || "Worker") + ")", "bad"); };
      w.onmessage = ({data: m}) => {
        quiet = 0;
        if (m.t === "ready") { ok = true; buttons(); if (!msg) status("「動かす」を押すと、ここで動きます", "ok"); }
        else if (m.t === "fatal") {
          const was = m.why === "stack" ? "作品の中の呼び出しか式が深すぎて、続けられませんでした。自分を呼び続ける関数が無いか見てください。" : "処理系が続けられなくなりました。(" + m.message + ")";
          if (!ok && m.why !== "stack") { halt(); status("ブラウザの中の処理系を始められませんでした。ページを開き直してください。(" + m.message + ")", "bad"); return; }
          boot(was + "積んだブロックは残っています。");
        } else if (!playing) return;               // 止めた後に届いた分
        else if (m.t === "pix") g.putImageData(new ImageData(new Uint8ClampedArray(m.b), 96, 96), 0, 0);
        else if (m.t === "fps") fps.textContent = `1 秒に ${Math.round(m.fps)} こま`;
        else if (m.t === "log") say(m.log);
        else if (m.t === "reload") say("");         // 直した物を読み込めた: 前のエラーを消す
        else if (m.t === "paused") { if (m.on) { fps.textContent = ""; status("止まっています。ブロックを直すと、続きから動きます", "bad"); } else { say(""); status("動いています", "ok"); } }
        else if (m.t === "end") { halt(); status("ゲームが終わりました", "ok"); }
      };
    }
    // 見張り: 目が覚めている間だけ数える(タブが隠れている間や、ふたを閉じていた間を数えない)
    setInterval(() => { if (playing && !document.hidden && ++quiet >= HANG) boot(`1 こまが ${HANG} 秒たっても終わらないので、止めました。終わらないくりかえしが無いか見てください。積んだブロックは残っています。`); }, 1000);

    function start() {
      if (!ok) return;
      last = get(); say(""); held.clear(); playing = true; quiet = 0; buttons(); send({t: "start", src: last.code, flags: last.flags});
      const no = [last.flags.includes("--sound") && "音は鳴りません", last.flags.includes("--net") && "ネットにはつながりません"].filter(Boolean).join("。");
      const fake = last.flags.includes("--gpio") || last.flags.includes("--i2c") ? "ピンとセンサーは練習用です(いつも 23.5 ℃・61 %)" : "";
      status(["動いています", no && "ブラウザ版では、まだ" + no, fake].filter(Boolean).join("。"), "ok"); cv.focus({preventScroll: true});
    }
    go.onclick = start;
    stop.onclick = () => { send({t: "stop"}); halt(); status("止めました"); };

    // --- キーとマウス ---
    const down = c => { if (c && !held.has(c)) { held.add(c); ev(1, c, 0, 0); } }, up = c => { if (held.delete(c)) ev(2, c, 0, 0); };
    const typing = () => document.activeElement && document.activeElement.matches("input,select,textarea,[contenteditable]") || document.querySelector("dialog[open]");
    addEventListener("keydown", e => { const c = code(e); if (!playing || !c || e.ctrlKey || e.metaKey || e.altKey || typing() || e.key === "Tab" && document.activeElement !== cv) return; e.preventDefault(); e.stopImmediatePropagation(); down(c); }, true);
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
    boot();
    return {
      update() {                                   // ブロックが変わった
        const now = get(); showKeys(now.code);
        if (!playing || now.code === last.code) return;
        if (now.restart !== last.restart || now.flags.join() !== last.flags.join()) start(); else { last = now; send({t: "put", src: now.code}); }
      },
      worker: () => w, start,
    };
  }
  return {mount};
})();
