// worker.mjs — Pyodide(ブラウザで動く Python)を読み込み、今のゲーム機をそのまま 1 こまずつ動かす。web/run.js が作る。
// 受ける: {t:"start", src, flags} 初めから / {t:"put", src} 動かしたまま差し替え / {t:"ev", e: 出来事(webrun.py の frame)} / {t:"stop"} / {t:"text", op, s, flags} 文字で書く頁 / {t:"bench", …} 試験用
// 送る:   ready(音色の表) / out(文字の出力) / done / pix(画素) / sound(鳴らす音) / pins(ピンの変化) / log / fps / paused / end / stopped / fatal
// <load> HTML 1 個にまとめる形では、build.py がここから </load> までを web/single.js に入れ替える
import {loadPyodide} from "./pyodide/pyodide.mjs";
async function load() {
  const base = new URL("./", self.location.href).href;
  const zip = fetch(base + "sign.zip").then(r => { if (!r.ok) throw new Error("sign.zip を読めません(" + r.status + ")"); return r.arrayBuffer(); });
  return [await loadPyodide({indexURL: base + "pyodide/"}), await zip];
}
// </load>
const post = (m, move) => self.postMessage(m, move || []);
const FPS = 60;                                    // 窓のゲーム機と同じ。間に合わない作品は、出せる速さで動く
let py = null, R = null, X = null, run = null, queue = [];

const ready = (async () => {
  const [p, zip] = await load();
  p.unpackArchive(zip, "zip", {extractDir: "/sign"});
  p.runPython("import sys; sys.path.insert(0, '/sign'); import webrun");
  const W = p.pyimport("webrun"); R = W.RUN; X = W.TEXT; X.emit = (kind, s) => post({t: "out", kind, s}); py = p; post({t: "ready", timbres: JSON.parse(W.timbres())});
})().catch(e => fatal(e));

// Pyodide は、スタックを使い切るなどで一度落ちると、もう使えない。ページの側が Worker ごと作り直す
function fatal(e) { run = null; post({t: "fatal", why: /call stack|recursion/i.test(String(e)) ? "stack" : "other", message: String(e && e.message || e).slice(-400)}); }

function pixels() {
  const v = R.pixels(), b = v.getBuffer("u32"), n = b.data.length, out = new Uint32Array(n);
  for (let i = 0; i < n; i++) { const c = b.data[i]; out[i] = 0xff000000 | (c & 255) << 16 | c & 0xff00 | c >>> 16 & 255; }
  b.release(); v.destroy(); return out.buffer;
}

function loop() {
  const me = run = {}; let n = 0, ms = 0, t0 = performance.now(), next = t0, paused = false;
  const step = () => {
    if (run !== me) return;
    const a = performance.now(), ev = JSON.stringify(queue); queue = [];
    try {
      const r = JSON.parse(R.frame(ev)), b = pixels(), z = performance.now();
      post({t: "pix", b}, [b]);
      if (r.sound.length) post({t: "sound", list: r.sound});
      if (Object.keys(r.pins).length) post({t: "pins", pins: r.pins});
      if (r.reload) post({t: "reload"});
      if (r.log) post({t: "log", log: r.log});
      if (r.paused !== paused) { paused = r.paused; post({t: "paused", on: paused}); }
      n++; ms += z - a;
      if (z - t0 >= 1000) { post({t: "fps", fps: n * 1000 / (z - t0), ms: ms / n}); n = 0; ms = 0; t0 = z; }
      if (!r.go) { run = null; post({t: "end"}); return; }
      next = Math.max(next + 1000 / FPS, z); setTimeout(step, paused ? 100 : Math.max(0, next - z));
    } catch (e) { fatal(e); }
  };
  step();
}

self.onmessage = async e => {
  const m = e.data; await ready; if (!py) return;
  try {
    if (m.t === "start") { run = null; queue = []; const f = py.toPy(m.flags || []); R.start(m.src, f); f.destroy(); loop(); }
    else if (m.t === "put") { if (run) R.put(m.src); }
    else if (m.t === "ev") { if (run) queue.push(m.e); }
    else if (m.t === "stop") { run = null; R.stop(); post({t: "stopped"}); }
    else if (m.t === "text") {                     // 「Sign を文字で書く」の頁。op は webrun.Text の open / line / file
      const f = py.toPy(m.flags || []); let more = false;
      if (m.op === "open") X.open(f); else if (m.op === "line") more = X.line(m.s); else X.file(m.s, f);
      f.destroy(); post({t: "done", op: m.op, more});
    }
    else if (m.t === "bench") {                    // 試験(test_web.py): 仮想の時計と台本で frames こま動かし、毎こまの画素を返す
      run = null; const f = py.toPy(m.flags || []); R.start(m.src, f, true, m.script || ""); f.destroy();
      const pix = [], sound = []; let log = "";
      for (let i = 0; i < m.frames; i++) { const r = JSON.parse(R.frame("[]")); log += r.log; sound.push(...r.sound); pix.push(pixels()); R.timer.write(4, 16); if (!r.go) break; }
      R.stop(); post({t: "bench", pix, log, sound});
    }
  } catch (x) { fatal(x); }
};
