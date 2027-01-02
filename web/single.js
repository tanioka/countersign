// HTML 1 個にまとめた形の読み込み: サイトのファイルの代わりに、ページに埋めた物を受け取って使う。
// ファイルを直に開いた時(file://)は、ほかのファイルを読めず、Blob の Worker も作れないので、この Worker は data URL から始まる。
const embedded = new Promise(done => self.addEventListener("message", e => { if (e.data.t === "files") done(e.data.files); }));
async function load() {
  const F = await embedded, at = "https://embedded.invalid/";      // 本当には読みに行かない名前
  const url = n => URL.createObjectURL(new Blob([F[n]], {type: "text/javascript"}));
  const real = self.fetch.bind(self), TYPE = {"pyodide.asm.wasm": "application/wasm", "python_stdlib.zip": "application/zip"};
  self.fetch = (u, o) => { const s = String(u && u.url || u), n = s.slice(at.length); return s.startsWith(at) && TYPE[n] ? Promise.resolve(new Response(F[n], {headers: {"Content-Type": TYPE[n]}})) : real(u, o); };
  const asm = (await import(url("pyodide.asm.mjs"))).default, {loadPyodide} = await import(url("pyodide.mjs"));
  return [await loadPyodide({indexURL: at, createPyodideModule: asm, lockFileContents: new TextDecoder().decode(F["pyodide-lock.json"]), stdLibURL: at + "python_stdlib.zip"}), F["sign.zip"].buffer];
}
