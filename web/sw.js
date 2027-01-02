// sw.js — サイトの全部のファイルを端末に置き、通信が無くても開けるようにする(Service Worker)。一覧と版は web/build.py が入れる。
// 新しい版は裏で取っておき、ページが全部閉じられた後に入れ替わる(動いている途中で、古いページと新しい処理系が混ざらないように)。
const SITE = "sign-site-/*VERSION*/", PY = "sign-pyodide-/*PYVERSION*/", SITE_FILES = /*SITE*/[], PY_FILES = /*PYODIDE*/[];
const fill = async (name, files) => {
  const c = await caches.open(name), have = new Set((await c.keys()).map(r => r.url));
  await Promise.all(files.map(f => new Request(new URL(f, self.location.href), {cache: "no-cache"})).filter(r => !have.has(r.url)).map(async r => { const a = await fetch(r); if (!a.ok) throw new Error(r.url + " " + a.status); await c.put(r, a); }));
};
self.addEventListener("install", e => e.waitUntil(Promise.all([fill(SITE, SITE_FILES), fill(PY, PY_FILES)])));
self.addEventListener("activate", e => e.waitUntil((async () => { for (const n of await caches.keys()) if (n.startsWith("sign-") && n !== SITE && n !== PY) await caches.delete(n); await self.clients.claim(); })()));
self.addEventListener("fetch", e => {
  if (e.request.method !== "GET" || new URL(e.request.url).origin !== self.location.origin) return;
  e.respondWith((async () => { for (const n of [SITE, PY]) { const r = await (await caches.open(n)).match(e.request, {ignoreSearch: true}); if (r) return r; } return fetch(e.request); })());
});
