// books/check_version.py から呼ぶ。標準入力の JSON [[名前, ソース], …] を、設計者の処理系で走らせ、1 つにつき 1 行の JSON を返す。
//   node check_version.mjs <処理系の javascript の置き場> <alpha|alpha1|alpha2> [--read]     --read は読む所までで、走らせない
import fs from "fs";
import path from "path";
import { pathToFileURL } from "url";
const [dir, version] = process.argv.slice(2), only = process.argv.includes("--read");
const at = f => import(pathToFileURL(path.join(path.resolve(dir), f)).href);
// 並びは countersign の見せ方([1 2 3])に合わせる
const list = (v, show) => "[" + v.map(show).join(" ") + "]";
async function alpha() {
  const { compile } = await at("compile.js"), { evaluate, newRuntimeEnv, isUnit, observe } = await at("interpreter.js");
  const show = v => isUnit(v) ? "!_" : Array.isArray(v) ? list(v, show) : typeof v === "string" ? v : typeof v === "object" ? JSON.stringify(v, (k, x) => typeof x === "bigint" ? String(x) : x) : String(v);
  return (src, r) => {
    const { nodes, diagnostics } = compile(src);
    r.notes = diagnostics.filter(d => d.level !== "information").map(d => d.message);
    if (only) return;
    const env = newRuntimeEnv(null); let last;
    for (const n of nodes) last = observe(evaluate(n, env));
    r.value = show(last);
  };
}
async function later() {
  const { interpret, showValue } = await at("interpret.js"), { resolve } = await at("resolve.js");
  return (src, r) => {
    if (only) { resolve(src); return; }
    const a = interpret(src).values; r.value = showValue(a[a.length - 1].value);
  };
}
const go = await (version === "alpha" ? alpha() : later());
for (const [name, src] of JSON.parse(fs.readFileSync(0, "utf8"))) {
  const r = { name };
  try { go(src, r); } catch (e) { r.error = String(e.message); }
  console.log(JSON.stringify(r));
}
