// books/check_alpha.py から呼ぶ。標準入力の JSON [[名前, ソース], …] を、設計者の alpha の処理系で走らせ、1 つにつき 1 行の JSON を返す。
//   node check_alpha.mjs <alpha/javascript> [--compile]     --compile は読む所(Pass 1〜3)まで
import fs from "fs";
import path from "path";
import { pathToFileURL } from "url";
const at = f => import(pathToFileURL(path.join(path.resolve(process.argv[2]), f)).href);
const { compile } = await at("compile.js"), { evaluate, newRuntimeEnv, isUnit, observe } = await at("interpreter.js");
const only = process.argv.includes("--compile");
// 並びは countersign の見せ方([1 2 3])に合わせる
const show = v => isUnit(v) ? "!_" : Array.isArray(v) ? "[" + v.map(show).join(" ") + "]" : typeof v === "string" ? v : typeof v === "object" ? JSON.stringify(v, (k, x) => typeof x === "bigint" ? String(x) : x) : String(v);
for (const [name, src] of JSON.parse(fs.readFileSync(0, "utf8"))) {
  const r = { name };
  try {
    const { nodes, diagnostics } = compile(src);
    r.notes = diagnostics.filter(d => d.level !== "information").map(d => d.message);
    if (!only) { const env = newRuntimeEnv(null); let last; for (const n of nodes) last = observe(evaluate(n, env)); r.value = show(last); }
  } catch (e) { r.error = String(e.message); }
  console.log(JSON.stringify(r));
}
