// 設計者の実装 experimental/core0.2 の答え(alpha1 が「まだ」と言う形の手がかり。正解役ではない)。入出力は alpha1.mjs と同じ。 引数: core0.2 を tsc --noCheck で組んだ場所
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { resolve } from "node:path";
const { evaluateProgram, printValue } = await import(pathToFileURL(resolve(process.argv[2], "dist/src/evaluate.js")));
for (const l of readFileSync(0, "utf8").split("\n")) {
  if (!l) continue;
  const d = JSON.parse(l); let a;
  try {
    const r = evaluateProgram(d.src + "\n"), v = r.values.length ? r.values[r.values.length - 1] : undefined;
    a = v === undefined ? ["値", "!_"] : v.notYet !== undefined ? ["断り", String(v.notYet).slice(0, 160)] : ["値", printValue(v.value)];
  } catch (e) { a = ["断り", String(e.message || e).slice(0, 160).replace(/\n/g, " ")]; }
  console.log(JSON.stringify({ k: d.k, a }));
}
