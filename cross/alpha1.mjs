// 設計者の alpha1 本体の答え(--strict の正解役)。 stdin: {"k","src"} の JSON 行 / stdout: {"k","a":[種類, 綴り]}。 引数: 仕様のリポジトリ
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { resolve } from "node:path";
const I = await import(pathToFileURL(resolve(process.argv[2], "alpha1/javascript/interpret.js")));
for (const l of readFileSync(0, "utf8").split("\n")) {
  if (!l) continue;
  const d = JSON.parse(l); let a;
  try {
    const r = I.interpret(d.src);
    a = r.errors && r.errors.length ? ["断り", String(r.errors[0].message || r.errors[0].name || JSON.stringify(r.errors[0])).slice(0, 160)]
      : ["値", r.values && r.values.length ? I.showValue(r.values[r.values.length - 1].value) : "!_"];
  } catch (e) { a = ["断り", String(e.message || e).slice(0, 160).replace(/\n/g, " ")]; }
  console.log(JSON.stringify({ k: d.k, a }));
}
