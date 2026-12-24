// alpha1(設計者のリポジトリの alpha1/)の値の段の試験が走らせる全部のソースと答えを、JSON 行で書き出す。
// 使い方(peggy が要る: 初回だけ  cd <Sign のリポジトリ>/alpha1/javascript && npm install):
//   node tools/alpha1_dump.mjs <Sign のリポジトリ> alpha1_cases.jsonl
// 試験の合否は見ない。signet-ring/tools/alpha1_cmp.py と同じやり方(interpret.test.js の run の戻る所に書き出しを差す)。
import { readFileSync, writeFileSync, existsSync, unlinkSync } from "node:fs";
import { spawnSync } from "node:child_process";
import path from "node:path";
import { pathToFileURL } from "node:url";
const repo = path.resolve(process.argv[2]), out = path.resolve(process.argv[3] || "alpha1_cases.jsonl");
const js = path.join(repo, "alpha1", "javascript");
let src = readFileSync(path.join(js, "test", "interpret.test.js"), "utf8").replace(/\r\n/g, "\n");     // Windows の git は改行を CRLF にする(autocrlf)。差し込み位置の探しは LF で書いてある
src = src.replace('from "../interpret.js"', `from "${pathToFileURL(path.join(js, "interpret.js")).href}"`);
src = src.replace('from "../resolve.js"', `from "${pathToFileURL(path.join(js, "resolve.js")).href}"`);
src = src.replace('import { readFileSync } from "node:fs";', 'import { readFileSync, appendFileSync } from "node:fs";');
const old = "\tseen.push(r);\n\treturn r;";
if (!src.includes(old)) { console.error("interpret.test.js の run の形が変わった"); process.exit(1); }
src = src.replace(old, "\tseen.push(r);\n\ttry { appendFileSync(" + JSON.stringify(out + ".raw") + ", JSON.stringify({ src: [...(std ? STD : []), ...[].concat(lines)].join(\"\\n\"), last: r.values.length ? showValue(r.values[r.values.length - 1].value) : null, limited: !!(workLimit || nestLimit) }) + \"\\n\"); } catch (e) {}\n\treturn r;");
if (existsSync(out + ".raw")) unlinkSync(out + ".raw");
const tmp = path.join(js, "test", "_dump.mjs"); writeFileSync(tmp, src);
const r = spawnSync(process.execPath, ["--stack-size=8000", tmp], { cwd: path.join(js, "test"), encoding: "utf8", maxBuffer: 1 << 28 });
unlinkSync(tmp);
if (!existsSync(out + ".raw")) {      // 試験が書き出す前に止まった: 理由を見せる
  console.error("試験の実行が書き出す前に止まりました(終了コード " + r.status + ")。node の出力:");
  console.error(((r.stderr || "") + (r.error ? String(r.error) : "")).slice(0, 3000) || "(出力なし)");
  process.exit(1);
}
const seen = new Map();
for (const l of readFileSync(out + ".raw", "utf8").split("\n")) { if (!l) continue; const d = JSON.parse(l); if (d.last === null) continue; const k = JSON.stringify([d.src, d.limited]); if (!seen.has(k)) seen.set(k, d); }
writeFileSync(out, [...seen.values()].map(d => JSON.stringify(d)).join("\n") + "\n");
console.log(seen.size + " 本を " + out + " に書いた");
