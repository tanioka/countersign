#!/usr/bin/env python3
"""CI の Python の試験の行列を JSON で出す。遅い試験(約 1 分以上)は 1 本ずつ、残りは BUNDLES 個の束にまとめる。
job ごとの準備(checkout・Python・lld の用意で 20〜25 秒)が、短い試験の所要時間の半分以上を占めていたため。
新しい試験は自動で束に入る。遅い試験の目安は直近の実行の所要時間(秒)。"""
import glob, json
SLOW = ["test_asm_real.py", "test_pure_float.py", "test_pure_char.py", "test_laws.py", "test_sir.py", "test_scratch.py", "test_asm_dev.py", "test_asm_par.py", "test_par_intmin.py", "test_asm_spec.py", "test_spec_compile.py", "test_slots.py", "test_rest_flow.py", "test_id_keepall.py", "test_range_check.py", "test_range_flow.py", "test_slot_items.py",
        "test_widths.py", "test_rest_slots.py", "test_std_print.py", "test_choose.py"]
BUNDLES = 4
names = sorted(glob.glob("test_*.py"))
slow = [n for n in SLOW if n in names]
rest = [n for n in names if n not in slow]
out = [{"name": n, "tests": n} for n in slow]
for i in range(BUNDLES):
    ts = rest[i::BUNDLES]
    if ts: out.append({"name": "束 %d(%d 本)" % (i + 1, len(ts)), "tests": " ".join(ts)})
assert sorted(sum((o["tests"].split() for o in out), [])) == names
print(json.dumps(out, ensure_ascii=False))
