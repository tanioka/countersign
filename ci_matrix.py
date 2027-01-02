#!/usr/bin/env python3
"""CI の試験の行列を JSON で出す。使い方: ci_matrix.py [unit|dt]
- unit: test_*.py。遅い試験は、分けられる物は引数で分け、1 本で長い物は 1 つの job に置く。残りは重さの見込みが揃うように束ねる(束の中は ci_unit.sh が並べて走らせる)。
- dt: tests/cases*.txt。casesP1 は 3 つに分け、小さい組は束ねる(ci_dt.sh が、分けた 1 つも、幾つかの組も受ける)。
重さは、直近の実行の所要時間(秒)のおよその値で、束の釣り合いにだけ使う。新しい試験は自動で束に入る。全部の試験がちょうど 1 度ずつ入ることを、最後に確かめる。"""
import glob, json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
PARTS = {"test_rest_flow.py": [["例", "表"], ["走"], ["断"]], "test_rest_slots.py": [["例"], ["断", "止", "名"], ["表"]],
         "test_slots.py": [["例", "乱数"], ["論理", "混ざる", "名前", "選ぶ"], ["表", "余る", "空演算", "既定値"]]}
ALONE = ["test_rest_flow.py:例,表", "test_rest_flow.py:走", "test_rest_flow.py:断", "test_asm_par.py", "test_id_keepall.py", "test_asm_real.py"]      # 中で並べて走る物(rest_flow・id_keepall)と、1 本で長い物
W = {"test_rest_slots.py": 727, "test_mixed_values.py": 90, "test_write_order.py": 125, "test_struct_show.py": 45, "test_blocks_native.py": 80, "test_slots.py": 337, "test_pure_float.py": 285, "test_std_print.py": 278, "test_asm_spec.py": 266, "test_slot_items.py": 238, "test_refusal_where.py": 260, "test_one_cell.py": 159, "test_memory.py": 144,
     "test_pi_kit.py": 141, "test_range_check.py": 127, "test_range_flow.py": 110, "test_choose.py": 114, "test_branch_decided.py": 116, "test_rest_row.py": 104, "test_asm_dev.py": 103, "test_dense.py": 90, "test_sections.py": 112, "test_widths.py": 78, "test_struct_rows.py": 76,
     "test_def_row.py": 74, "test_float_run.py": 70, "test_sentinel.py": 69, "test_laws.py": 64, "test_sir.py": 63, "test_higher_order.py": 59, "test_named_box.py": 58, "test_div_magic.py": 53, "test_thread.py": 80, "test_align.py": 5, "test_grow_front.py": 20, "test_copies.py": 60, "test_copies_lean.py": 130, "test_thread_lean.py": 90, "test_early_lean.py": 15, "test_div_range.py": 45, "test_ovf_jump.py": 65, "test_cmp_both.py": 50, "test_mul32.py": 55, "test_early.py": 50, "test_map_fn.py": 53,
     "test_asm_net.py": 51, "test_samples_compile.py": 50, "test_strict_fast.py": 49, "test_div_pow2.py": 47, "test_struct_use.py": 43, "test_text_arith.py": 45, "test_text_map.py": 95, "test_map_void.py": 50, "test_retry_same.py": 60, "test_cons_loop.py": 110, "test_flow_items.py": 41, "test_dead_frame.py": 39, "test_books_compile.py": 38}
UNIT_BUNDLES, UNIT_JOBS = 6, 3
DT_SPLIT = {"casesP1": 3}
DT_ALONE = ["casesP2", "cases79"]
DT_W = {"cases81": 73, "cases74": 66, "cases116": 64, "cases113": 43, "cases46": 41, "cases2": 36, "cases99": 32, "cases118": 30, "cases117": 28, "cases102": 27, "cases97": 22, "cases120": 22, "cases91": 20}
DT_BUNDLES = 4

def pack(items, weight, k):
    """重い順に、いちばん軽い束へ入れる"""
    bs = [[0, i, []] for i in range(k)]
    for x in sorted(items, key=lambda x: (-weight(x), x)):
        b = min(bs); b[0] += weight(x); b[2].append(x)
    return [b[2] for b in bs if b[2]]

def unit():
    names = sorted(os.path.basename(p) for p in glob.glob(os.path.join(HERE, "test_*.py"))); items = []
    for n in names:
        if n not in PARTS: items.append(n); continue
        src = open(os.path.join(HERE, n), encoding="utf-8").read(); m = re.search(r"^    what = .* or \[(.*?)\]", src, re.M)      # 分けた引数を合わせると、引数なしで走る分とちょうど同じか(試験に項が足された時に落とさない)
        assert m and sorted(re.findall(r'"(.*?)"', m[1])) == sorted(sum(PARTS[n], [])), "%s の項と PARTS が合いません" % n
        items += ["%s:%s" % (n, ",".join(p)) for p in PARTS[n]]
    alone = [x for x in ALONE if x in items]; rest = [x for x in items if x not in alone]
    w = lambda x: W.get(x.split(":")[0], 12) / len(PARTS.get(x.split(":")[0], [0]))
    out = [{"name": x, "tests": x, "jobs": 1} for x in alone] + [{"name": "束 %d(%d 本)" % (i + 1, len(b)), "tests": " ".join(b), "jobs": UNIT_JOBS} for i, b in enumerate(pack(rest, w, UNIT_BUNDLES))]
    assert sorted(sum((o["tests"].split() for o in out), [])) == sorted(items); return out

def dt():
    names = sorted(os.path.basename(p)[:-4] for p in glob.glob(os.path.join(HERE, "tests", "cases*.txt")))
    alone = ["%s:%d/%d" % (n, i + 1, k) for n, k in DT_SPLIT.items() if n in names for i in range(k)] + [n for n in DT_ALONE if n in names]
    rest = [n for n in names if n not in DT_SPLIT and n not in DT_ALONE]
    out = [{"name": x, "cases": x} for x in alone] + [{"name": "束 %d(%d 組)" % (i + 1, len(b)), "cases": " ".join(b)} for i, b in enumerate(pack(rest, lambda x: DT_W.get(x, 8), DT_BUNDLES))]
    got = sum((o["cases"].split() for o in out), [])
    assert sorted({x.split(":")[0] for x in got}) == names and len(got) == len(set(got)) == len(names) + sum(k - 1 for n, k in DT_SPLIT.items() if n in names); return out

if __name__ == "__main__": print(json.dumps(dt() if sys.argv[1:] == ["dt"] else unit(), ensure_ascii=False))
