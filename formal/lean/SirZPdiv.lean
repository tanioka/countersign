import SirZP
import Std.Tactic.BVDecide
/-! 既定の形の div のテンプレートと、その正しさ(`sirzp_gen.py --write` が今の sign_asm.py の出力から作る。手で直さない) -/

namespace SirZP
open SirZT

-- BEGIN GENERATED
def tpl_div_val_val : Array J := #[
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 2),
  J.i (I.sdiv 0 9 10),
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_val_val_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.val y) : Spec AOp.div K.val K.val K.may x fx y fy (runJ tpl_div_val_val 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_val_val, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_val_val_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.val y) (hd : (runJ tpl_div_val_val 80 s).pc = DONE) :
    decode ((runJ tpl_div_val_val 80 s).r 0) = arithD AOp.div (decK K.val x fx) (decK K.val y fy) :=
  spec_int_may AOp.div (by decide) K.val K.val x fx y fy _ pl pr (tpl_div_val_val_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_val_may : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 3),
  J.i (I.mov 0 9),
  J.i (I.b 6),
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 2),
  J.i (I.sdiv 0 9 10),
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_val_may_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.may y) : Spec AOp.div K.val K.may K.may x fx y fy (runJ tpl_div_val_may 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_val_may, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_val_may_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.may y) (hd : (runJ tpl_div_val_may 80 s).pc = DONE) :
    decode ((runJ tpl_div_val_may 80 s).r 0) = arithD AOp.div (decK K.val x fx) (decK K.may y fy) :=
  spec_int_may AOp.div (by decide) K.val K.may x fx y fy _ pl pr (tpl_div_val_may_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_val_w1 : Array J := #[
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 2),
  J.i (I.sdiv 0 9 10),
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_val_w1_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.w1 y) : Spec AOp.div K.val K.w1 K.may x fx y fy (runJ tpl_div_val_w1 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_val_w1, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_val_w1_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.w1 y) (hd : (runJ tpl_div_val_w1 80 s).pc = DONE) :
    decode ((runJ tpl_div_val_w1 80 s).r 0) = arithD AOp.div (decK K.val x fx) (decK K.w1 y fy) :=
  spec_int_may AOp.div (by decide) K.val K.w1 x fx y fy _ pl pr (tpl_div_val_w1_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_val_pair : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 4),
  J.cbnz 17 3,
  J.i (I.mov 0 9),
  J.i (I.b 6),
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 2),
  J.i (I.sdiv 0 9 10),
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_val_pair_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.pair y) : Spec AOp.div K.val K.pair K.may x fx y fy (runJ tpl_div_val_pair 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_val_pair, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_val_pair_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.pair y) (hd : (runJ tpl_div_val_pair 80 s).pc = DONE) :
    decode ((runJ tpl_div_val_pair 80 s).r 0) = arithD AOp.div (decK K.val x fx) (decK K.pair y fy) :=
  spec_int_may AOp.div (by decide) K.val K.pair x fx y fy _ pl pr (tpl_div_val_pair_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_may_val : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 10),
  J.mov0 17,
  J.i (I.b 7),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 2),
  J.i (I.sdiv 0 9 10),
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_may_val_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.val y) : Spec AOp.div K.may K.val K.pair x fx y fy (runJ tpl_div_may_val 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_may_val, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_may_val_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.val y) (hd : (runJ tpl_div_may_val 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_may_val 80 s).r 0) ((runJ tpl_div_may_val 80 s).r 17) = arithD AOp.div (decK K.may x fx) (decK K.val y fy) :=
  spec_int AOp.div (by decide) K.may K.val x fx y fy _ pl pr (tpl_div_may_val_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_may_may : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 10),
  J.mov0 17,
  J.i (I.b 12),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 9),
  J.mov0 17,
  J.i (I.b 7),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 2),
  J.i (I.sdiv 0 9 10),
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_may_may_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.may y) : Spec AOp.div K.may K.may K.pair x fx y fy (runJ tpl_div_may_may 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_may_may, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_may_may_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.may y) (hd : (runJ tpl_div_may_may 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_may_may 80 s).r 0) ((runJ tpl_div_may_may 80 s).r 17) = arithD AOp.div (decK K.may x fx) (decK K.may y fy) :=
  spec_int AOp.div (by decide) K.may K.may x fx y fy _ pl pr (tpl_div_may_may_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_may_w1 : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 10),
  J.mov1 17,
  J.i (I.b 7),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 2),
  J.i (I.sdiv 0 9 10),
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_may_w1_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.w1 y) : Spec AOp.div K.may K.w1 K.pair x fx y fy (runJ tpl_div_may_w1 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_may_w1, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_may_w1_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.w1 y) (hd : (runJ tpl_div_may_w1 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_may_w1 80 s).r 0) ((runJ tpl_div_may_w1 80 s).r 17) = arithD AOp.div (decK K.may x fx) (decK K.w1 y fy) :=
  spec_int AOp.div (by decide) K.may K.w1 x fx y fy _ pl pr (tpl_div_may_w1_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_may_pair : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 3),
  J.i (I.mov 0 10),
  J.i (I.b 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 17 4,
  J.i (I.mov 0 9),
  J.mov0 17,
  J.i (I.b 7),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 2),
  J.i (I.sdiv 0 9 10),
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_may_pair_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.pair y) : Spec AOp.div K.may K.pair K.pair x fx y fy (runJ tpl_div_may_pair 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_may_pair, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_may_pair_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.pair y) (hd : (runJ tpl_div_may_pair 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_may_pair 80 s).r 0) ((runJ tpl_div_may_pair 80 s).r 17) = arithD AOp.div (decK K.may x fx) (decK K.pair y fy) :=
  spec_int AOp.div (by decide) K.may K.pair x fx y fy _ pl pr (tpl_div_may_pair_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_w1_val : Array J := #[
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 15),
  J.cmn1 10,
  J.i (I.bc Cond.ne 9),
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 6),
  J.i I.adrpI,
  J.mov1 14,
  J.strF14,
  J.i (I.mov 0 13),
  J.i (I.b 5),
  J.i (I.sdiv 0 9 10),
  J.i (I.movz 13),
  J.i (I.cmpR 0 13),
  J.csetEq 17,
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_w1_val_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.val y) : Spec AOp.div K.w1 K.val K.pair x fx y fy (runJ tpl_div_w1_val 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_w1_val, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_w1_val_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.val y) (hd : (runJ tpl_div_w1_val 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_w1_val 80 s).r 0) ((runJ tpl_div_w1_val 80 s).r 17) = arithD AOp.div (decK K.w1 x fx) (decK K.val y fy) :=
  spec_int AOp.div (by decide) K.w1 K.val x fx y fy _ pl pr (tpl_div_w1_val_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_w1_may : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 9),
  J.mov1 17,
  J.i (I.b 20),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 15),
  J.cmn1 10,
  J.i (I.bc Cond.ne 9),
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 6),
  J.i I.adrpI,
  J.mov1 14,
  J.strF14,
  J.i (I.mov 0 13),
  J.i (I.b 5),
  J.i (I.sdiv 0 9 10),
  J.i (I.movz 13),
  J.i (I.cmpR 0 13),
  J.csetEq 17,
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_w1_may_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.may y) : Spec AOp.div K.w1 K.may K.pair x fx y fy (runJ tpl_div_w1_may 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_w1_may, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_w1_may_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.may y) (hd : (runJ tpl_div_w1_may 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_w1_may 80 s).r 0) ((runJ tpl_div_w1_may 80 s).r 17) = arithD AOp.div (decK K.w1 x fx) (decK K.may y fy) :=
  spec_int AOp.div (by decide) K.w1 K.may x fx y fy _ pl pr (tpl_div_w1_may_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_w1_w1 : Array J := #[
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 15),
  J.cmn1 10,
  J.i (I.bc Cond.ne 9),
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 6),
  J.i I.adrpI,
  J.mov1 14,
  J.strF14,
  J.i (I.mov 0 13),
  J.i (I.b 5),
  J.i (I.sdiv 0 9 10),
  J.i (I.movz 13),
  J.i (I.cmpR 0 13),
  J.csetEq 17,
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_w1_w1_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.w1 y) : Spec AOp.div K.w1 K.w1 K.pair x fx y fy (runJ tpl_div_w1_w1 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_w1_w1, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_w1_w1_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.w1 y) (hd : (runJ tpl_div_w1_w1 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_w1_w1 80 s).r 0) ((runJ tpl_div_w1_w1 80 s).r 17) = arithD AOp.div (decK K.w1 x fx) (decK K.w1 y fy) :=
  spec_int AOp.div (by decide) K.w1 K.w1 x fx y fy _ pl pr (tpl_div_w1_w1_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_w1_pair : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 17 4,
  J.i (I.mov 0 9),
  J.mov1 17,
  J.i (I.b 20),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 15),
  J.cmn1 10,
  J.i (I.bc Cond.ne 9),
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 6),
  J.i I.adrpI,
  J.mov1 14,
  J.strF14,
  J.i (I.mov 0 13),
  J.i (I.b 5),
  J.i (I.sdiv 0 9 10),
  J.i (I.movz 13),
  J.i (I.cmpR 0 13),
  J.csetEq 17,
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_w1_pair_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.pair y) : Spec AOp.div K.w1 K.pair K.pair x fx y fy (runJ tpl_div_w1_pair 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_w1_pair, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_w1_pair_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.pair y) (hd : (runJ tpl_div_w1_pair 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_w1_pair 80 s).r 0) ((runJ tpl_div_w1_pair 80 s).r 17) = arithD AOp.div (decK K.w1 x fx) (decK K.pair y fy) :=
  spec_int AOp.div (by decide) K.w1 K.pair x fx y fy _ pl pr (tpl_div_w1_pair_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_pair_val : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 16 4,
  J.i (I.mov 0 10),
  J.mov0 17,
  J.i (I.b 20),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 15),
  J.cmn1 10,
  J.i (I.bc Cond.ne 9),
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 6),
  J.i I.adrpI,
  J.mov1 14,
  J.strF14,
  J.i (I.mov 0 13),
  J.i (I.b 5),
  J.i (I.sdiv 0 9 10),
  J.i (I.movz 13),
  J.i (I.cmpR 0 13),
  J.csetEq 17,
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_pair_val_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.val y) : Spec AOp.div K.pair K.val K.pair x fx y fy (runJ tpl_div_pair_val 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_pair_val, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_pair_val_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.val y) (hd : (runJ tpl_div_pair_val 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_pair_val 80 s).r 0) ((runJ tpl_div_pair_val 80 s).r 17) = arithD AOp.div (decK K.pair x fx) (decK K.val y fy) :=
  spec_int AOp.div (by decide) K.pair K.val x fx y fy _ pl pr (tpl_div_pair_val_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_pair_may : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 16 4,
  J.i (I.mov 0 10),
  J.mov0 17,
  J.i (I.b 25),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 9),
  J.i (I.mov 17 16),
  J.i (I.b 20),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 15),
  J.cmn1 10,
  J.i (I.bc Cond.ne 9),
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 6),
  J.i I.adrpI,
  J.mov1 14,
  J.strF14,
  J.i (I.mov 0 13),
  J.i (I.b 5),
  J.i (I.sdiv 0 9 10),
  J.i (I.movz 13),
  J.i (I.cmpR 0 13),
  J.csetEq 17,
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_pair_may_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.may y) : Spec AOp.div K.pair K.may K.pair x fx y fy (runJ tpl_div_pair_may 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_pair_may, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_pair_may_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.may y) (hd : (runJ tpl_div_pair_may 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_pair_may 80 s).r 0) ((runJ tpl_div_pair_may 80 s).r 17) = arithD AOp.div (decK K.pair x fx) (decK K.may y fy) :=
  spec_int AOp.div (by decide) K.pair K.may x fx y fy _ pl pr (tpl_div_pair_may_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_pair_w1 : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 16 4,
  J.i (I.mov 0 10),
  J.mov1 17,
  J.i (I.b 20),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 15),
  J.cmn1 10,
  J.i (I.bc Cond.ne 9),
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 6),
  J.i I.adrpI,
  J.mov1 14,
  J.strF14,
  J.i (I.mov 0 13),
  J.i (I.b 5),
  J.i (I.sdiv 0 9 10),
  J.i (I.movz 13),
  J.i (I.cmpR 0 13),
  J.csetEq 17,
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_pair_w1_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.w1 y) : Spec AOp.div K.pair K.w1 K.pair x fx y fy (runJ tpl_div_pair_w1 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_pair_w1, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_pair_w1_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.w1 y) (hd : (runJ tpl_div_pair_w1 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_pair_w1 80 s).r 0) ((runJ tpl_div_pair_w1 80 s).r 17) = arithD AOp.div (decK K.pair x fx) (decK K.w1 y fy) :=
  spec_int AOp.div (by decide) K.pair K.w1 x fx y fy _ pl pr (tpl_div_pair_w1_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_div_pair_pair : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 4),
  J.cbnz 16 3,
  J.i (I.mov 0 10),
  J.i (I.b 26),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 17 4,
  J.i (I.mov 0 9),
  J.i (I.mov 17 16),
  J.i (I.b 20),
  J.mov0 17,
  J.i (I.cmpI 10 0),
  J.i (I.bc Cond.ne 3),
  J.i (I.movz 0),
  J.i (I.b 15),
  J.cmn1 10,
  J.i (I.bc Cond.ne 9),
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 6),
  J.i I.adrpI,
  J.mov1 14,
  J.strF14,
  J.i (I.mov 0 13),
  J.i (I.b 5),
  J.i (I.sdiv 0 9 10),
  J.i (I.movz 13),
  J.i (I.cmpR 0 13),
  J.csetEq 17,
  J.done]

set_option maxHeartbeats 4000000 in
theorem tpl_div_pair_pair_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.pair y) : Spec AOp.div K.pair K.pair K.pair x fx y fy (runJ tpl_div_pair_pair 80 s) := by
  rw [st_pc0 s hs]
  simp [tpl_div_pair_pair, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_div_pair_pair_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.pair y) (hd : (runJ tpl_div_pair_pair 80 s).pc = DONE) :
    decodeP ((runJ tpl_div_pair_pair 80 s).r 0) ((runJ tpl_div_pair_pair 80 s).r 17) = arithD AOp.div (decK K.pair x fx) (decK K.pair y fy) :=
  spec_int AOp.div (by decide) K.pair K.pair x fx y fy _ pl pr (tpl_div_pair_pair_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd
-- END GENERATED

end SirZP
