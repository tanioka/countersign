import SirZP
import Std.Tactic.BVDecide
/-! 既定の形の mul のテンプレートと、その正しさ(`sirzp_gen.py --write` が今の sign_asm.py の出力から作る。手で直さない) -/

namespace SirZP
open SirZT

-- BEGIN GENERATED
def tpl_mul_val_val : Array J := #[
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 8,
  J.subI1 12 9,
  J.cbz 12 6,
  J.subI1 12 10,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 16,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 19]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_val_val_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.val y) : Spec AOp.mul K.val K.val K.pair x fx y fy (runJ tpl_mul_val_val 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_val_val, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_val_val_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.val y) (hd : (runJ tpl_mul_val_val 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_val_val 80 s).r 0) ((runJ tpl_mul_val_val 80 s).r 17) = arithD AOp.mul (decK K.val x fx) (decK K.val y fy) :=
  spec_int AOp.mul K.val K.val x fx y fy _ pl pr (tpl_mul_val_val_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_val_may : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 9),
  J.mov0 17,
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 8,
  J.subI1 12 9,
  J.cbz 12 6,
  J.subI1 12 10,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 16,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 19]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_val_may_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.may y) : Spec AOp.mul K.val K.may K.pair x fx y fy (runJ tpl_mul_val_may 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_val_may, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_val_may_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.may y) (hd : (runJ tpl_mul_val_may 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_val_may 80 s).r 0) ((runJ tpl_mul_val_may 80 s).r 17) = arithD AOp.mul (decK K.val x fx) (decK K.may y fy) :=
  spec_int AOp.mul K.val K.may x fx y fy _ pl pr (tpl_mul_val_may_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_val_w1 : Array J := #[
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 6,
  J.subI1 12 10,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 14,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 17]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_val_w1_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.w1 y) : Spec AOp.mul K.val K.w1 K.pair x fx y fy (runJ tpl_mul_val_w1 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_val_w1, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_val_w1_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.w1 y) (hd : (runJ tpl_mul_val_w1 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_val_w1 80 s).r 0) ((runJ tpl_mul_val_w1 80 s).r 17) = arithD AOp.mul (decK K.val x fx) (decK K.w1 y fy) :=
  spec_int AOp.mul K.val K.w1 x fx y fy _ pl pr (tpl_mul_val_w1_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_val_pair : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 17 4,
  J.i (I.mov 0 9),
  J.mov0 17,
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 6,
  J.subI1 12 10,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 14,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 17]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_val_pair_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.pair y) : Spec AOp.mul K.val K.pair K.pair x fx y fy (runJ tpl_mul_val_pair 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_val_pair, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_val_pair_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.val x) (pr : pre K.pair y) (hd : (runJ tpl_mul_val_pair 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_val_pair 80 s).r 0) ((runJ tpl_mul_val_pair 80 s).r 17) = arithD AOp.mul (decK K.val x fx) (decK K.pair y fy) :=
  spec_int AOp.mul K.val K.pair x fx y fy _ pl pr (tpl_mul_val_pair_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_may_val : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 10),
  J.mov0 17,
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 8,
  J.subI1 12 9,
  J.cbz 12 6,
  J.subI1 12 10,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 16,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 19]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_may_val_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.val y) : Spec AOp.mul K.may K.val K.pair x fx y fy (runJ tpl_mul_may_val 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_may_val, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_may_val_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.val y) (hd : (runJ tpl_mul_may_val 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_may_val 80 s).r 0) ((runJ tpl_mul_may_val 80 s).r 17) = arithD AOp.mul (decK K.may x fx) (decK K.val y fy) :=
  spec_int AOp.mul K.may K.val x fx y fy _ pl pr (tpl_mul_may_val_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_may_may : Array J := #[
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
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 8,
  J.subI1 12 9,
  J.cbz 12 6,
  J.subI1 12 10,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 16,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 19]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_may_may_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.may y) : Spec AOp.mul K.may K.may K.pair x fx y fy (runJ tpl_mul_may_may 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_may_may, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_may_may_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.may y) (hd : (runJ tpl_mul_may_may 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_may_may 80 s).r 0) ((runJ tpl_mul_may_may 80 s).r 17) = arithD AOp.mul (decK K.may x fx) (decK K.may y fy) :=
  spec_int AOp.mul K.may K.may x fx y fy _ pl pr (tpl_mul_may_may_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_may_w1 : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 10),
  J.mov1 17,
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 6,
  J.subI1 12 10,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 14,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 17]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_may_w1_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.w1 y) : Spec AOp.mul K.may K.w1 K.pair x fx y fy (runJ tpl_mul_may_w1 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_may_w1, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_may_w1_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.w1 y) (hd : (runJ tpl_mul_may_w1 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_may_w1 80 s).r 0) ((runJ tpl_mul_may_w1 80 s).r 17) = arithD AOp.mul (decK K.may x fx) (decK K.w1 y fy) :=
  spec_int AOp.mul K.may K.w1 x fx y fy _ pl pr (tpl_mul_may_w1_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_may_pair : Array J := #[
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
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 6,
  J.subI1 12 10,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 14,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 17]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_may_pair_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.pair y) : Spec AOp.mul K.may K.pair K.pair x fx y fy (runJ tpl_mul_may_pair 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_may_pair, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_may_pair_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.may x) (pr : pre K.pair y) (hd : (runJ tpl_mul_may_pair 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_may_pair 80 s).r 0) ((runJ tpl_mul_may_pair 80 s).r 17) = arithD AOp.mul (decK K.may x fx) (decK K.pair y fy) :=
  spec_int AOp.mul K.may K.pair x fx y fy _ pl pr (tpl_mul_may_pair_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_w1_val : Array J := #[
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 6,
  J.subI1 12 9,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 14,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 17]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_w1_val_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.val y) : Spec AOp.mul K.w1 K.val K.pair x fx y fy (runJ tpl_mul_w1_val 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_w1_val, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_w1_val_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.val y) (hd : (runJ tpl_mul_w1_val 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_w1_val 80 s).r 0) ((runJ tpl_mul_w1_val 80 s).r 17) = arithD AOp.mul (decK K.w1 x fx) (decK K.val y fy) :=
  spec_int AOp.mul K.w1 K.val x fx y fy _ pl pr (tpl_mul_w1_val_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_w1_may : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 9),
  J.mov1 17,
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 6,
  J.subI1 12 9,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 14,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 17]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_w1_may_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.may y) : Spec AOp.mul K.w1 K.may K.pair x fx y fy (runJ tpl_mul_w1_may 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_w1_may, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_w1_may_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.may y) (hd : (runJ tpl_mul_w1_may 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_w1_may 80 s).r 0) ((runJ tpl_mul_w1_may 80 s).r 17) = arithD AOp.mul (decK K.w1 x fx) (decK K.may y fy) :=
  spec_int AOp.mul K.w1 K.may x fx y fy _ pl pr (tpl_mul_w1_may_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_w1_w1 : Array J := #[
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 12,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 15]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_w1_w1_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.w1 y) : Spec AOp.mul K.w1 K.w1 K.pair x fx y fy (runJ tpl_mul_w1_w1 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_w1_w1, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_w1_w1_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.w1 y) (hd : (runJ tpl_mul_w1_w1 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_w1_w1 80 s).r 0) ((runJ tpl_mul_w1_w1 80 s).r 17) = arithD AOp.mul (decK K.w1 x fx) (decK K.w1 y fy) :=
  spec_int AOp.mul K.w1 K.w1 x fx y fy _ pl pr (tpl_mul_w1_w1_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_w1_pair : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 17 4,
  J.i (I.mov 0 9),
  J.mov1 17,
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 12,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 15]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_w1_pair_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.pair y) : Spec AOp.mul K.w1 K.pair K.pair x fx y fy (runJ tpl_mul_w1_pair 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_w1_pair, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_w1_pair_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.w1 x) (pr : pre K.pair y) (hd : (runJ tpl_mul_w1_pair 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_w1_pair 80 s).r 0) ((runJ tpl_mul_w1_pair 80 s).r 17) = arithD AOp.mul (decK K.w1 x fx) (decK K.pair y fy) :=
  spec_int AOp.mul K.w1 K.pair x fx y fy _ pl pr (tpl_mul_w1_pair_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_pair_val : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 16 4,
  J.i (I.mov 0 10),
  J.mov0 17,
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 6,
  J.subI1 12 9,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 14,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 17]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_pair_val_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.val y) : Spec AOp.mul K.pair K.val K.pair x fx y fy (runJ tpl_mul_pair_val 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_pair_val, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_pair_val_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.val y) (hd : (runJ tpl_mul_pair_val 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_pair_val 80 s).r 0) ((runJ tpl_mul_pair_val 80 s).r 17) = arithD AOp.mul (decK K.pair x fx) (decK K.val y fy) :=
  spec_int AOp.mul K.pair K.val x fx y fy _ pl pr (tpl_mul_pair_val_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_pair_may : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 16 4,
  J.i (I.mov 0 10),
  J.mov0 17,
  J.i (I.b 12),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 4),
  J.i (I.mov 0 9),
  J.i (I.mov 17 16),
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 6,
  J.subI1 12 9,
  J.cbz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 14,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 17]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_pair_may_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.may y) : Spec AOp.mul K.pair K.may K.pair x fx y fy (runJ tpl_mul_pair_may 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_pair_may, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_pair_may_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.may y) (hd : (runJ tpl_mul_pair_may 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_pair_may 80 s).r 0) ((runJ tpl_mul_pair_may 80 s).r 17) = arithD AOp.mul (decK K.pair x fx) (decK K.may y fy) :=
  spec_int AOp.mul K.pair K.may x fx y fy _ pl pr (tpl_mul_pair_may_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_pair_w1 : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 16 4,
  J.i (I.mov 0 10),
  J.mov1 17,
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 12,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 15]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_pair_w1_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.w1 y) : Spec AOp.mul K.pair K.w1 K.pair x fx y fy (runJ tpl_mul_pair_w1 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_pair_w1, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_pair_w1_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.w1 y) (hd : (runJ tpl_mul_pair_w1 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_pair_w1 80 s).r 0) ((runJ tpl_mul_pair_w1 80 s).r 17) = arithD AOp.mul (decK K.pair x fx) (decK K.w1 y fy) :=
  spec_int AOp.mul K.pair K.w1 x fx y fy _ pl pr (tpl_mul_pair_w1_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd

def tpl_mul_pair_pair : Array J := #[
  J.i (I.movz 13),
  J.i (I.cmpR 9 13),
  J.i (I.bc Cond.ne 4),
  J.cbnz 16 3,
  J.i (I.mov 0 10),
  J.i (I.b 13),
  J.i (I.cmpR 10 13),
  J.i (I.bc Cond.ne 5),
  J.cbnz 17 4,
  J.i (I.mov 0 9),
  J.i (I.mov 17 16),
  J.i (I.b 7),
  J.i (I.mul 11 9 10),
  J.i (I.smulh 12 9 10),
  J.i (I.cmpAsr 12 11 63),
  J.i (I.ccmpEq 11),
  J.i (I.bc Cond.vs 3),
  J.i (I.mov 0 11),
  J.done,
  J.i (I.smulh 12 9 10),
  J.addI1 12 12,
  J.cbnz 12 4,
  J.i (I.movz 13),
  J.subR 12 11 13,
  J.cbz 12 7,
  J.i I.adrpI,
  J.mov1 13,
  J.i I.strF,
  J.mov0 17,
  J.i (I.movz 0),
  J.back 12,
  J.mov1 17,
  J.i (I.movz 0),
  J.back 15]

set_option maxHeartbeats 4000000 in
theorem tpl_mul_pair_pair_ok (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.pair y) : Spec AOp.mul K.pair K.pair K.pair x fx y fy (runJ tpl_mul_pair_pair 80 s) := by
  rw [st_pc0 s hs]
  have hF := smulh_eq_iff x y
  have hx1 : x = 1 → x * y = y := by intro e; rw [e]; exact BitVec.one_mul y
  have hy1 : y = 1 → x * y = x := by intro e; rw [e]; exact BitVec.mul_one x
  simp [tpl_mul_pair_pair, stepJ, step, St.set, St.flagsSub, Cond.holds, h9, h10, h16, h17, cmpV_zero, DONE, TRAP, runJ_eq, runJ_zero, runJ_ite,
    pc_ite, r_ite, Spec, present, pre, okA, valA, encOk, sdivW, immW_zero, sub_sdiv_mul, srem_eq_niche, ite_eq_dist] at pl pr ⊢
  generalize smulh x y = h at *
  generalize x * y = p at *
  generalize x.smulOverflow y = ov at *
  unfold NICHE at *; bv_decide

/-- 合流点に着けば、答えの読みは Int の仕様の答え -/
theorem tpl_mul_pair_pair_int (s : St) (hs : s.pc = 0) (x fx y fy : W) (h9 : s.r 9 = x) (h16 : s.r 16 = fx) (h10 : s.r 10 = y) (h17 : s.r 17 = fy)
    (pl : pre K.pair x) (pr : pre K.pair y) (hd : (runJ tpl_mul_pair_pair 80 s).pc = DONE) :
    decodeP ((runJ tpl_mul_pair_pair 80 s).r 0) ((runJ tpl_mul_pair_pair 80 s).r 17) = arithD AOp.mul (decK K.pair x fx) (decK K.pair y fy) :=
  spec_int AOp.mul K.pair K.pair x fx y fy _ pl pr (tpl_mul_pair_pair_ok s hs x fx y fy h9 h16 h10 h17 pl pr) hd
-- END GENERATED

end SirZP
