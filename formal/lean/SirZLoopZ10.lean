import SirZLoopY
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (自己呼びの一般化 4): 末尾呼びの引数が `x - 2`(SirZLoopZ10)

`g x = if x ≤ 1 then 0 else g ((x - 2) + g (x - 1))`。条件 `x ≤ 1` の外なので `x ≥ 2`、末尾呼びの引数 `x - 2 ≥ 0`
(負にならない)。手書きは値の理論(`asR10`・`sub2_val`・`asR10_val`・`LΦ_val10`・`LDom_val10`)だけで、尺度は
`x` が 2 ずつ減るので燃料との対応を `z.toNat ≤ n` にした。FR・qbase・qcall・qbk・組み立ては `gen_fr.py` が生成する。
-/
namespace SirZBody

theorem enc_lit2 : (2#64 : SirZT.W) = encode (some (2:Int)) := by simp [encode]

def c10 : Cn := Cn.val (SirZT.E.cmp .le (SirZT.E.var 0) (SirZT.E.lit 1))

def sub2 : SirZT.E := SirZT.E.op .sub (SirZT.E.var 0) (SirZT.E.lit 2)

theorem sub2_val (z : Int) (h1 : 2 ≤ z) (h2 : z ≤ 1000) : sem2 Φr (envOf [some z]) sub2 = some (z - 2) := by
  have hM := M_big
  have e1 : clamp (z - 2) = some (z - 2) := by simp [clamp]; omega
  have e2 : clamp (2 : Int) = some 2 := by simp [clamp]; omega
  have e0 : clamp z = some z := by simp [clamp]; omega
  simp [sub2, sem2, envOf, arith, arithInt, e0, e2, e1]

def asR10 : SirZT.E := SirZT.E.op .add sub2 (SirZT.E.call1 0 sub1)

theorem asR10_val (z : Int) (h1 : 2 ≤ z) (h2 : z ≤ 1000) : sem2 Φr (envOf [some z]) asR10 = some (z - 2) := by
  have hM := M_big
  have e3 : clamp (z - 2 + 0) = some (z - 2) := by simp [clamp]; omega
  have hs := sub1_val z (by omega) h2
  have hs2 := sub2_val z h1 h2
  simp only [asR10, sem2, hs, hs2, callSem, List.all_cons, List.all_nil, Option.isSome_some, Bool.and_self, if_true, Φr,
    show 0 ≤ z - 1 by omega, arith, arithInt, e3]

theorem c10_true (z : Int) (h : z ≤ 1) (h2 : -1000 ≤ z) : ctruth (envOf [some z]) c10 = true := by
  have hM := M_big
  have e : clamp (1 : Int) = some 1 := by simp [clamp]; omega
  simp [c10, ctruth, sem, envOf, cmpSem, e, CmpOp.holds, h]

theorem c10_false (z : Int) (h : 2 ≤ z) (h1 : z ≤ 1000) : ctruth (envOf [some z]) c10 = false := by
  have hM := M_big
  have e : clamp (1 : Int) = some 1 := by simp [clamp]; omega
  simp [c10, ctruth, sem, envOf, cmpSem, e, CmpOp.holds]; omega

theorem LΦ_val10_le : ∀ n (z : Int), 0 ≤ z → z ≤ 1000 → z.toNat ≤ n → LΦ Φr c10 vR [asR10] (n + 1) (envOf [some z]) = some 0 := by
  intro n
  induction n with
  | zero =>
    intro z h0 h1 hz
    have := M_big
    simp [LΦ, c10_true z (by omega) (by omega), vR, sem2, clamp]; omega
  | succ n ih =>
    intro z h0 h1 hz
    by_cases hz1 : z ≤ 1
    · have := M_big
      simp [LΦ, c10_true z hz1 (by omega), vR, sem2, clamp]; omega
    · have hz2 : 2 ≤ z := by omega
      have ih' := ih (z - 2) (by omega) (by omega) (by omega)
      rw [LΦ, if_neg (by rw [c10_false z hz2 h1]; simp)]
      simp only [List.map_cons, List.map_nil, asR10_val z hz2 h1, callSem, List.all_cons, List.all_nil, Option.isSome_some, Bool.and_self, if_true]
      exact ih'

theorem LΦ_val10 : ∀ n (z : Int), 0 ≤ z → z ≤ 1000 → z.toNat = n → LΦ Φr c10 vR [asR10] (n + 1) (envOf [some z]) = some 0 :=
  fun n z h0 h1 hz => LΦ_val10_le n z h0 h1 (by omega)

theorem LDom_val10_le (z0 : Int) : ∀ n (z : Int), 0 ≤ z → z ≤ z0 → z0 ≤ 1000 → z.toNat ≤ n →
    LDom Φr (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z0.toNat else False)
      c10 vR [asR10] (n + 1) (envOf [some z]) := by
  intro n
  induction n with
  | zero =>
    intro z h0 h1 h2 hz
    refine ⟨fun _ => by simp [vR, Term], fun h => ?_⟩
    have := c10_true z (by omega) (by omega)
    simp [this] at h
  | succ n ih =>
    intro z h0 h1 h2 hz
    by_cases hz1 : z ≤ 1
    · refine ⟨fun _ => by simp [vR, Term], fun h => ?_⟩
      have := c10_true z hz1 (by omega)
      simp [this] at h
    · have hz2 : 2 ≤ z := by omega
      refine ⟨fun h => ?_, fun _ => ⟨?_, fun _ => ?_⟩⟩
      · have := c10_false z hz2 (by omega)
        rw [this] at h; cases h
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        simp only [asR10, sub2, sub1, Term]
        refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fun _ => ?_⟩
        have hs1 : sem2 Φr (envOf [some z]) (SirZT.E.op .sub (SirZT.E.var 0) (SirZT.E.lit 1)) = some (z - 1) := sub1_val z (by omega) (by omega)
        rw [hs1]
        simp only [if_true]
        refine ⟨⟨z - 1, rfl, by omega, by omega⟩, ?_⟩
        show (z - 1).toNat < z0.toNat
        omega
      · simp only [List.map_cons, List.map_nil]
        rw [asR10_val z hz2 (by omega)]
        exact ih (z - 2) (by omega) (by omega) h2 (by omega)

theorem LDom_val10 (z0 : Int) : ∀ n (z : Int), 0 ≤ z → z ≤ z0 → z0 ≤ 1000 → z.toNat = n →
    LDom Φr (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z0.toNat else False)
      c10 vR [asR10] (n + 1) (envOf [some z]) :=
  fun n z h0 h1 h2 hz => LDom_val10_le z0 n z h0 h1 h2 (by omega)

-- BEGIN FR (formal/lean/gen_fr.py が `def itemsR10` から生成する。手で直さない)
def FR10 : Nat → Int → St → Prop
  | 2, x, c => (0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)))
  | 3, x, c => (0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)))
  | 4, x, c => (0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))))
  | 5, x, c => (0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide ((x) = ((1:Int))) ∧ c.n = decide ((x - 1) < 0) ∧ c.v = false)
  | 6, x, c => (0 ≤ x ∧ x ≤ 1 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide ((x) = ((1:Int))) ∧ c.n = decide ((x - 1) < 0) ∧ c.v = false)
  | 7, x, c => (0 ≤ x ∧ x ≤ 1 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide ((x) = ((1:Int))) ∧ c.n = decide ((x - 1) < 0) ∧ c.v = false)
  | 8, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 9, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 10, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 11, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((2:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 12, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((2:Int))) ∧ c.z = decide ((x - 2) = 0) ∧ c.n = false ∧ c.v = false)
  | 13, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((2:Int))) ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 14, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((2:Int))) ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 15, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((2:Int))) ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 16, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((2:Int))) ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 17, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((2:Int))) ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 18, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((2:Int))) ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 19, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 20, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 21, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = true ∧ c.v = false)
  | 22, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = true ∧ c.v = false)
  | 23, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = true ∧ c.v = false)
  | 24, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = true ∧ c.v = false)
  | 25, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false ∧ c.n = true ∧ c.v = false)
  | 26, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false ∧ c.n = true ∧ c.v = false)
  | 27, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 28, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 29, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 30, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))))
  | 31, x, c => False
  | 32, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))))
  | 33, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 10 = encode (some ((0:Int))))
  | 34, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))))
  | 35, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE)
  | 36, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 37, x, c => False
  | 38, x, c => False
  | 39, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 40, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 41, x, c => False
  | 42, x, c => False
  | 43, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 44, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 2) = 0) ∧ c.n = false ∧ c.v = false)
  | 45, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 46, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 47, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 48, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 49, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 50, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 2)) ∧ c.n = decide ((-1 * x + 2) < 0) ∧ c.v = false)
  | 51, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 52, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 53, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 54, x, c => (2 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x - 2)) ∧ c.m 1 = encode (some (x - 2)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 2)) ∧ c.r 9 = encode (some (x - 2)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 55, x, c => False
  | 56, x, c => True
  | _, _, _ => True

theorem qs10_2 (c : St) (x : Int) (hk : c.pc = 2) (h : FR10 2 x c) : ∃ x', FR10 (step (I.ldr 9 0) c).pc x' (step (I.ldr 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 0) c).pc = 3 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_3 (c : St) (x : Int) (hk : c.pc = 3) (h : FR10 3 x c) : ∃ x', FR10 (step (I.movi 10 (1)) c).pc x' (step (I.movi 10 (1)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 10 (1)) c).pc = 4 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_4 (c : St) (x : Int) (hk : c.pc = 4) (h : FR10 4 x c) : ∃ x', FR10 (step (I.cmpR 9 10) c).pc x' (step (I.cmpR 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 10) c).pc = 5 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_5 (c : St) (x : Int) (hk : c.pc = 5) (h : FR10 5 x c) : ∃ x', FR10 (step (I.bc Cond.gt 3) c).pc x' (step (I.bc Cond.gt 3) c) := by
  simp only [FR10] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  by_cases hc : Cond.gt.holds c = true
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7] at hca
    have e : (step (I.bc Cond.gt 3) c).pc = 8 := by simp [step, hc, hk]; try omega
    rw [e]
    simp only [FR10]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7] at hca
    have e : (step (I.bc Cond.gt 3) c).pc = 6 := by simp [step, hc, hk]
    rw [e]
    simp only [FR10]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_6 (c : St) (x : Int) (hk : c.pc = 6) (h : FR10 6 x c) : ∃ x', FR10 (step (I.movi 0 (0)) c).pc x' (step (I.movi 0 (0)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 0 (0)) c).pc = 7 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_7 (c : St) (x : Int) (hk : c.pc = 7) (h : FR10 7 x c) : ∃ x', FR10 (step (I.b 49) c).pc x' (step (I.b 49) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.b 49) c).pc = 56 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10]

theorem qs10_8 (c : St) (x : Int) (hk : c.pc = 8) (h : FR10 8 x c) : ∃ x', FR10 (step (I.ldr 0 0) c).pc x' (step (I.ldr 0 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 0 0) c).pc = 9 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_9 (c : St) (x : Int) (hk : c.pc = 9) (h : FR10 9 x c) : ∃ x', FR10 (step (I.mov 9 0) c).pc x' (step (I.mov 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 9 0) c).pc = 10 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_10 (c : St) (x : Int) (hk : c.pc = 10) (h : FR10 10 x c) : ∃ x', FR10 (step (I.movi 10 (2)) c).pc x' (step (I.movi 10 (2)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 10 (2)) c).pc = 11 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_11 (c : St) (x : Int) (hk : c.pc = 11) (h : FR10 11 x c) : ∃ x', FR10 (step (I.subs 9 9 10) c).pc x' (step (I.subs 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.subs 9 9 10) c).pc = 12 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_12 (c : St) (x : Int) (hk : c.pc = 12) (h : FR10 12 x c) : ∃ x', FR10 (step (I.ccmpVc 9) c).pc x' (step (I.ccmpVc 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ccmpVc 9) c).pc = 13 := by simp only [step]; split <;> simp [St.flagsSub, hk]
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_13 (c : St) (x : Int) (hk : c.pc = 13) (h : FR10 13 x c) : ∃ x', FR10 (step (I.bvsC) c).pc x' (step (I.bvsC) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.bvsC) c).pc = 14 := by simp only [FR10] at h; obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; simp [step, hk, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_14 (c : St) (x : Int) (hk : c.pc = 14) (h : FR10 14 x c) : ∃ x', FR10 (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 0 9) c).pc = 15 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_15 (c : St) (x : Int) (hk : c.pc = 15) (h : FR10 15 x c) : ∃ x', FR10 (step (I.str 0 1) c).pc x' (step (I.str 0 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 1) c).pc = 16 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_16 (c : St) (x : Int) (hk : c.pc = 16) (h : FR10 16 x c) : ∃ x', FR10 (step (I.ldr 0 0) c).pc x' (step (I.ldr 0 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 0 0) c).pc = 17 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_17 (c : St) (x : Int) (hk : c.pc = 17) (h : FR10 17 x c) : ∃ x', FR10 (step (I.mov 9 0) c).pc x' (step (I.mov 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 9 0) c).pc = 18 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_18 (c : St) (x : Int) (hk : c.pc = 18) (h : FR10 18 x c) : ∃ x', FR10 (step (I.movi 10 (1)) c).pc x' (step (I.movi 10 (1)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 10 (1)) c).pc = 19 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_19 (c : St) (x : Int) (hk : c.pc = 19) (h : FR10 19 x c) : ∃ x', FR10 (step (I.subs 9 9 10) c).pc x' (step (I.subs 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.subs 9 9 10) c).pc = 20 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_20 (c : St) (x : Int) (hk : c.pc = 20) (h : FR10 20 x c) : ∃ x', FR10 (step (I.ccmpVc 9) c).pc x' (step (I.ccmpVc 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ccmpVc 9) c).pc = 21 := by simp only [step]; split <;> simp [St.flagsSub, hk]
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_21 (c : St) (x : Int) (hk : c.pc = 21) (h : FR10 21 x c) : ∃ x', FR10 (step (I.bvsC) c).pc x' (step (I.bvsC) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.bvsC) c).pc = 22 := by simp only [FR10] at h; obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; simp [step, hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_22 (c : St) (x : Int) (hk : c.pc = 22) (h : FR10 22 x c) : ∃ x', FR10 (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 0 9) c).pc = 23 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_23 (c : St) (x : Int) (hk : c.pc = 23) (h : FR10 23 x c) : ∃ x', FR10 (step (I.str 0 2) c).pc x' (step (I.str 0 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 2) c).pc = 24 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_24 (c : St) (x : Int) (hk : c.pc = 24) (h : FR10 24 x c) : ∃ x', FR10 (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 25 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_25 (c : St) (x : Int) (hk : c.pc = 25) (h : FR10 25 x c) : ∃ x', FR10 (step (I.ldr 9 2) c).pc x' (step (I.ldr 9 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 2) c).pc = 26 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_26 (c : St) (x : Int) (hk : c.pc = 26) (h : FR10 26 x c) : ∃ x', FR10 (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 27 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_27 (c : St) (x : Int) (hk : c.pc = 27) (h : FR10 27 x c) : ∃ x', FR10 (step (I.bc Cond.eq 4) c).pc x' (step (I.bc Cond.eq 4) c) := by
  simp only [FR10] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.eq.holds c = true
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.eq 4) c).pc = 28 := by simp [step, hc, hk]
    rw [e]
    simp only [FR10]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_28 (c : St) (x : Int) (hk : c.pc = 28) (h : FR10 28 x c) : ∃ x', FR10 (step (I.ldr 0 2) c).pc x' (step (I.ldr 0 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 0 2) c).pc = 29 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_30 (c : St) (x : Int) (hk : c.pc = 30) (h : FR10 30 x c) : ∃ x', FR10 (step (I.b 2) c).pc x' (step (I.b 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.b 2) c).pc = 32 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_31 (c : St) (x : Int) (hk : c.pc = 31) (h : FR10 31 x c) : ∃ x', FR10 (step (I.movz 0) c).pc x' (step (I.movz 0) c) := by
  have h' : False := by simpa [FR10] using h
  exact h'.elim

theorem qs10_32 (c : St) (x : Int) (hk : c.pc = 32) (h : FR10 32 x c) : ∃ x', FR10 (step (I.mov 10 0) c).pc x' (step (I.mov 10 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 10 0) c).pc = 33 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_33 (c : St) (x : Int) (hk : c.pc = 33) (h : FR10 33 x c) : ∃ x', FR10 (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 34 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_34 (c : St) (x : Int) (hk : c.pc = 34) (h : FR10 34 x c) : ∃ x', FR10 (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 35 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_35 (c : St) (x : Int) (hk : c.pc = 35) (h : FR10 35 x c) : ∃ x', FR10 (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 36 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_36 (c : St) (x : Int) (hk : c.pc = 36) (h : FR10 36 x c) : ∃ x', FR10 (step (I.bc Cond.ne 3) c).pc x' (step (I.bc Cond.ne 3) c) := by
  simp only [FR10] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.ne.holds c = true
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.ne 3) c).pc = 39 := by simp [step, hc, hk]; try omega
    rw [e]
    simp only [FR10]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega

theorem qs10_37 (c : St) (x : Int) (hk : c.pc = 37) (h : FR10 37 x c) : ∃ x', FR10 (step (I.mov 0 10) c).pc x' (step (I.mov 0 10) c) := by
  have h' : False := by simpa [FR10] using h
  exact h'.elim

theorem qs10_38 (c : St) (x : Int) (hk : c.pc = 38) (h : FR10 38 x c) : ∃ x', FR10 (step (I.b 9) c).pc x' (step (I.b 9) c) := by
  have h' : False := by simpa [FR10] using h
  exact h'.elim

theorem qs10_39 (c : St) (x : Int) (hk : c.pc = 39) (h : FR10 39 x c) : ∃ x', FR10 (step (I.cmpR 10 13) c).pc x' (step (I.cmpR 10 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 10 13) c).pc = 40 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_40 (c : St) (x : Int) (hk : c.pc = 40) (h : FR10 40 x c) : ∃ x', FR10 (step (I.bc Cond.ne 3) c).pc x' (step (I.bc Cond.ne 3) c) := by
  simp only [FR10] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.ne.holds c = true
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.ne 3) c).pc = 43 := by simp [step, hc, hk]; try omega
    rw [e]
    simp only [FR10]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega

theorem qs10_41 (c : St) (x : Int) (hk : c.pc = 41) (h : FR10 41 x c) : ∃ x', FR10 (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  have h' : False := by simpa [FR10] using h
  exact h'.elim

theorem qs10_42 (c : St) (x : Int) (hk : c.pc = 42) (h : FR10 42 x c) : ∃ x', FR10 (step (I.b 5) c).pc x' (step (I.b 5) c) := by
  have h' : False := by simpa [FR10] using h
  exact h'.elim

theorem qs10_43 (c : St) (x : Int) (hk : c.pc = 43) (h : FR10 43 x c) : ∃ x', FR10 (step (I.adds 9 9 10) c).pc x' (step (I.adds 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.adds 9 9 10) c).pc = 44 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_44 (c : St) (x : Int) (hk : c.pc = 44) (h : FR10 44 x c) : ∃ x', FR10 (step (I.ccmpVc 9) c).pc x' (step (I.ccmpVc 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ccmpVc 9) c).pc = 45 := by simp only [step]; split <;> simp [St.flagsSub, hk]
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_45 (c : St) (x : Int) (hk : c.pc = 45) (h : FR10 45 x c) : ∃ x', FR10 (step (I.bvsC) c).pc x' (step (I.bvsC) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.bvsC) c).pc = 46 := by simp only [FR10] at h; obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h; simp [step, hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_46 (c : St) (x : Int) (hk : c.pc = 46) (h : FR10 46 x c) : ∃ x', FR10 (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 0 9) c).pc = 47 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_47 (c : St) (x : Int) (hk : c.pc = 47) (h : FR10 47 x c) : ∃ x', FR10 (step (I.str 0 1) c).pc x' (step (I.str 0 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 1) c).pc = 48 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_48 (c : St) (x : Int) (hk : c.pc = 48) (h : FR10 48 x c) : ∃ x', FR10 (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 49 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_49 (c : St) (x : Int) (hk : c.pc = 49) (h : FR10 49 x c) : ∃ x', FR10 (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 50 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_50 (c : St) (x : Int) (hk : c.pc = 50) (h : FR10 50 x c) : ∃ x', FR10 (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 51 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_51 (c : St) (x : Int) (hk : c.pc = 51) (h : FR10 51 x c) : ∃ x', FR10 (step (I.bc Cond.eq 4) c).pc x' (step (I.bc Cond.eq 4) c) := by
  simp only [FR10] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.eq.holds c = true
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.eq 4) c).pc = 52 := by simp [step, hc, hk]
    rw [e]
    simp only [FR10]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_52 (c : St) (x : Int) (hk : c.pc = 52) (h : FR10 52 x c) : ∃ x', FR10 (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 53 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_53 (c : St) (x : Int) (hk : c.pc = 53) (h : FR10 53 x c) : ∃ x', FR10 (step (I.str 9 0) c).pc x' (step (I.str 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 9 0) c).pc = 54 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR10] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, enc_lit2, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))); try (split <;> first | omega | simp_all))

theorem qs10_55 (c : St) (x : Int) (hk : c.pc = 55) (h : FR10 55 x c) : ∃ x', FR10 (step (I.movz 0) c).pc x' (step (I.movz 0) c) := by
  have h' : False := by simpa [FR10] using h
  exact h'.elim
-- END FR

def bodyR10 : Array I2 := loopCode novR0 tgtR c10 vR [asR10] (0 + 1 + 1)
def P2R10 : Array I2 := fcodeG 1 bodyR10
def QR10 (c : St) : Prop := ∃ x, FR10 c.pc x c
-- BEGIN SC1 (gen_fr.py が selfcall.tpl から生成する。手で直さない)
theorem bodyR_size10 : bodyR10.size = 54 := by decide +kernel
theorem P2R_size10 : P2R10.size = 58 := by decide +kernel
def blOKR10 : Bool := (List.range P2R10.size).all (fun p => match P2R10[p]? with
  | some (.bl t) => decide (t = -(p : Int) ∧ p = 29)
  | _ => true)
theorem blOKR_t10 : blOKR10 = true := by decide +kernel
def bkOKR10 : Bool := (List.range P2R10.size).all (fun p => match P2R10[p]? with
  | some (.bk t) => decide (p = 54 ∧ t = 52)
  | _ => true)
theorem bkOKR_t10 : bkOKR10 = true := by decide +kernel
theorem P2R_idx10 {p : Nat} {i : I2} (h : P2R10[p]? = some i) : p < P2R10.size := (Array.getElem?_eq_some_iff.mp h).1
theorem bl_at10 {p : Nat} {t : Int} (h : P2R10[p]? = some (I2.bl t)) : p = 29 := by
-- END SC1
  have := (List.all_eq_true.mp blOKR_t10) p (List.mem_range.mpr (P2R_idx10 h))
  rw [h] at this; simp at this; exact this.2

-- BEGIN QB (gen_fr.py が生成する。手で直さない)
theorem qbase10 (c : St) (x : I) (hge : 2 ≤ c.pc) (hlt : c.pc < 56) (hP : P2R10[c.pc]? = some (I2.base x)) (hQ : QR10 c) : QR10 (step x c) := by
  obtain ⟨x0, h⟩ := hQ
  have hd : c.pc = 2 ∨ c.pc = 3 ∨ c.pc = 4 ∨ c.pc = 5 ∨ c.pc = 6 ∨ c.pc = 7 ∨ c.pc = 8 ∨ c.pc = 9 ∨ c.pc = 10 ∨ c.pc = 11 ∨ c.pc = 12 ∨ c.pc = 13 ∨ c.pc = 14 ∨ c.pc = 15 ∨ c.pc = 16 ∨ c.pc = 17 ∨ c.pc = 18 ∨ c.pc = 19 ∨ c.pc = 20 ∨ c.pc = 21 ∨ c.pc = 22 ∨ c.pc = 23 ∨ c.pc = 24 ∨ c.pc = 25 ∨ c.pc = 26 ∨ c.pc = 27 ∨ c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 32 ∨ c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 35 ∨ c.pc = 36 ∨ c.pc = 37 ∨ c.pc = 38 ∨ c.pc = 39 ∨ c.pc = 40 ∨ c.pc = 41 ∨ c.pc = 42 ∨ c.pc = 43 ∨ c.pc = 44 ∨ c.pc = 45 ∨ c.pc = 46 ∨ c.pc = 47 ∨ c.pc = 48 ∨ c.pc = 49 ∨ c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52 ∨ c.pc = 53 ∨ c.pc = 54 ∨ c.pc = 55 := by omega
  rcases hd with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · rw [hk] at hP h; have e : P2R10[2]? = some (I2.base (I.ldr 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_2 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[3]? = some (I2.base (I.movi 10 (1))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_3 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[4]? = some (I2.base (I.cmpR 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_4 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[5]? = some (I2.base (I.bc Cond.gt 3)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_5 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[6]? = some (I2.base (I.movi 0 (0))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_6 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[7]? = some (I2.base (I.b 49)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_7 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[8]? = some (I2.base (I.ldr 0 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_8 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[9]? = some (I2.base (I.mov 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_9 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[10]? = some (I2.base (I.movi 10 (2))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_10 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[11]? = some (I2.base (I.subs 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_11 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[12]? = some (I2.base (I.ccmpVc 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_12 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[13]? = some (I2.base (I.bvsC)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_13 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[14]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_14 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[15]? = some (I2.base (I.str 0 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_15 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[16]? = some (I2.base (I.ldr 0 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_16 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[17]? = some (I2.base (I.mov 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_17 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[18]? = some (I2.base (I.movi 10 (1))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_18 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[19]? = some (I2.base (I.subs 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_19 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[20]? = some (I2.base (I.ccmpVc 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_20 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[21]? = some (I2.base (I.bvsC)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_21 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[22]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_22 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[23]? = some (I2.base (I.str 0 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_23 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[24]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_24 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[25]? = some (I2.base (I.ldr 9 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_25 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[26]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_26 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[27]? = some (I2.base (I.bc Cond.eq 4)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_27 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[28]? = some (I2.base (I.ldr 0 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_28 c x0 hk h
  · exfalso; rw [hk] at hP; have e : P2R10[29]? = some (I2.bl (-29)) := by decide +kernel
    rw [e] at hP; cases hP
  · rw [hk] at hP h; have e : P2R10[30]? = some (I2.base (I.b 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_30 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[31]? = some (I2.base (I.movz 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_31 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[32]? = some (I2.base (I.mov 10 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_32 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[33]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_33 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[34]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_34 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[35]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_35 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[36]? = some (I2.base (I.bc Cond.ne 3)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_36 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[37]? = some (I2.base (I.mov 0 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_37 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[38]? = some (I2.base (I.b 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_38 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[39]? = some (I2.base (I.cmpR 10 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_39 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[40]? = some (I2.base (I.bc Cond.ne 3)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_40 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[41]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_41 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[42]? = some (I2.base (I.b 5)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_42 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[43]? = some (I2.base (I.adds 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_43 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[44]? = some (I2.base (I.ccmpVc 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_44 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[45]? = some (I2.base (I.bvsC)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_45 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[46]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_46 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[47]? = some (I2.base (I.str 0 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_47 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[48]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_48 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[49]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_49 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[50]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_50 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[51]? = some (I2.base (I.bc Cond.eq 4)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_51 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[52]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_52 c x0 hk h
  · rw [hk] at hP h; have e : P2R10[53]? = some (I2.base (I.str 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_53 c x0 hk h
  · exfalso; rw [hk] at hP; have e : P2R10[54]? = some (I2.bk 52) := by decide +kernel
    rw [e] at hP; cases hP
  · rw [hk] at hP h; have e : P2R10[55]? = some (I2.base (I.movz 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs10_55 c x0 hk h
-- END QB
-- BEGIN QC (gen_fr.py が生成する。手で直さない)
theorem qcall10 (c c'' : St) (hpc : c.pc = 29) (hQ : QR10 c) (h1 : c''.pc = c.pc + 1) (hr : c''.r 0 = encode (some 0)) (hm : c''.m = c.m) : QR10 c'' := by
  obtain ⟨x, h⟩ := hQ
  rw [hpc] at h
  simp only [FR10] at h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨x, ?_⟩
  rw [h1, hpc]
  simp only [FR10]
  exact ⟨a0, a1, by rw [hm]; exact a2, by rw [hm]; exact a3, by rw [hm]; exact a4, hr⟩

theorem qbk10 (c : St) (t : Nat) (hpc : c.pc = 54) (ht : t = 52) (hQ : QR10 c) : QR10 { c with pc := c.pc - t } := by
  obtain ⟨x, h⟩ := hQ
  rw [hpc] at h
  simp only [FR10] at h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨x - 2, ?_⟩
  have e : c.pc - t = 2 := by omega
  show FR10 (c.pc - t) (x - 2) _
  rw [e]
  simp only [FR10]
  exact ⟨by omega, by omega, a2⟩
-- END QC
-- BEGIN SC2A (gen_fr.py が selfcall.tpl から生成する。手で直さない)
def eR10 : Nat := 2 + bodyR10.size
theorem fn_deepR10 (z : Int) (hz0 : 0 ≤ z) (hz1 : z ≤ 1000) (s : St) (hs : s.pc = 0) (hr : s.r 0 = encode (some z)) :
    ∃ s' m, PathS P2R10 (StopLen (0 + 1 + [asR10].length + (loopCode novR0 tgtR c10 vR [asR10] (0 + 1 + [asR10].length)).size) s.stk.length) m s s' ∧
      s'.pc = s.lr ∧ s'.r 0 = encode (some 0) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  have hM := M_big
  have := selftail_rec_ok_deep novR0 Φr (fun f vs _ => by
      cases vs with
      | nil => intro w h; simp [Φr] at h
      | cons a t => cases t with
        | cons _ _ => intro w h; simp [Φr] at h
        | nil => cases a with
          | none => intro w h; simp [Φr] at h
          | some y => intro w h; simp only [Φr] at h; split at h <;> simp at h <;> subst h <;> omega)
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR P2R10 0
    (fun _ _ => False) 
    c10 vR [asR10] (by simp [c10, SirZT.Cn.lits, SirZT.E.lits]; omega) (by simp [c10, Cn.maxVar, SirZT.E.maxVar])
    (by simp [vR, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asR10, sub1, sub2, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    0 rfl rfl (fun k x h => by simpa [P2R10, bodyR10] using h)
    (fun n f vs s0 hf hpc hl ha hr hreg hns hdm => hdm.elim)
    (fun vs => match vs with | [some w] => w.toNat | _ => 0) (fun vs => ∃ w, vs = [some w] ∧ 0 ≤ w ∧ w ≤ 1000)
    (fun vs => (match vs with | [some w] => w.toNat | _ => 0) + 1)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        exact LDom_val10 w w.toNat w h0 (Int.le_refl _) h1 rfl)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        simp only [Φr, if_pos h0]
        exact (LΦ_val10 w.toNat w h0 h1 rfl).symm)
  obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := this [some z] s hs rfl (by intro w hw; simp at hw; subst hw; exact ⟨z, rfl⟩)
    (by intro w hw; simp at hw; subst hw; intro y hy; cases hy; omega)
    (by intro j hj; simp at hj; subst hj; simpa using hr) ⟨z, rfl, hz0, hz1⟩
  exact ⟨s', m, hp, h1, by simpa [Φr, hz0] using h2, h3, h4, h5⟩

theorem hG_R10 : ∀ k x, bodyR10[k]? = some x → P2R10[2 + k]? = some x := by
  intro k x h
  have hk : k < bodyR10.size := Classical.byContradiction fun hh => by
    rw [Array.getElem?_eq_none (by omega)] at h; cases h
  have := fG_body 1 bodyR10 k hk
  have e : 1 + 1 + k = 2 + k := by omega
  rw [e] at this
  show (fcodeG 1 bodyR10)[2 + k]? = some x
  rw [this]
  rw [Array.getElem?_eq_getElem hk] at h
  simpa using h


def GoodR10 (c : St) : Prop := (c.lr = 30 ∨ c.lr = 58) ∧ (∀ fr ∈ c.stk, fr.2 = 30 ∨ fr.2 = 58)

def okIR10 (k : Nat) : I2 → Bool
  | .bl _ => decide (k + 1 = 30) || decide (k + 1 = 58)
  | _ => true

theorem good_stepR10 (i : I2) (k : Nat) (h : okIR10 k i = true) (c : St) (hc : GoodR10 c) (hk : c.pc = k) : GoodR10 (step2 i c) := by
  obtain ⟨h1, h2⟩ := hc
  cases i with
  | base x => have hl := step_ls x c; exact ⟨by show (step x c).lr = 30 ∨ (step x c).lr = 58; rw [hl.1]; exact h1, by show ∀ fr ∈ (step x c).stk, fr.2 = 30 ∨ fr.2 = 58; rw [hl.2]; exact h2⟩
  | enter =>
    refine ⟨by simpa [step2] using h1, ?_⟩
    intro fr hfr
    simp only [step2, List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · exact h1
    · exact h2 fr hfr
  | leave =>
    cases hs : c.stk with
    | nil =>
      have e : step2 I2.leave c = { c with pc := c.pc + 1 } := by simp [step2, hs]
      rw [e]
      exact ⟨h1, fun fr hfr => absurd hfr (by simp [hs])⟩
    | cons fr rest =>
      have hf := h2 fr (by rw [hs]; simp)
      have e : step2 I2.leave c = { c with pc := c.pc + 1, m := fr.1, lr := fr.2, stk := rest } := by
        obtain ⟨m0, l0⟩ := fr; simp [step2, hs]
      rw [e]
      exact ⟨hf, fun x hx => h2 x (by rw [hs]; exact List.mem_cons_of_mem _ hx)⟩
  | bl t =>
    simp [okIR10] at h
    exact ⟨by simp [step2]; omega, by simpa [step2] using h2⟩
  | ret => exact ⟨by simpa [step2] using h1, by simpa [step2] using h2⟩
  | bk t => exact ⟨h1, h2⟩
  | jmp t => exact ⟨h1, h2⟩
  | alloca => exact ⟨h1, h2⟩
  | sto a j => exact ⟨h1, h2⟩
  | ldo d j => exact ⟨h1, h2⟩

def allOKR10 : Bool := (List.range P2R10.size).all (fun k => match P2R10[k]? with | some i => okIR10 k i | none => false)
theorem allOKR_t10 : allOKR10 = true := by decide +kernel
/-- 枠の積みの不変条件: 空なら関数の後ろ(`pc ≥ 57`)で、`pc = 57` なら `lr = 58`。空でなければ一番下の枠の戻り先は 58 -/
def Good2R10 (c : St) : Prop :=
  GoodR10 c ∧ (c.stk = [] → 57 ≤ c.pc ∧ (c.pc = 57 → c.lr = 58)) ∧ (c.stk ≠ [] → (c.stk.getLast?.map Prod.snd = some 58))

def okSR10 (k : Nat) : I2 → Bool
  | .leave => decide (k = 56)
  | .ret => decide (k = 57)
  | _ => decide (k < 57)

theorem good2_stepR10 (i : I2) (k : Nat) (h1 : okIR10 k i = true) (h2 : okSR10 k i = true) (c : St) (hc : Good2R10 c) (hk : c.pc = k) :
    Good2R10 (step2 i c) := by
  obtain ⟨hg, hs1, hs2⟩ := hc
  have hg' := good_stepR10 i k h1 c hg hk
  have hne : ∀ (j : Nat), k < 57 → c.stk ≠ [] := fun j hj e => by have := (hs1 e).1; omega
  cases i with
  | leave =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hne' : c.stk ≠ [] := fun e => by have := (hs1 e).1; omega
    cases hs : c.stk with
    | nil => exact absurd hs hne'
    | cons fr rest =>
      have e : step2 I2.leave c = { c with pc := c.pc + 1, m := fr.1, lr := fr.2, stk := rest } := by
        obtain ⟨m0, l0⟩ := fr; simp [step2, hs]
      rw [e] at hg' ⊢
      refine ⟨hg', fun hr => ?_, fun hr => ?_⟩
      · subst hr
        have := hs2 (by rw [hs]; simp)
        rw [hs] at this
        simp [List.getLast?] at this
        refine ⟨by simp; omega, fun _ => ?_⟩
        simpa using this
      · have := hs2 (by rw [hs]; simp)
        rw [hs] at this
        cases rest with
        | nil => exact absurd rfl hr
        | cons r1 rs => simpa [List.getLast?_cons_cons] using this
  | ret =>
    simp only [okSR10, decide_eq_true_eq] at h2
    refine ⟨hg', fun hr => ?_, fun hr => ?_⟩
    · have hr' : c.stk = [] := hr
      have := hs1 hr'
      have hl := this.2 (by omega)
      show 57 ≤ c.lr ∧ (c.lr = 57 → _)
      omega
    · exact hs2 hr
  | enter =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hn := hne 0 (by omega)
    refine ⟨hg', fun hr => by simp [step2] at hr, fun _ => ?_⟩
    have := hs2 hn
    cases hs : c.stk with
    | nil => exact absurd hs hn
    | cons r1 rs => rw [hs] at this; simpa [step2, hs, List.getLast?_cons_cons] using this
  | base x =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    have hl := step_ls x c
    refine ⟨hg', fun hr => absurd (by have hr' : (step x c).stk = [] := hr; rw [hl.2] at hr'; exact hr') hn, fun _ => ?_⟩
    show (step x c).stk.getLast?.map Prod.snd = some 58
    rw [hl.2]; exact hs2 hn
  | bl t =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    refine ⟨hg', fun hr => absurd hr hn, fun _ => ?_⟩
    exact hs2 hn
  | bk t =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | jmp t =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | alloca =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | sto a j =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | ldo d j =>
    simp only [okSR10, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩

def allOKSR10 : Bool := (List.range P2R10.size).all (fun k => match P2R10[k]? with | some i => okSR10 k i | none => false)
theorem allOKSR_t10 : allOKSR10 = true := by decide +kernel

theorem good2_reachR10 {s t : St} (hs : Good2R10 s) (h : Steps2 P2R10 s t) : Good2R10 t := by
  induction h with
  | refl s => exact hs
  | step s s2 hlt _ ih =>
    refine ih (good2_stepR10 _ s.pc ?_ ?_ s hs rfl)
    · have := (List.all_eq_true.mp allOKR_t10) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using this
    · have := (List.all_eq_true.mp allOKSR_t10) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using this

def s0R10 (z : Int) : St := { r := fun _ => 0, m := fun j => if j = 0 then encode (some z) else 0, z := false, n := false, v := false, pc := 2, lr := 58, stk := [(fun _ => 0, 58)] }

theorem good2_s0R10 (z : Int) : Good2R10 (s0R10 z) := by
  refine ⟨⟨by simp [s0R10], ?_⟩, fun h => absurd h (by simp [s0R10]), fun _ => ?_⟩
  · intro fr hfr; simp [s0R10] at hfr; subst hfr; simp
  · simp [s0R10, List.getLast?]
theorem P2R_leave10 : P2R10[56]? = some I2.leave := by decide +kernel
theorem P2R_ret10 : P2R10[57]? = some I2.ret := by decide +kernel
theorem P2R_get10 (p : Nat) (h : p < P2R10.size) (i : I2) (h' : P2R10[p]? = some i) : P2R10[p] = i := by
  rw [Array.getElem?_eq_getElem h] at h'; simpa using h'


/-- 出口 `pc = 56` に深さ 1 で着いた状態から先へ進んで再び `pc = 56` にいるなら、動いていない(`leave`・`ret` で関数の外へ出る) -/
theorem arrive_uniqueR10 {s'' s' : St} (hg : Good2R10 s'') (hpc : s''.pc = 56) (hlen : s''.stk.length ≤ 1)
    (h : Steps2 P2R10 s'' s') (hp' : s'.pc = 56) : s' = s'' := by
  cases h with
  | refl => rfl
  | step _ _ hlt h1 =>
    exfalso
    obtain ⟨hg0, hs1, hs2⟩ := hg
    have hne : s''.stk ≠ [] := fun e => by have := (hs1 e).1; omega
    obtain ⟨fr, hfr⟩ : ∃ fr, s''.stk = [fr] := by
      cases hs : s''.stk with
      | nil => exact absurd hs hne
      | cons a rest =>
        cases rest with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => rw [hs] at hlen; simp at hlen
    have h42 : fr.2 = 58 := by
      have := hs2 hne
      rw [hfr] at this
      simpa [List.getLast?] using this
    have e0 := P2R_get10 _ hlt I2.leave (by rw [hpc]; exact P2R_leave10)
    rw [e0] at h1
    have e1 : step2 I2.leave s'' = { s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } := by
      obtain ⟨m0, l0⟩ := fr; simp [step2, hfr]
    rw [e1] at h1
    cases h1 with
    | refl => simp at hp'; omega
    | step _ _ hlt2 h2 =>
      have hh : (({ s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } : St)).pc = 57 := by simp [hpc]
      have e2 := P2R_get10 _ hlt2 I2.ret (by rw [hh]; exact P2R_ret10)
      rw [e2] at h2
      cases h2 with
      | refl => simp [step2, h42] at hp'
      | step _ _ hlt3 _ => simp [step2, h42, P2R_size10] at hlt3


theorem hreal_genR10 (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ s', (∃ k, PathS P2R10 (StopLen eR10 (s0R10 z).stk.length) k (s0R10 z) s') ∧ s'.pc = eR10 ∧ s'.r 0 = encode (some 0) ∧ s'.stk = (s0R10 z).stk := by
  have hM := M_big
  have hb : eR10 = 0 + 1 + [asR10].length + (loopCode novR0 tgtR c10 vR [asR10] (0 + 1 + [asR10].length)).size := by
    simp [eR10, bodyR10]
  obtain ⟨s', hst, hpc, hr, hstk⟩ := loop_ok_deep novR0 Φr
    (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z.toNat else False)
    (StopLen eR10 0)
    (fun f vs _ => by
      cases vs with
      | nil => intro w h; simp [Φr] at h
      | cons a t => cases t with
        | cons _ _ => intro w h; simp [Φr] at h
        | nil => cases a with
          | none => intro w h; simp [Φr] at h
          | some y => intro w h; simp only [Φr] at h; split at h <;> simp at h <;> subst h <;> omega)
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR P2R10
    (fun f vs s hpc hl ha hin hreg hns hdom => by
      by_cases hf : f = 0
      · simp only [hf, if_true] at hdom
        obtain ⟨⟨w, rfl, hw0, hw1⟩, _⟩ := hdom
        have hs0 : s.pc = 0 := by simpa [tgtR] using hpc
        obtain ⟨s', m, hp, a1, a2, a3, a4, a5⟩ := fn_deepR10 w hw0 hw1 s hs0 (by simpa using hreg 0 (by simp))
        refine ⟨s', ⟨m, PathS.mono (fun u hu => ?_) hp⟩, a1, ?_, a3, a4, a5⟩
        · rw [← hb]; exact StopLen.mono (Nat.zero_le _) u hu
        · rw [a2]; simp [Φr, hw0]
      · simp [hf] at hdom)
    c10 vR [asR10] (by simp [c10, SirZT.Cn.lits, SirZT.E.lits]; omega) (by simp [c10, Cn.maxVar, SirZT.E.maxVar])
    (by simp [vR, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asR10, sub1, sub2, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    2 (fun k x h => by simpa [bodyR10] using hG_R10 k x h)
    (z.toNat + 1) (envOf [some z]) (fun j => by
      intro w hw
      simp only [envOf] at hw
      cases hj : [some z][j]? with
      | none => simp [hj] at hw; omega
      | some o => cases o with
        | none => simp [hj] at hw; omega
        | some y =>
          simp [hj] at hw; subst hw
          have : j = 0 := by
            by_cases hj0 : j = 0
            · exact hj0
            · simp [List.getElem?_cons, hj0] at hj
          subst this; simp at hj; subst hj; omega)
    (fun j => by simp only [envOf]; cases [some z][j]? with
      | none => exact ⟨0, rfl⟩
      | some o => cases o with
        | none => exact ⟨0, rfl⟩
        | some y => exact ⟨y, rfl⟩) (s0R10 z)
    (LDom_val10 z z.toNat z h0 (Int.le_refl _) h1 rfl) rfl
    (fun u hu hu' => by
      have : u.stk.length = 1 := by rw [hu]; rfl
      have h2 := hu'.2; omega)
    (fun j hj => by
      simp at hj; subst hj; simp [s0R10, envOf])
  have hst2 := hst.toSteps2
  have hlen : s'.stk.length ≤ 1 := by rw [hstk]; simp [s0R10]
  have hpc' : s'.pc = eR10 := by rw [hpc]; simp [eR10, bodyR10]
  obtain ⟨k, s'', hp, hpc2, hr2⟩ := pathS_of_steps2_hit (Stp := StopLen eR10 1) hst2 ⟨hpc', hlen⟩
  have hg := good2_reachR10 (good2_s0R10 z) hp.toSteps2
  have he : eR10 = 56 := by decide +kernel
  have hu : s' = s'' := arrive_uniqueR10 hg (by rw [← he]; exact hpc2.1) hpc2.2 hr2 (by rw [hpc', he])
  subst hu
  have e : (s0R10 z).stk.length = 1 := by simp [s0R10]
  refine ⟨s', ⟨k, by rw [e]; exact hp⟩, hpc', ?_, hstk⟩
  rw [hr]
  have := LΦ_val10 z.toNat z h0 h1 rfl
  rw [this]

def f0R10 (z : Int) : FSt := { r := (s0R10 z).r, m := (s0R10 z).m, n := false, z := false, c := false, v := false, pc := 0 }
-- END SC2A
def itemsR10 : List SirZF.Item := [.lab 1] ++ [.ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 7, .ins (emb (I.movi 0 0)), .bL 55, .lab 7, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 2)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 14, .ins (emb (I.mov 0 9)), .lab 14, .ins (emb (I.str 0 1)), .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 22, .ins (emb (I.mov 0 9)), .lab 22, .ins (emb (I.str 0 2)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 30, .ins (emb (I.ldr 0 2)), .ins (FI.call 0), .bL 31, .lab 30, .ins (emb (I.movz 0)), .lab 31, .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 1)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 9 13)), .bcL (embC .ne) 38, .ins (emb (I.mov 0 10)), .bL 46, .lab 38, .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 42, .ins (emb (I.mov 0 9)), .bL 46, .lab 42, .ins (emb (I.adds 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 46, .ins (emb (I.mov 0 9)), .lab 46, .ins (emb (I.str 0 1)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 1)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 54, .ins (emb (I.ldr 9 1)), .ins (emb (I.str 9 0)), .bL 1, .lab 54, .ins (emb (I.movz 0)), .lab 55]
-- BEGIN SC2B (gen_fr.py が selfcall.tpl から生成する。手で直さない)

theorem hκ_R10 : ArgDepA (fun _ => 1) κR := fun _ _ _ _ => rfl

theorem bl_t10 {p : Nat} {t : Int} (h : P2R10[p]? = some (I2.bl t)) : t = -(p : Int) := by
  have := (List.all_eq_true.mp blOKR_t10) p (List.mem_range.mpr (P2R_idx10 h))
  rw [h] at this; simp at this; exact this.1

theorem hC_R10 (s0 : St) (q : Array LC) (hsz : q.size = bodyR10.size) :
    CallContractS (fun c => Steps2 P2R10 s0 c ∧ c.stk = s0.stk ∧ QR10 c) κR P2R10 2 q (StopLen (2 + q.size) s0.stk.length) := by
  intro j h id t hq' hP s hI hpc
  have h27 : s.pc = 29 := by rw [hpc]; exact bl_at10 hP
  have ht : t = -((2 + j : Nat) : Int) := bl_t10 hP
  obtain ⟨x, hF⟩ := hI.2.2
  rw [h27] at hF
  simp only [FR10] at hF
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hF
  have hst : (step2 (.bl t) s).pc = 0 := by
    show (Int.ofNat s.pc + t).toNat = 0
    rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
  have hbr : (step2 (.bl t) s).r 0 = encode (some (x - 1)) := a5
  obtain ⟨s'', m, hp, h1, h2, h3, h4, h5⟩ := fn_deepR10 (x - 1) (by omega) (by omega) (step2 (.bl t) s) hst hbr
  have hlr : (step2 (.bl t) s).lr = 2 + j + 1 := by simp [step2, hpc]
  refine ⟨m, s'', ?_, by rw [h1, hlr], by rw [h2]; rfl, h3, h5⟩
  have hstk : (step2 (.bl t) s).stk = s0.stk := hI.2.1
  have e1 : (0 + 1 + [asR10].length + (loopCode novR0 tgtR c10 vR [asR10] (0 + 1 + [asR10].length)).size) = 2 + q.size := by
    rw [hsz]; simp [bodyR10]
  rw [hstk, e1] at hp
  exact hp

/-- **一般の入力**: `0 ≤ z ≤ 1000` の任意の `z` で、`g x = if x ≤ 0 then 0 else g ((x-1) + g (x-1))`(呼びの引数 `x-1` が定数でない)の実機の走り(枠の底の戻り先 58)と、Python が出した命令列 `itemsR10` の抽象機械が同じ `x0` で止まる -/
theorem loop_exampleZ10 (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ g, HaltsK κR itemsR10 (f0R10 z) g ∧ g.r 0 = encode (LΦ Φr c10 vR [asR10] (z.toNat + 1) (envOf [some z])) := by
  have hs : (toLCs idX 2 bodyR10).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idX 2 bodyR10 with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsR10 q = true := by
    have : (match toLCs idX 2 bodyR10 with | some q => labOKbL itemsR10 q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idX 2 bodyR10 with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyR10.size := by
    have : (match toLCs idX 2 bodyR10 with | some q => decide (q.size = bodyR10.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  rw [LΦ_val10 z.toNat z h0 h1 rfl]
  obtain ⟨s', hpath, hpc, hr, hstk⟩ := hreal_genR10 z h0 h1
  have hq51 : q.size = 54 := by rw [hsz]; exact bodyR_size10
  have he : 2 + q.size = eR10 := by rw [hsz]; rfl
  refine loop_real_chkL3 κR (fun _ => 1) (fun _ => by decide) hκ_R10 P2R10 2 q
    (embedL_of_toLCs idX P2R10 bodyR10 2 q hq hG_R10) hF (s0R10 z) QR10 ⟨z, by
      show FR10 2 z (s0R10 z)
      simp only [FR10]; exact ⟨h0, h1, by simp [s0R10]⟩⟩ (fun c x _ _ _ => (step_ls x c).2)
    (fun c x hge hlt hP hQ => qbase10 c x hge (by omega) hP hQ)
    (fun c t hge hlt hP hQ => by
      have := (List.all_eq_true.mp bkOKR_t10) c.pc (List.mem_range.mpr (P2R_idx10 hP))
      rw [hP] at this; simp at this
      exact qbk10 c t this.1 this.2 hQ)
    (fun c c'' id t hge hlt hq' hP hQ hpc hr hm hk => qcall10 c c'' (bl_at10 hP) hQ hpc hr hm)
    (hC_R10 (s0R10 z) q hsz)
    itemsR10 hL (autoDL q) hD.1 hD.2 (by simp [s0R10]) (encode (some 0)) s'
    ⟨by rw [he]; exact hpath, by rw [he]; exact hpc, hr, hstk⟩ (f0R10 z) ?_ rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


end SirZBody

#print axioms SirZBody.loop_exampleZ10
-- END SC2B
