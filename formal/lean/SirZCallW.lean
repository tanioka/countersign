import SirZCallV
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 階乗型の再帰の例(SirZCallW)

`hterm`(尺度の減少)が空でなく成り立つ実例。`fact(n) = (n > 0) : n * fact(n - 1) ; 1`
(1 引数、関数番号 0、尺度は引数の値)。
-/
namespace SirZBody

def rbodyF (_ : Nat) : Rows :=
  .row (.val (.cmp .gt (.var 0) (.lit 0)))
    (.op .mul (.var 0) (.call1 0 (.op .sub (.var 0) (.lit 1))))
    (.dflt (.lit 1))

def μF (_ : Nat) (vs : List (Option Int)) : Nat :=
  match envOf vs 0 with
  | some z => z.toNat
  | none => 0

theorem rbodyF_hb (ar : Nat → Nat) (har : ∀ f, ar f = 1) :
    ∀ f, rowsLits2 (rbodyF f) ∧ rowsArOk ar (rbodyF f) ∧ (rbodyF f).maxVar ≤ ar f := by
  intro f
  have h := har f
  simp [rbodyF, rowsLits2, rowsArOk, Rows.maxVar, Cn.maxVar, E.maxVar, E.lits2, E.arOk, Cn.lits, E.lits, M, h, har 0]

theorem rbodyF_hterm (Φ : Nat → List (Option Int) → Option Int) :
    ∀ f vs, TermR Φ (fun g ws => μF g ws < μF f vs) (envOf vs) (rbodyF f) := by
  intro f vs
  obtain ⟨z, hz⟩ := envOf_some vs 0
  refine ⟨?_, ?_⟩
  · intro hc
    simp only [rbodyF, Term]
    refine ⟨trivial, ⟨trivial, trivial⟩, ?_⟩
    intro hd
    -- 条件が成り立つので z > 0
    have hpos : 0 < z := by
      simp only [rbodyF, ctruth, sem, hz] at hc
      have : clamp 0 = some 0 := by simp [clamp, M]
      simp only [this, cmpSem] at hc
      split at hc
      · rename_i h; simpa [CmpOp.holds] using h
      · simp at hc
    have h1 : clamp 1 = some 1 := by simp [clamp, M]
    have hs : sem2 Φ (envOf vs) (.op .sub (.var 0) (.lit 1)) = clamp (z - 1) := by
      simp [sem2, hz, h1, arith, arithInt]
    have hd' := hd
    rw [hs] at hd'
    obtain ⟨w, hw⟩ := hd' _ (List.mem_singleton_self _)
    have hw' : clamp (z - 1) = some w := hw.symm ▸ rfl
    have hwz : w = z - 1 := by
      unfold clamp at hw'; split at hw' <;> simp_all
    have e1 : envOf [some w] 0 = some w := by simp [envOf]
    have m1 : μF 0 [some w] = w.toNat := by simp [μF, e1]
    have m2 : μF f vs = z.toNat := by simp [μF, hz]
    show μF 0 [sem2 Φ (envOf vs) (.op .sub (.var 0) (.lit 1))] < μF f vs
    rw [hs, hw', m1, m2]
    omega
  · intro _
    simp [rbodyF, TermR, Term]

/-- `body_bridge_recR_closed` の `hterm` は階乗型で成り立つ(空でない) -/
theorem fact_hterm : ∀ f vs, TermR (PhiMR rbodyF μF) (fun g ws => μF g ws < μF f vs) (envOf vs) (rbodyF f) :=
  fun f vs => rbodyF_hterm _ f vs

/-- 表の値: `fact 5 = 120`、`fact 0 = 1` -/
example : PhiMR rbodyF μF 0 [some 5] = some 120 := by decide +kernel
example : PhiMR rbodyF μF 0 [some 0] = some 1 := by decide +kernel

end SirZBody
