import SirZLoopX
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (21): 自分への非末尾呼び(引数が定数でない)の実機の実例(SirZLoopY)

`g x = if x ≤ 0 then 0 else g ((x - 1) + g (x - 1))`。呼びの所の引数 `x - 1` が定義域にある(`0 ≤ x - 1 ≤ 999`)ことを、
命令ごとの事実の表 `FR`(Python の記号実行で生成)と、全命令についての保存の補題で示す。橋は追加の不変条件 `Q` を取る版(`loop_real_chkL3`)。
-/
namespace SirZBody

theorem real_loop_returns_reachL3 (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : FwdL q) (s0 : St) (Q : St → Prop) (hQ0 : Q s0)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hQB : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → P2[c.pc]? = some (I2.base x) → Q c → Q (step x c))
    (hQK : ∀ (c : St) t, a ≤ c.pc → c.pc - a < q.size → P2[c.pc]? = some (I2.bk t) → Q c → Q { c with pc := c.pc - t })
    (hQC : ∀ (c c'' : St) id t, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.call id)) → P2[c.pc]? = some (I2.bl t) → Q c →
      c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → c''.stk = c.stk → Q c'')
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk ∧ Q c) κ P2 a q (StopLen (a + q.size) s0.stk.length))
    (P : List Item) (hlab : LabOKL P q) (D : List (List RL)) (hD : DACL ar q D) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZAsm.W) (s' : St) (hreal : (∃ k, PathS P2 (StopLen (a + q.size) s0.stk.length) k s0 s') ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨k, hp⟩ := hreal.1
  have hpc : StopLen (a + q.size) s0.stk.length s' := ⟨hreal.2.1, by rw [hreal.2.2.2]; exact Nat.le_refl _⟩
  have hrun := real_run_loopS (StopLen (a + q.size) s0.stk.length) (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk ∧ Q c) κ ar hκ P2 a q hE hF hC
    ?_ ?_ ?_ (fun c hc h => ⟨h, by rw [hc.2.1]; exact Nat.le_refl _⟩) s' hpc.1 hpc k s0 ⟨Steps2.refl s0, rfl, hQ0⟩ (by omega) (by omega) hp
  · have hpc1 := hpc.1
    have hv : s'.r 0 = v := hreal.2.2.1
    exact loop_body_returns κ ar h8 hκ q P hlab D hD hD0 (relS a s0) (relS a s') v hrun (by simp [relS]; omega) hv
      (by simp [relS, hs0]) f hrel hf0
  · intro c x hge hlt hq hI
    have hEj := hE (c.pc - a) hlt
    have hx : q[c.pc - a] = LC.ic (IC.base x) := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only [show a + (c.pc - a) = c.pc by omega] at hEj
    exact ⟨hI.1.trans (Steps2.go' (.base x) c.pc rfl hEj (Steps2.refl _)), by rw [hbs c x hge hlt hq]; exact hI.2.1, hQB c x hge hlt hEj hI.2.2⟩
  · intro c t hge hlt hq hI
    have hEj := hE (c.pc - a) hlt
    have hx : q[c.pc - a] = LC.back t := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only [show a + (c.pc - a) = c.pc by omega] at hEj
    exact ⟨hI.1.trans (Steps2.go' (.bk t) c.pc rfl hEj (Steps2.refl _)), hI.2.1, hQK c t hge hlt hEj hI.2.2⟩
  · intro c c'' id t m hge hlt hq ht hI hp hpc'' hr hm hk
    exact ⟨hI.1.trans (Steps2.go' (.bl t) c.pc rfl ht hp.toSteps2), by rw [hk]; exact hI.2.1, hQC c c'' id t hge hlt hq ht hI.2.2 hpc'' hr hm hk⟩



theorem loop_real_chkL3 (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : fwdbL q = true) (s0 : St) (Q : St → Prop) (hQ0 : Q s0)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hQB : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → P2[c.pc]? = some (I2.base x) → Q c → Q (step x c))
    (hQK : ∀ (c : St) t, a ≤ c.pc → c.pc - a < q.size → P2[c.pc]? = some (I2.bk t) → Q c → Q { c with pc := c.pc - t })
    (hQC : ∀ (c c'' : St) id t, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.call id)) → P2[c.pc]? = some (I2.bl t) → Q c →
      c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → c''.stk = c.stk → Q c'')
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk ∧ Q c) κ P2 a q (StopLen (a + q.size) s0.stk.length))
    (P : List Item) (hlab : labOKbL P q = true) (D : List (List RL)) (hD : dacbL ar q D = true) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZAsm.W) (s' : St) (hreal : (∃ k, PathS P2 (StopLen (a + q.size) s0.stk.length) k s0 s') ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v :=
  real_loop_returns_reachL3 κ ar h8 hκ P2 a q hE (fwdbL_sound q hF) s0 Q hQ0 hbs hQB hQK hQC hC P (labOKbL_sound P q hlab) D (dacbL_sound ar q D hD) hD0 hs0 v s' hreal f hrel hf0


end SirZBody
