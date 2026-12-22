import SirZLoopX
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (21): 自分への非末尾呼び(引数が定数でない)の実機の実例(SirZLoopY)

`g x = if x ≤ 0 then 0 else g ((x - 1) + g (x - 1))`。呼びの所の引数 `x - 1` が定義域(`0 ≤ x - 1 ≤ 999`)にあることを、
命令ごとの事実の表 `FR`(Python の記号実行で生成)と、全命令についての保存の補題で示す。橋は追加の不変条件 `Q` を取る版(`loop_real_chkL3`)。
-/
namespace SirZBody


theorem real_loop_returns_reachL3 (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : FwdL q) (s0 : St) (Q : St → Prop) (hQ0 : Q s0)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hQB : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → P2[c.pc]? = some (I2.base x) → Q c → Q (step x c))
    (hQK : ∀ (c : St) t, a ≤ c.pc → c.pc - a < q.size → P2[c.pc]? = some (I2.bk t) → Q c → Q { c with pc := c.pc - t })
    (hQC : ∀ (c c'' : St) id t, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.call id)) → P2[c.pc]? = some (I2.bl t) → Q c →
      c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → c''.stk = c.stk → Q c'')
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk ∧ Q c) κ P2 a q (StopLen (a + q.size) s0.stk.length))
    (P : List Item) (hlab : LabOKL P q) (D : List (List RL)) (hD : DACL ar q D) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZT.W) (s' : St) (hreal : (∃ k, PathS P2 (StopLen (a + q.size) s0.stk.length) k s0 s') ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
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



theorem loop_real_chkL3 (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : fwdbL q = true) (s0 : St) (Q : St → Prop) (hQ0 : Q s0)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hQB : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → P2[c.pc]? = some (I2.base x) → Q c → Q (step x c))
    (hQK : ∀ (c : St) t, a ≤ c.pc → c.pc - a < q.size → P2[c.pc]? = some (I2.bk t) → Q c → Q { c with pc := c.pc - t })
    (hQC : ∀ (c c'' : St) id t, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.call id)) → P2[c.pc]? = some (I2.bl t) → Q c →
      c''.pc = c.pc + 1 → c''.r 0 = κ id (liftF c) → c''.m = c.m → c''.stk = c.stk → Q c'')
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk ∧ Q c) κ P2 a q (StopLen (a + q.size) s0.stk.length))
    (P : List Item) (hlab : labOKbL P q = true) (D : List (List RL)) (hD : dacbL ar q D = true) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZT.W) (s' : St) (hreal : (∃ k, PathS P2 (StopLen (a + q.size) s0.stk.length) k s0 s') ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v :=
  real_loop_returns_reachL3 κ ar h8 hκ P2 a q hE (fwdbL_sound q hF) s0 Q hQ0 hbs hQB hQK hQC hC P (labOKbL_sound P q hlab) D (dacbL_sound ar q D hD) hD0 hs0 v s' hreal f hrel hf0




theorem enc_toInt (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : (encode (some a)).toInt = a := by
  simp only [encode]
  rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega

theorem enc_inj (a b : Int) (ha1 : -1000 ≤ a) (ha2 : a ≤ 1000) (hb1 : -1000 ≤ b) (hb2 : b ≤ 1000) :
    (encode (some a) = encode (some b)) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rwa [enc_toInt a ha1 ha2, enc_toInt b hb1 hb2] at this
  · intro h; rw [h]

theorem enc_ne_niche (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : encode (some a) ≠ NICHE := by
  intro h
  have := congrArg BitVec.toInt h
  rw [enc_toInt a h1 h2, toInt_niche] at this
  omega

theorem enc_sub (a b : Int) : encode (some a) - encode (some b) = encode (some (a - b)) := by
  simp only [encode]; rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

theorem enc_add (a b : Int) : encode (some a) + encode (some b) = encode (some (a + b)) := by
  simp only [encode]; rw [BitVec.ofInt_add]

theorem enc_msb (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : (encode (some a)).msb = decide (a < 0) := by
  rw [BitVec.msb_eq_toInt, enc_toInt a h1 h2]

theorem enc_ssub_ov (a b : Int) (ha1 : -1000 ≤ a) (ha2 : a ≤ 1000) (hb1 : -1000 ≤ b) (hb2 : b ≤ 1000) :
    (encode (some a)).ssubOverflow (encode (some b)) = false := by
  simp [BitVec.ssubOverflow, enc_toInt a ha1 ha2, enc_toInt b hb1 hb2]; omega

theorem enc_sadd_ov (a b : Int) (ha1 : -1000 ≤ a) (ha2 : a ≤ 1000) (hb1 : -1000 ≤ b) (hb2 : b ≤ 1000) :
    (encode (some a)).saddOverflow (encode (some b)) = false := by
  simp [BitVec.saddOverflow, enc_toInt a ha1 ha2, enc_toInt b hb1 hb2]; omega

theorem enc_zero : encode (some (0:Int)) = (0 : SirZT.W) := by simp [encode]

theorem enc_eq0 (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : decide (encode (some a) = (0 : SirZT.W)) = decide (a = 0) := by
  rw [← enc_zero]; exact decide_eq_decide.mpr (enc_inj a 0 h1 h2 (by omega) (by omega))

theorem enc_eq0_iff (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : encode (some a) = (0 : SirZT.W) ↔ a = 0 := by
  rw [← enc_zero]; exact enc_inj a 0 h1 h2 (by omega) (by omega)

theorem enc_zero' : (0#64 : SirZT.W) = encode (some (0:Int)) := by simp [encode]
theorem enc_lit1 : (1#64 : SirZT.W) = encode (some (1:Int)) := by simp [encode]

theorem enc_dec_eq (a b : Int) (ha1 : -1000 ≤ a) (ha2 : a ≤ 1000) (hb1 : -1000 ≤ b) (hb2 : b ≤ 1000) :
    decide (encode (some a) = encode (some b)) = decide (a = b) :=
  decide_eq_decide.mpr (enc_inj a b ha1 ha2 hb1 hb2)

theorem enc_dec_niche (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : decide (encode (some a) = NICHE) = false := by
  simp [enc_ne_niche a h1 h2]

-- BEGIN FR (formal/lean/gen_fr.py が `def itemsR` から生成する。手で直さない)
def FR : Nat → Int → St → Prop
  | 2, x, c => (0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)))
  | 3, x, c => (0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)))
  | 4, x, c => (0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((0:Int))))
  | 5, x, c => (0 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.z = decide ((x) = ((0:Int))) ∧ c.n = false ∧ c.v = false)
  | 6, x, c => (0 ≤ x ∧ x ≤ 0 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.z = true ∧ c.n = false ∧ c.v = false)
  | 7, x, c => (0 ≤ x ∧ x ≤ 0 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.z = true ∧ c.n = false ∧ c.v = false)
  | 8, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 9, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 10, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 11, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 12, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 13, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 14, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 15, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 16, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 17, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 18, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 19, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 20, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 21, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 22, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 23, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 24, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 25, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 26, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 27, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 28, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 29, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 30, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))))
  | 31, x, c => False
  | 32, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))))
  | 33, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 10 = encode (some ((0:Int))))
  | 34, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))))
  | 35, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE)
  | 36, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 37, x, c => False
  | 38, x, c => False
  | 39, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 40, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 41, x, c => False
  | 42, x, c => False
  | 43, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 44, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 45, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 46, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 47, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 48, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 49, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 50, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide (((0:Int)) = (x - 1)) ∧ c.n = decide ((-1 * x + 1) < 0) ∧ c.v = false)
  | 51, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 52, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 53, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 54, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x - 1)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 55, x, c => False
  | 56, x, c => True
  | _, _, _ => True

theorem qs_2 (c : St) (x : Int) (hk : c.pc = 2) (h : FR 2 x c) : ∃ x', FR (step (I.ldr 9 0) c).pc x' (step (I.ldr 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 0) c).pc = 3 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_3 (c : St) (x : Int) (hk : c.pc = 3) (h : FR 3 x c) : ∃ x', FR (step (I.movi 10 (0)) c).pc x' (step (I.movi 10 (0)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 10 (0)) c).pc = 4 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_4 (c : St) (x : Int) (hk : c.pc = 4) (h : FR 4 x c) : ∃ x', FR (step (I.cmpR 9 10) c).pc x' (step (I.cmpR 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 10) c).pc = 5 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_5 (c : St) (x : Int) (hk : c.pc = 5) (h : FR 5 x c) : ∃ x', FR (step (I.bc Cond.gt 3) c).pc x' (step (I.bc Cond.gt 3) c) := by
  simp only [FR] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  by_cases hc : Cond.gt.holds c = true
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7] at hca
    have e : (step (I.bc Cond.gt 3) c).pc = 8 := by simp [step, hc, hk]; try omega
    rw [e]
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7] at hca
    have e : (step (I.bc Cond.gt 3) c).pc = 6 := by simp [step, hc, hk]
    rw [e]
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_6 (c : St) (x : Int) (hk : c.pc = 6) (h : FR 6 x c) : ∃ x', FR (step (I.movi 0 (0)) c).pc x' (step (I.movi 0 (0)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 0 (0)) c).pc = 7 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_7 (c : St) (x : Int) (hk : c.pc = 7) (h : FR 7 x c) : ∃ x', FR (step (I.b 49) c).pc x' (step (I.b 49) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.b 49) c).pc = 56 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR]

theorem qs_8 (c : St) (x : Int) (hk : c.pc = 8) (h : FR 8 x c) : ∃ x', FR (step (I.ldr 0 0) c).pc x' (step (I.ldr 0 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 0 0) c).pc = 9 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_9 (c : St) (x : Int) (hk : c.pc = 9) (h : FR 9 x c) : ∃ x', FR (step (I.mov 9 0) c).pc x' (step (I.mov 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 9 0) c).pc = 10 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_10 (c : St) (x : Int) (hk : c.pc = 10) (h : FR 10 x c) : ∃ x', FR (step (I.movi 10 (1)) c).pc x' (step (I.movi 10 (1)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 10 (1)) c).pc = 11 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_11 (c : St) (x : Int) (hk : c.pc = 11) (h : FR 11 x c) : ∃ x', FR (step (I.subs 9 9 10) c).pc x' (step (I.subs 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.subs 9 9 10) c).pc = 12 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_12 (c : St) (x : Int) (hk : c.pc = 12) (h : FR 12 x c) : ∃ x', FR (step (I.ccmpVc 9) c).pc x' (step (I.ccmpVc 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ccmpVc 9) c).pc = 13 := by simp only [step]; split <;> simp [St.flagsSub, hk]
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_13 (c : St) (x : Int) (hk : c.pc = 13) (h : FR 13 x c) : ∃ x', FR (step (I.bvsC) c).pc x' (step (I.bvsC) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.bvsC) c).pc = 14 := by simp only [FR] at h; obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; simp [step, hk, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_14 (c : St) (x : Int) (hk : c.pc = 14) (h : FR 14 x c) : ∃ x', FR (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 0 9) c).pc = 15 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_15 (c : St) (x : Int) (hk : c.pc = 15) (h : FR 15 x c) : ∃ x', FR (step (I.str 0 1) c).pc x' (step (I.str 0 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 1) c).pc = 16 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_16 (c : St) (x : Int) (hk : c.pc = 16) (h : FR 16 x c) : ∃ x', FR (step (I.ldr 0 0) c).pc x' (step (I.ldr 0 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 0 0) c).pc = 17 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_17 (c : St) (x : Int) (hk : c.pc = 17) (h : FR 17 x c) : ∃ x', FR (step (I.mov 9 0) c).pc x' (step (I.mov 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 9 0) c).pc = 18 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_18 (c : St) (x : Int) (hk : c.pc = 18) (h : FR 18 x c) : ∃ x', FR (step (I.movi 10 (1)) c).pc x' (step (I.movi 10 (1)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 10 (1)) c).pc = 19 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_19 (c : St) (x : Int) (hk : c.pc = 19) (h : FR 19 x c) : ∃ x', FR (step (I.subs 9 9 10) c).pc x' (step (I.subs 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.subs 9 9 10) c).pc = 20 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_20 (c : St) (x : Int) (hk : c.pc = 20) (h : FR 20 x c) : ∃ x', FR (step (I.ccmpVc 9) c).pc x' (step (I.ccmpVc 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ccmpVc 9) c).pc = 21 := by simp only [step]; split <;> simp [St.flagsSub, hk]
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_21 (c : St) (x : Int) (hk : c.pc = 21) (h : FR 21 x c) : ∃ x', FR (step (I.bvsC) c).pc x' (step (I.bvsC) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.bvsC) c).pc = 22 := by simp only [FR] at h; obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; simp [step, hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_22 (c : St) (x : Int) (hk : c.pc = 22) (h : FR 22 x c) : ∃ x', FR (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 0 9) c).pc = 23 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_23 (c : St) (x : Int) (hk : c.pc = 23) (h : FR 23 x c) : ∃ x', FR (step (I.str 0 2) c).pc x' (step (I.str 0 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 2) c).pc = 24 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_24 (c : St) (x : Int) (hk : c.pc = 24) (h : FR 24 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 25 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_25 (c : St) (x : Int) (hk : c.pc = 25) (h : FR 25 x c) : ∃ x', FR (step (I.ldr 9 2) c).pc x' (step (I.ldr 9 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 2) c).pc = 26 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_26 (c : St) (x : Int) (hk : c.pc = 26) (h : FR 26 x c) : ∃ x', FR (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 27 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_27 (c : St) (x : Int) (hk : c.pc = 27) (h : FR 27 x c) : ∃ x', FR (step (I.bc Cond.eq 4) c).pc x' (step (I.bc Cond.eq 4) c) := by
  simp only [FR] at h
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
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_28 (c : St) (x : Int) (hk : c.pc = 28) (h : FR 28 x c) : ∃ x', FR (step (I.ldr 0 2) c).pc x' (step (I.ldr 0 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 0 2) c).pc = 29 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_30 (c : St) (x : Int) (hk : c.pc = 30) (h : FR 30 x c) : ∃ x', FR (step (I.b 2) c).pc x' (step (I.b 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.b 2) c).pc = 32 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_31 (c : St) (x : Int) (hk : c.pc = 31) (h : FR 31 x c) : ∃ x', FR (step (I.movz 0) c).pc x' (step (I.movz 0) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_32 (c : St) (x : Int) (hk : c.pc = 32) (h : FR 32 x c) : ∃ x', FR (step (I.mov 10 0) c).pc x' (step (I.mov 10 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 10 0) c).pc = 33 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_33 (c : St) (x : Int) (hk : c.pc = 33) (h : FR 33 x c) : ∃ x', FR (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 34 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_34 (c : St) (x : Int) (hk : c.pc = 34) (h : FR 34 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 35 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_35 (c : St) (x : Int) (hk : c.pc = 35) (h : FR 35 x c) : ∃ x', FR (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 36 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_36 (c : St) (x : Int) (hk : c.pc = 36) (h : FR 36 x c) : ∃ x', FR (step (I.bc Cond.ne 3) c).pc x' (step (I.bc Cond.ne 3) c) := by
  simp only [FR] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.ne.holds c = true
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.ne 3) c).pc = 39 := by simp [step, hc, hk]; try omega
    rw [e]
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega

theorem qs_37 (c : St) (x : Int) (hk : c.pc = 37) (h : FR 37 x c) : ∃ x', FR (step (I.mov 0 10) c).pc x' (step (I.mov 0 10) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_38 (c : St) (x : Int) (hk : c.pc = 38) (h : FR 38 x c) : ∃ x', FR (step (I.b 9) c).pc x' (step (I.b 9) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_39 (c : St) (x : Int) (hk : c.pc = 39) (h : FR 39 x c) : ∃ x', FR (step (I.cmpR 10 13) c).pc x' (step (I.cmpR 10 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 10 13) c).pc = 40 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_40 (c : St) (x : Int) (hk : c.pc = 40) (h : FR 40 x c) : ∃ x', FR (step (I.bc Cond.ne 3) c).pc x' (step (I.bc Cond.ne 3) c) := by
  simp only [FR] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.ne.holds c = true
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.ne 3) c).pc = 43 := by simp [step, hc, hk]; try omega
    rw [e]
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega

theorem qs_41 (c : St) (x : Int) (hk : c.pc = 41) (h : FR 41 x c) : ∃ x', FR (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_42 (c : St) (x : Int) (hk : c.pc = 42) (h : FR 42 x c) : ∃ x', FR (step (I.b 5) c).pc x' (step (I.b 5) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_43 (c : St) (x : Int) (hk : c.pc = 43) (h : FR 43 x c) : ∃ x', FR (step (I.adds 9 9 10) c).pc x' (step (I.adds 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.adds 9 9 10) c).pc = 44 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_44 (c : St) (x : Int) (hk : c.pc = 44) (h : FR 44 x c) : ∃ x', FR (step (I.ccmpVc 9) c).pc x' (step (I.ccmpVc 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ccmpVc 9) c).pc = 45 := by simp only [step]; split <;> simp [St.flagsSub, hk]
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_45 (c : St) (x : Int) (hk : c.pc = 45) (h : FR 45 x c) : ∃ x', FR (step (I.bvsC) c).pc x' (step (I.bvsC) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.bvsC) c).pc = 46 := by simp only [FR] at h; obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h; simp [step, hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_46 (c : St) (x : Int) (hk : c.pc = 46) (h : FR 46 x c) : ∃ x', FR (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 0 9) c).pc = 47 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_47 (c : St) (x : Int) (hk : c.pc = 47) (h : FR 47 x c) : ∃ x', FR (step (I.str 0 1) c).pc x' (step (I.str 0 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 1) c).pc = 48 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_48 (c : St) (x : Int) (hk : c.pc = 48) (h : FR 48 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 49 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_49 (c : St) (x : Int) (hk : c.pc = 49) (h : FR 49 x c) : ∃ x', FR (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 50 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_50 (c : St) (x : Int) (hk : c.pc = 50) (h : FR 50 x c) : ∃ x', FR (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 51 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_51 (c : St) (x : Int) (hk : c.pc = 51) (h : FR 51 x c) : ∃ x', FR (step (I.bc Cond.eq 4) c).pc x' (step (I.bc Cond.eq 4) c) := by
  simp only [FR] at h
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
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_52 (c : St) (x : Int) (hk : c.pc = 52) (h : FR 52 x c) : ∃ x', FR (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 53 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_53 (c : St) (x : Int) (hk : c.pc = 53) (h : FR 53 x c) : ∃ x', FR (step (I.str 9 0) c).pc x' (step (I.str 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 9 0) c).pc = 54 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_55 (c : St) (x : Int) (hk : c.pc = 55) (h : FR 55 x c) : ∃ x', FR (step (I.movz 0) c).pc x' (step (I.movz 0) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim
-- END FR

def bodyR : Array I2 := loopCode novR0 tgtR cR vR [asR0] (0 + 1 + 1)
def P2R : Array I2 := fcodeG 1 bodyR
def QR (c : St) : Prop := ∃ x, FR c.pc x c
theorem bodyR_size : bodyR.size = 54 := by decide +kernel
theorem P2R_size : P2R.size = 58 := by decide +kernel
def blOKR : Bool := (List.range P2R.size).all (fun p => match P2R[p]? with
  | some (.bl t) => decide (t = -(p : Int) ∧ p = 29)
  | _ => true)
theorem blOKR_t : blOKR = true := by decide +kernel
def bkOKR : Bool := (List.range P2R.size).all (fun p => match P2R[p]? with
  | some (.bk t) => decide (p = 54 ∧ t = 52)
  | _ => true)
theorem bkOKR_t : bkOKR = true := by decide +kernel
theorem P2R_idx {p : Nat} {i : I2} (h : P2R[p]? = some i) : p < P2R.size := (Array.getElem?_eq_some_iff.mp h).1
theorem bl_at {p : Nat} {t : Int} (h : P2R[p]? = some (I2.bl t)) : p = 29 := by
  have := (List.all_eq_true.mp blOKR_t) p (List.mem_range.mpr (P2R_idx h))
  rw [h] at this; simp at this; exact this.2

-- BEGIN QB
theorem qbase (c : St) (x : I) (hge : 2 ≤ c.pc) (hlt : c.pc < 56) (hP : P2R[c.pc]? = some (I2.base x)) (hQ : QR c) : QR (step x c) := by
  obtain ⟨x0, h⟩ := hQ
  have hd : c.pc = 2 ∨ c.pc = 3 ∨ c.pc = 4 ∨ c.pc = 5 ∨ c.pc = 6 ∨ c.pc = 7 ∨ c.pc = 8 ∨ c.pc = 9 ∨ c.pc = 10 ∨ c.pc = 11 ∨ c.pc = 12 ∨ c.pc = 13 ∨ c.pc = 14 ∨ c.pc = 15 ∨ c.pc = 16 ∨ c.pc = 17 ∨ c.pc = 18 ∨ c.pc = 19 ∨ c.pc = 20 ∨ c.pc = 21 ∨ c.pc = 22 ∨ c.pc = 23 ∨ c.pc = 24 ∨ c.pc = 25 ∨ c.pc = 26 ∨ c.pc = 27 ∨ c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 32 ∨ c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 35 ∨ c.pc = 36 ∨ c.pc = 37 ∨ c.pc = 38 ∨ c.pc = 39 ∨ c.pc = 40 ∨ c.pc = 41 ∨ c.pc = 42 ∨ c.pc = 43 ∨ c.pc = 44 ∨ c.pc = 45 ∨ c.pc = 46 ∨ c.pc = 47 ∨ c.pc = 48 ∨ c.pc = 49 ∨ c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52 ∨ c.pc = 53 ∨ c.pc = 54 ∨ c.pc = 55 := by omega
  rcases hd with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · rw [hk] at hP h; have e : P2R[2]? = some (I2.base (I.ldr 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_2 c x0 hk h
  · rw [hk] at hP h; have e : P2R[3]? = some (I2.base (I.movi 10 (0))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_3 c x0 hk h
  · rw [hk] at hP h; have e : P2R[4]? = some (I2.base (I.cmpR 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_4 c x0 hk h
  · rw [hk] at hP h; have e : P2R[5]? = some (I2.base (I.bc Cond.gt 3)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_5 c x0 hk h
  · rw [hk] at hP h; have e : P2R[6]? = some (I2.base (I.movi 0 (0))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_6 c x0 hk h
  · rw [hk] at hP h; have e : P2R[7]? = some (I2.base (I.b 49)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_7 c x0 hk h
  · rw [hk] at hP h; have e : P2R[8]? = some (I2.base (I.ldr 0 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_8 c x0 hk h
  · rw [hk] at hP h; have e : P2R[9]? = some (I2.base (I.mov 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_9 c x0 hk h
  · rw [hk] at hP h; have e : P2R[10]? = some (I2.base (I.movi 10 (1))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_10 c x0 hk h
  · rw [hk] at hP h; have e : P2R[11]? = some (I2.base (I.subs 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_11 c x0 hk h
  · rw [hk] at hP h; have e : P2R[12]? = some (I2.base (I.ccmpVc 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_12 c x0 hk h
  · rw [hk] at hP h; have e : P2R[13]? = some (I2.base (I.bvsC)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_13 c x0 hk h
  · rw [hk] at hP h; have e : P2R[14]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_14 c x0 hk h
  · rw [hk] at hP h; have e : P2R[15]? = some (I2.base (I.str 0 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_15 c x0 hk h
  · rw [hk] at hP h; have e : P2R[16]? = some (I2.base (I.ldr 0 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_16 c x0 hk h
  · rw [hk] at hP h; have e : P2R[17]? = some (I2.base (I.mov 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_17 c x0 hk h
  · rw [hk] at hP h; have e : P2R[18]? = some (I2.base (I.movi 10 (1))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_18 c x0 hk h
  · rw [hk] at hP h; have e : P2R[19]? = some (I2.base (I.subs 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_19 c x0 hk h
  · rw [hk] at hP h; have e : P2R[20]? = some (I2.base (I.ccmpVc 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_20 c x0 hk h
  · rw [hk] at hP h; have e : P2R[21]? = some (I2.base (I.bvsC)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_21 c x0 hk h
  · rw [hk] at hP h; have e : P2R[22]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_22 c x0 hk h
  · rw [hk] at hP h; have e : P2R[23]? = some (I2.base (I.str 0 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_23 c x0 hk h
  · rw [hk] at hP h; have e : P2R[24]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_24 c x0 hk h
  · rw [hk] at hP h; have e : P2R[25]? = some (I2.base (I.ldr 9 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_25 c x0 hk h
  · rw [hk] at hP h; have e : P2R[26]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_26 c x0 hk h
  · rw [hk] at hP h; have e : P2R[27]? = some (I2.base (I.bc Cond.eq 4)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_27 c x0 hk h
  · rw [hk] at hP h; have e : P2R[28]? = some (I2.base (I.ldr 0 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_28 c x0 hk h
  · exfalso; rw [hk] at hP; have e : P2R[29]? = some (I2.bl (-29)) := by decide +kernel
    rw [e] at hP; cases hP
  · rw [hk] at hP h; have e : P2R[30]? = some (I2.base (I.b 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_30 c x0 hk h
  · rw [hk] at hP h; have e : P2R[31]? = some (I2.base (I.movz 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_31 c x0 hk h
  · rw [hk] at hP h; have e : P2R[32]? = some (I2.base (I.mov 10 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_32 c x0 hk h
  · rw [hk] at hP h; have e : P2R[33]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_33 c x0 hk h
  · rw [hk] at hP h; have e : P2R[34]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_34 c x0 hk h
  · rw [hk] at hP h; have e : P2R[35]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_35 c x0 hk h
  · rw [hk] at hP h; have e : P2R[36]? = some (I2.base (I.bc Cond.ne 3)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_36 c x0 hk h
  · rw [hk] at hP h; have e : P2R[37]? = some (I2.base (I.mov 0 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_37 c x0 hk h
  · rw [hk] at hP h; have e : P2R[38]? = some (I2.base (I.b 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_38 c x0 hk h
  · rw [hk] at hP h; have e : P2R[39]? = some (I2.base (I.cmpR 10 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_39 c x0 hk h
  · rw [hk] at hP h; have e : P2R[40]? = some (I2.base (I.bc Cond.ne 3)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_40 c x0 hk h
  · rw [hk] at hP h; have e : P2R[41]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_41 c x0 hk h
  · rw [hk] at hP h; have e : P2R[42]? = some (I2.base (I.b 5)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_42 c x0 hk h
  · rw [hk] at hP h; have e : P2R[43]? = some (I2.base (I.adds 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_43 c x0 hk h
  · rw [hk] at hP h; have e : P2R[44]? = some (I2.base (I.ccmpVc 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_44 c x0 hk h
  · rw [hk] at hP h; have e : P2R[45]? = some (I2.base (I.bvsC)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_45 c x0 hk h
  · rw [hk] at hP h; have e : P2R[46]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_46 c x0 hk h
  · rw [hk] at hP h; have e : P2R[47]? = some (I2.base (I.str 0 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_47 c x0 hk h
  · rw [hk] at hP h; have e : P2R[48]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_48 c x0 hk h
  · rw [hk] at hP h; have e : P2R[49]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_49 c x0 hk h
  · rw [hk] at hP h; have e : P2R[50]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_50 c x0 hk h
  · rw [hk] at hP h; have e : P2R[51]? = some (I2.base (I.bc Cond.eq 4)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_51 c x0 hk h
  · rw [hk] at hP h; have e : P2R[52]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_52 c x0 hk h
  · rw [hk] at hP h; have e : P2R[53]? = some (I2.base (I.str 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_53 c x0 hk h
  · exfalso; rw [hk] at hP; have e : P2R[54]? = some (I2.bk 52) := by decide +kernel
    rw [e] at hP; cases hP
  · rw [hk] at hP h; have e : P2R[55]? = some (I2.base (I.movz 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_55 c x0 hk h
-- END QB

-- BEGIN QC
theorem qcall (c c'' : St) (hpc : c.pc = 29) (hQ : QR c) (h1 : c''.pc = c.pc + 1) (hr : c''.r 0 = encode (some 0)) (hm : c''.m = c.m) : QR c'' := by
  obtain ⟨x, h⟩ := hQ
  rw [hpc] at h
  simp only [FR] at h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨x, ?_⟩
  rw [h1, hpc]
  simp only [FR]
  exact ⟨a0, a1, by rw [hm]; exact a2, by rw [hm]; exact a3, by rw [hm]; exact a4, hr⟩

theorem qbk (c : St) (t : Nat) (hpc : c.pc = 54) (ht : t = 52) (hQ : QR c) : QR { c with pc := c.pc - t } := by
  obtain ⟨x, h⟩ := hQ
  rw [hpc] at h
  simp only [FR] at h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨x - 1, ?_⟩
  have e : c.pc - t = 2 := by omega
  show FR (c.pc - t) (x - 1) _
  rw [e]
  simp only [FR]
  exact ⟨by omega, by omega, a2⟩
-- END QC
def eR : Nat := 2 + bodyR.size
def κR : Nat → FSt → SirZT.W := fun _ _ => encode (some 0)
theorem fn_deepR (z : Int) (hz0 : 0 ≤ z) (hz1 : z ≤ 1000) (s : St) (hs : s.pc = 0) (hr : s.r 0 = encode (some z)) :
    ∃ s' m, PathS P2R (StopLen (0 + 1 + [asR0].length + (loopCode novR0 tgtR cR vR [asR0] (0 + 1 + [asR0].length)).size) s.stk.length) m s s' ∧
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
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR P2R 0
    (fun _ _ => False) 
    cR vR [asR0] (by simp [cR, SirZT.Cn.lits, SirZT.E.lits]; omega) (by simp [cR, Cn.maxVar, SirZT.E.maxVar])
    (by simp [vR, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asR0, sub1, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    0 rfl rfl (fun k x h => by simpa [P2R, bodyR] using h)
    (fun n f vs s0 hf hpc hl ha hr hreg hns hdm => hdm.elim)
    (fun vs => match vs with | [some w] => w.toNat | _ => 0) (fun vs => ∃ w, vs = [some w] ∧ 0 ≤ w ∧ w ≤ 1000)
    (fun vs => (match vs with | [some w] => w.toNat | _ => 0) + 1)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        exact LDom_val w w.toNat w h0 (Int.le_refl _) h1 rfl)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        simp only [Φr, if_pos h0]
        exact (LΦ_val w.toNat w h0 h1 rfl).symm)
  obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := this [some z] s hs rfl (by intro w hw; simp at hw; subst hw; exact ⟨z, rfl⟩)
    (by intro w hw; simp at hw; subst hw; intro y hy; cases hy; omega)
    (by intro j hj; simp at hj; subst hj; simpa using hr) ⟨z, rfl, hz0, hz1⟩
  exact ⟨s', m, hp, h1, by simpa [Φr, hz0] using h2, h3, h4, h5⟩


theorem hG_R : ∀ k x, bodyR[k]? = some x → P2R[2 + k]? = some x := by
  intro k x h
  have hk : k < bodyR.size := Classical.byContradiction fun hh => by
    rw [Array.getElem?_eq_none (by omega)] at h; cases h
  have := fG_body 1 bodyR k hk
  have e : 1 + 1 + k = 2 + k := by omega
  rw [e] at this
  show (fcodeG 1 bodyR)[2 + k]? = some x
  rw [this]
  rw [Array.getElem?_eq_getElem hk] at h
  simpa using h


def GoodR (c : St) : Prop := (c.lr = 30 ∨ c.lr = 58) ∧ (∀ fr ∈ c.stk, fr.2 = 30 ∨ fr.2 = 58)

def okIR (k : Nat) : I2 → Bool
  | .bl _ => decide (k + 1 = 30) || decide (k + 1 = 58)
  | _ => true

theorem good_stepR (i : I2) (k : Nat) (h : okIR k i = true) (c : St) (hc : GoodR c) (hk : c.pc = k) : GoodR (step2 i c) := by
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
    simp [okIR] at h
    exact ⟨by simp [step2]; omega, by simpa [step2] using h2⟩
  | ret => exact ⟨by simpa [step2] using h1, by simpa [step2] using h2⟩
  | bk t => exact ⟨h1, h2⟩
  | jmp t => exact ⟨h1, h2⟩
  | alloca => exact ⟨h1, h2⟩
  | sto a j => exact ⟨h1, h2⟩
  | ldo d j => exact ⟨h1, h2⟩

def allOKR : Bool := (List.range P2R.size).all (fun k => match P2R[k]? with | some i => okIR k i | none => false)
theorem allOKR_t : allOKR = true := by decide +kernel
/-- 枠の積みの不変条件: 空なら関数の後ろ(`pc ≥ 57`)で、`pc = 57` なら `lr = 58`。空でなければ一番下の枠の戻り先は 58 -/
def Good2R (c : St) : Prop :=
  GoodR c ∧ (c.stk = [] → 57 ≤ c.pc ∧ (c.pc = 57 → c.lr = 58)) ∧ (c.stk ≠ [] → (c.stk.getLast?.map Prod.snd = some 58))

def okSR (k : Nat) : I2 → Bool
  | .leave => decide (k = 56)
  | .ret => decide (k = 57)
  | _ => decide (k < 57)

theorem good2_stepR (i : I2) (k : Nat) (h1 : okIR k i = true) (h2 : okSR k i = true) (c : St) (hc : Good2R c) (hk : c.pc = k) :
    Good2R (step2 i c) := by
  obtain ⟨hg, hs1, hs2⟩ := hc
  have hg' := good_stepR i k h1 c hg hk
  have hne : ∀ (j : Nat), k < 57 → c.stk ≠ [] := fun j hj e => by have := (hs1 e).1; omega
  cases i with
  | leave =>
    simp only [okSR, decide_eq_true_eq] at h2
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
    simp only [okSR, decide_eq_true_eq] at h2
    refine ⟨hg', fun hr => ?_, fun hr => ?_⟩
    · have hr' : c.stk = [] := hr
      have := hs1 hr'
      have hl := this.2 (by omega)
      show 57 ≤ c.lr ∧ (c.lr = 57 → _)
      omega
    · exact hs2 hr
  | enter =>
    simp only [okSR, decide_eq_true_eq] at h2
    have hn := hne 0 (by omega)
    refine ⟨hg', fun hr => by simp [step2] at hr, fun _ => ?_⟩
    have := hs2 hn
    cases hs : c.stk with
    | nil => exact absurd hs hn
    | cons r1 rs => rw [hs] at this; simpa [step2, hs, List.getLast?_cons_cons] using this
  | base x =>
    simp only [okSR, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    have hl := step_ls x c
    refine ⟨hg', fun hr => absurd (by have hr' : (step x c).stk = [] := hr; rw [hl.2] at hr'; exact hr') hn, fun _ => ?_⟩
    show (step x c).stk.getLast?.map Prod.snd = some 58
    rw [hl.2]; exact hs2 hn
  | bl t =>
    simp only [okSR, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    refine ⟨hg', fun hr => absurd hr hn, fun _ => ?_⟩
    exact hs2 hn
  | bk t =>
    simp only [okSR, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | jmp t =>
    simp only [okSR, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | alloca =>
    simp only [okSR, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | sto a j =>
    simp only [okSR, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | ldo d j =>
    simp only [okSR, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩

def allOKSR : Bool := (List.range P2R.size).all (fun k => match P2R[k]? with | some i => okSR k i | none => false)
theorem allOKSR_t : allOKSR = true := by decide +kernel

theorem good2_reachR {s t : St} (hs : Good2R s) (h : Steps2 P2R s t) : Good2R t := by
  induction h with
  | refl s => exact hs
  | step s s2 hlt _ ih =>
    refine ih (good2_stepR _ s.pc ?_ ?_ s hs rfl)
    · have := (List.all_eq_true.mp allOKR_t) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using this
    · have := (List.all_eq_true.mp allOKSR_t) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using this

def s0R (z : Int) : St := { r := fun _ => 0, m := fun j => if j = 0 then encode (some z) else 0, z := false, n := false, v := false, pc := 2, lr := 58, stk := [(fun _ => 0, 58)] }

theorem good2_s0R (z : Int) : Good2R (s0R z) := by
  refine ⟨⟨by simp [s0R], ?_⟩, fun h => absurd h (by simp [s0R]), fun _ => ?_⟩
  · intro fr hfr; simp [s0R] at hfr; subst hfr; simp
  · simp [s0R, List.getLast?]
theorem P2R_leave : P2R[56]? = some I2.leave := by decide +kernel
theorem P2R_ret : P2R[57]? = some I2.ret := by decide +kernel
theorem P2R_get (p : Nat) (h : p < P2R.size) (i : I2) (h' : P2R[p]? = some i) : P2R[p] = i := by
  rw [Array.getElem?_eq_getElem h] at h'; simpa using h'


/-- 出口 `pc = 56` に深さ 1 で着いた状態から先へ進んで再び `pc = 56` にいるなら、動いていない(`leave`・`ret` で関数の外へ出る) -/
theorem arrive_uniqueR {s'' s' : St} (hg : Good2R s'') (hpc : s''.pc = 56) (hlen : s''.stk.length ≤ 1)
    (h : Steps2 P2R s'' s') (hp' : s'.pc = 56) : s' = s'' := by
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
    have e0 := P2R_get _ hlt I2.leave (by rw [hpc]; exact P2R_leave)
    rw [e0] at h1
    have e1 : step2 I2.leave s'' = { s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } := by
      obtain ⟨m0, l0⟩ := fr; simp [step2, hfr]
    rw [e1] at h1
    cases h1 with
    | refl => simp at hp'; omega
    | step _ _ hlt2 h2 =>
      have hh : (({ s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } : St)).pc = 57 := by simp [hpc]
      have e2 := P2R_get _ hlt2 I2.ret (by rw [hh]; exact P2R_ret)
      rw [e2] at h2
      cases h2 with
      | refl => simp [step2, h42] at hp'
      | step _ _ hlt3 _ => simp [step2, h42, P2R_size] at hlt3


theorem hreal_genR (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ s', (∃ k, PathS P2R (StopLen eR (s0R z).stk.length) k (s0R z) s') ∧ s'.pc = eR ∧ s'.r 0 = encode (some 0) ∧ s'.stk = (s0R z).stk := by
  have hM := M_big
  have hb : eR = 0 + 1 + [asR0].length + (loopCode novR0 tgtR cR vR [asR0] (0 + 1 + [asR0].length)).size := by
    simp [eR, bodyR]
  obtain ⟨s', hst, hpc, hr, hstk⟩ := loop_ok_deep novR0 Φr
    (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z.toNat else False)
    (StopLen eR 0)
    (fun f vs _ => by
      cases vs with
      | nil => intro w h; simp [Φr] at h
      | cons a t => cases t with
        | cons _ _ => intro w h; simp [Φr] at h
        | nil => cases a with
          | none => intro w h; simp [Φr] at h
          | some y => intro w h; simp only [Φr] at h; split at h <;> simp at h <;> subst h <;> omega)
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR P2R
    (fun f vs s hpc hl ha hin hreg hns hdom => by
      by_cases hf : f = 0
      · simp only [hf, if_true] at hdom
        obtain ⟨⟨w, rfl, hw0, hw1⟩, _⟩ := hdom
        have hs0 : s.pc = 0 := by simpa [tgtR] using hpc
        obtain ⟨s', m, hp, a1, a2, a3, a4, a5⟩ := fn_deepR w hw0 hw1 s hs0 (by simpa using hreg 0 (by simp))
        refine ⟨s', ⟨m, PathS.mono (fun u hu => ?_) hp⟩, a1, ?_, a3, a4, a5⟩
        · rw [← hb]; exact StopLen.mono (Nat.zero_le _) u hu
        · rw [a2]; simp [Φr, hw0]
      · simp [hf] at hdom)
    cR vR [asR0] (by simp [cR, SirZT.Cn.lits, SirZT.E.lits]; omega) (by simp [cR, Cn.maxVar, SirZT.E.maxVar])
    (by simp [vR, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asR0, sub1, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    2 (fun k x h => by simpa [bodyR] using hG_R k x h)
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
        | some y => exact ⟨y, rfl⟩) (s0R z)
    (LDom_val z z.toNat z h0 (Int.le_refl _) h1 rfl) rfl
    (fun u hu hu' => by
      have : u.stk.length = 1 := by rw [hu]; rfl
      have h2 := hu'.2; omega)
    (fun j hj => by
      simp at hj; subst hj; simp [s0R, envOf])
  have hst2 := hst.toSteps2
  have hlen : s'.stk.length ≤ 1 := by rw [hstk]; simp [s0R]
  have hpc' : s'.pc = eR := by rw [hpc]; simp [eR, bodyR]
  obtain ⟨k, s'', hp, hpc2, hr2⟩ := pathS_of_steps2_hit (Stp := StopLen eR 1) hst2 ⟨hpc', hlen⟩
  have hg := good2_reachR (good2_s0R z) hp.toSteps2
  have he : eR = 56 := by decide +kernel
  have hu : s' = s'' := arrive_uniqueR hg (by rw [← he]; exact hpc2.1) hpc2.2 hr2 (by rw [hpc', he])
  subst hu
  have e : (s0R z).stk.length = 1 := by simp [s0R]
  refine ⟨s', ⟨k, by rw [e]; exact hp⟩, hpc', ?_, hstk⟩
  rw [hr]
  have := LΦ_val z.toNat z h0 h1 rfl
  rw [this]

def f0R (z : Int) : FSt := { r := (s0R z).r, m := (s0R z).m, n := false, z := false, c := false, v := false, pc := 0 }
def itemsR : List SirZF.Item := [.lab 1] ++ [.ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 7, .ins (emb (I.movi 0 0)), .bL 55, .lab 7, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 14, .ins (emb (I.mov 0 9)), .lab 14, .ins (emb (I.str 0 1)), .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 22, .ins (emb (I.mov 0 9)), .lab 22, .ins (emb (I.str 0 2)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 2)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 30, .ins (emb (I.ldr 0 2)), .ins (FI.call 0), .bL 31, .lab 30, .ins (emb (I.movz 0)), .lab 31, .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 1)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 9 13)), .bcL (embC .ne) 38, .ins (emb (I.mov 0 10)), .bL 46, .lab 38, .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 42, .ins (emb (I.mov 0 9)), .bL 46, .lab 42, .ins (emb (I.adds 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 46, .ins (emb (I.mov 0 9)), .lab 46, .ins (emb (I.str 0 1)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 1)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 54, .ins (emb (I.ldr 9 1)), .ins (emb (I.str 9 0)), .bL 1, .lab 54, .ins (emb (I.movz 0)), .lab 55]

theorem hκ_R : ArgDepA (fun _ => 1) κR := fun _ _ _ _ => rfl

theorem bl_t {p : Nat} {t : Int} (h : P2R[p]? = some (I2.bl t)) : t = -(p : Int) := by
  have := (List.all_eq_true.mp blOKR_t) p (List.mem_range.mpr (P2R_idx h))
  rw [h] at this; simp at this; exact this.1

theorem hC_R (s0 : St) (q : Array LC) (hsz : q.size = bodyR.size) :
    CallContractS (fun c => Steps2 P2R s0 c ∧ c.stk = s0.stk ∧ QR c) κR P2R 2 q (StopLen (2 + q.size) s0.stk.length) := by
  intro j h id t hq' hP s hI hpc
  have h27 : s.pc = 29 := by rw [hpc]; exact bl_at hP
  have ht : t = -((2 + j : Nat) : Int) := bl_t hP
  obtain ⟨x, hF⟩ := hI.2.2
  rw [h27] at hF
  simp only [FR] at hF
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hF
  have hst : (step2 (.bl t) s).pc = 0 := by
    show (Int.ofNat s.pc + t).toNat = 0
    rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
  have hbr : (step2 (.bl t) s).r 0 = encode (some (x - 1)) := a5
  obtain ⟨s'', m, hp, h1, h2, h3, h4, h5⟩ := fn_deepR (x - 1) (by omega) (by omega) (step2 (.bl t) s) hst hbr
  have hlr : (step2 (.bl t) s).lr = 2 + j + 1 := by simp [step2, hpc]
  refine ⟨m, s'', ?_, by rw [h1, hlr], by rw [h2]; rfl, h3, h5⟩
  have hstk : (step2 (.bl t) s).stk = s0.stk := hI.2.1
  have e1 : (0 + 1 + [asR0].length + (loopCode novR0 tgtR cR vR [asR0] (0 + 1 + [asR0].length)).size) = 2 + q.size := by
    rw [hsz]; simp [bodyR]
  rw [hstk, e1] at hp
  exact hp

/-- **一般の入力**: `0 ≤ z ≤ 1000` の任意の `z` で、`g x = if x ≤ 0 then 0 else g ((x-1) + g (x-1))`(呼びの引数 `x-1` が定数でない)の実機の走り(枠の底の戻り先 58)と、Python が出した命令列 `itemsR` の抽象機械が同じ `x0` で止まる -/
theorem loop_exampleR (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ g, HaltsK κR itemsR (f0R z) g ∧ g.r 0 = encode (LΦ Φr cR vR [asR0] (z.toNat + 1) (envOf [some z])) := by
  have hs : (toLCs idX 2 bodyR).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idX 2 bodyR with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsR q = true := by
    have : (match toLCs idX 2 bodyR with | some q => labOKbL itemsR q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idX 2 bodyR with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyR.size := by
    have : (match toLCs idX 2 bodyR with | some q => decide (q.size = bodyR.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  rw [LΦ_val z.toNat z h0 h1 rfl]
  obtain ⟨s', hpath, hpc, hr, hstk⟩ := hreal_genR z h0 h1
  have hq51 : q.size = 54 := by rw [hsz]; exact bodyR_size
  have he : 2 + q.size = eR := by rw [hsz]; rfl
  refine loop_real_chkL3 κR (fun _ => 1) (fun _ => by decide) hκ_R P2R 2 q
    (embedL_of_toLCs idX P2R bodyR 2 q hq hG_R) hF (s0R z) QR ⟨z, by
      show FR 2 z (s0R z)
      simp only [FR]; exact ⟨h0, h1, by simp [s0R]⟩⟩ (fun c x _ _ _ => (step_ls x c).2)
    (fun c x hge hlt hP hQ => qbase c x hge (by omega) hP hQ)
    (fun c t hge hlt hP hQ => by
      have := (List.all_eq_true.mp bkOKR_t) c.pc (List.mem_range.mpr (P2R_idx hP))
      rw [hP] at this; simp at this
      exact qbk c t this.1 this.2 hQ)
    (fun c c'' id t hge hlt hq' hP hQ hpc hr hm hk => qcall c c'' (bl_at hP) hQ hpc hr hm)
    (hC_R (s0R z) q hsz)
    itemsR hL (autoDL q) hD.1 hD.2 (by simp [s0R]) (encode (some 0)) s'
    ⟨by rw [he]; exact hpath, by rw [he]; exact hpc, hr, hstk⟩ (f0R z) ?_ rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end SirZBody

#print axioms SirZBody.loop_exampleR
#print axioms SirZBody.loop_real_chkL3
