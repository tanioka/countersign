import SirZLoopX
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (21): 自分への非末尾呼び(引数が定数でない)の実機の実例(SirZLoopY)

`g x = if x ≤ 0 then 0 else g ((x - 1) + g (x - 1))`。呼びの所の引数 `x - 1` が定義域(`0 ≤ x - 1 ≤ 999`)にあることを、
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

theorem enc_zero : encode (some (0:Int)) = (0 : SirZAsm.W) := by simp [encode]

theorem enc_eq0 (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : decide (encode (some a) = (0 : SirZAsm.W)) = decide (a = 0) := by
  rw [← enc_zero]; exact decide_eq_decide.mpr (enc_inj a 0 h1 h2 (by omega) (by omega))

theorem enc_eq0_iff (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : encode (some a) = (0 : SirZAsm.W) ↔ a = 0 := by
  rw [← enc_zero]; exact enc_inj a 0 h1 h2 (by omega) (by omega)

theorem enc_zero' : (0#64 : SirZAsm.W) = encode (some (0:Int)) := by simp [encode]
theorem enc_lit1 : (1#64 : SirZAsm.W) = encode (some (1:Int)) := by simp [encode]

theorem enc_dec_eq (a b : Int) (ha1 : -1000 ≤ a) (ha2 : a ≤ 1000) (hb1 : -1000 ≤ b) (hb2 : b ≤ 1000) :
    decide (encode (some a) = encode (some b)) = decide (a = b) :=
  decide_eq_decide.mpr (enc_inj a b ha1 ha2 hb1 hb2)

theorem enc_dec_niche (a : Int) (h1 : -1000 ≤ a) (h2 : a ≤ 1000) : decide (encode (some a) = NICHE) = false := by
  simp [enc_ne_niche a h1 h2]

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
  | 12, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false ∧ c.n = false ∧ c.v = false)
  | 13, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 14, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 15, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 16, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 17, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 18, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 19, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 20, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 21, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 22, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 23, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 24, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 25, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 26, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 27, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((1:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 28, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))))
  | 29, x, c => False
  | 30, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))))
  | 31, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 10 = encode (some ((0:Int))))
  | 32, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))))
  | 33, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE)
  | 34, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 35, x, c => False
  | 36, x, c => False
  | 37, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 38, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 39, x, c => False
  | 40, x, c => False
  | 41, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 42, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 43, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some ((0:Int))) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 44, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 45, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 46, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 47, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = decide ((x - 1) = 0) ∧ c.n = false ∧ c.v = false)
  | 48, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 49, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 50, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 51, x, c => (1 ≤ x ∧ x ≤ 1000 ∧ c.m 0 = encode (some (x - 1)) ∧ c.m 1 = encode (some (x - 1)) ∧ c.m 2 = encode (some (x - 1)) ∧ c.r 0 = encode (some (x - 1)) ∧ c.r 9 = encode (some (x - 1)) ∧ c.r 10 = encode (some ((0:Int))) ∧ c.r 13 = NICHE ∧ c.z = false)
  | 52, x, c => False
  | 53, x, c => True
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

theorem qs_7 (c : St) (x : Int) (hk : c.pc = 7) (h : FR 7 x c) : ∃ x', FR (step (I.b 46) c).pc x' (step (I.b 46) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.b 46) c).pc = 53 := by simp [step, hk]; try omega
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

theorem qs_11 (c : St) (x : Int) (hk : c.pc = 11) (h : FR 11 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 12 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_12 (c : St) (x : Int) (hk : c.pc = 12) (h : FR 12 x c) : ∃ x', FR (step (I.subs 9 9 10) c).pc x' (step (I.subs 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.subs 9 9 10) c).pc = 13 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_13 (c : St) (x : Int) (hk : c.pc = 13) (h : FR 13 x c) : ∃ x', FR (step (I.csel 0 13 9 Cond.vs) c).pc x' (step (I.csel 0 13 9 Cond.vs) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.csel 0 13 9 Cond.vs) c).pc = 14 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_14 (c : St) (x : Int) (hk : c.pc = 14) (h : FR 14 x c) : ∃ x', FR (step (I.str 0 1) c).pc x' (step (I.str 0 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 1) c).pc = 15 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_15 (c : St) (x : Int) (hk : c.pc = 15) (h : FR 15 x c) : ∃ x', FR (step (I.ldr 0 0) c).pc x' (step (I.ldr 0 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 0 0) c).pc = 16 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_16 (c : St) (x : Int) (hk : c.pc = 16) (h : FR 16 x c) : ∃ x', FR (step (I.mov 9 0) c).pc x' (step (I.mov 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 9 0) c).pc = 17 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_17 (c : St) (x : Int) (hk : c.pc = 17) (h : FR 17 x c) : ∃ x', FR (step (I.movi 10 (1)) c).pc x' (step (I.movi 10 (1)) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movi 10 (1)) c).pc = 18 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_18 (c : St) (x : Int) (hk : c.pc = 18) (h : FR 18 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 19 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_19 (c : St) (x : Int) (hk : c.pc = 19) (h : FR 19 x c) : ∃ x', FR (step (I.subs 9 9 10) c).pc x' (step (I.subs 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.subs 9 9 10) c).pc = 20 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_20 (c : St) (x : Int) (hk : c.pc = 20) (h : FR 20 x c) : ∃ x', FR (step (I.csel 0 13 9 Cond.vs) c).pc x' (step (I.csel 0 13 9 Cond.vs) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.csel 0 13 9 Cond.vs) c).pc = 21 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_21 (c : St) (x : Int) (hk : c.pc = 21) (h : FR 21 x c) : ∃ x', FR (step (I.str 0 2) c).pc x' (step (I.str 0 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 2) c).pc = 22 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_22 (c : St) (x : Int) (hk : c.pc = 22) (h : FR 22 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 23 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_23 (c : St) (x : Int) (hk : c.pc = 23) (h : FR 23 x c) : ∃ x', FR (step (I.ldr 9 2) c).pc x' (step (I.ldr 9 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 2) c).pc = 24 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_24 (c : St) (x : Int) (hk : c.pc = 24) (h : FR 24 x c) : ∃ x', FR (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 25 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_25 (c : St) (x : Int) (hk : c.pc = 25) (h : FR 25 x c) : ∃ x', FR (step (I.bc Cond.eq 4) c).pc x' (step (I.bc Cond.eq 4) c) := by
  simp only [FR] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.eq.holds c = true
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.eq 4) c).pc = 26 := by simp [step, hc, hk]
    rw [e]
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_26 (c : St) (x : Int) (hk : c.pc = 26) (h : FR 26 x c) : ∃ x', FR (step (I.ldr 0 2) c).pc x' (step (I.ldr 0 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 0 2) c).pc = 27 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_28 (c : St) (x : Int) (hk : c.pc = 28) (h : FR 28 x c) : ∃ x', FR (step (I.b 2) c).pc x' (step (I.b 2) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.b 2) c).pc = 30 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_29 (c : St) (x : Int) (hk : c.pc = 29) (h : FR 29 x c) : ∃ x', FR (step (I.movz 0) c).pc x' (step (I.movz 0) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_30 (c : St) (x : Int) (hk : c.pc = 30) (h : FR 30 x c) : ∃ x', FR (step (I.mov 10 0) c).pc x' (step (I.mov 10 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.mov 10 0) c).pc = 31 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_31 (c : St) (x : Int) (hk : c.pc = 31) (h : FR 31 x c) : ∃ x', FR (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 32 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_32 (c : St) (x : Int) (hk : c.pc = 32) (h : FR 32 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 33 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_33 (c : St) (x : Int) (hk : c.pc = 33) (h : FR 33 x c) : ∃ x', FR (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 34 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_34 (c : St) (x : Int) (hk : c.pc = 34) (h : FR 34 x c) : ∃ x', FR (step (I.bc Cond.ne 3) c).pc x' (step (I.bc Cond.ne 3) c) := by
  simp only [FR] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.ne.holds c = true
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.ne 3) c).pc = 37 := by simp [step, hc, hk]; try omega
    rw [e]
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega

theorem qs_35 (c : St) (x : Int) (hk : c.pc = 35) (h : FR 35 x c) : ∃ x', FR (step (I.mov 0 10) c).pc x' (step (I.mov 0 10) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_36 (c : St) (x : Int) (hk : c.pc = 36) (h : FR 36 x c) : ∃ x', FR (step (I.b 8) c).pc x' (step (I.b 8) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_37 (c : St) (x : Int) (hk : c.pc = 37) (h : FR 37 x c) : ∃ x', FR (step (I.cmpR 10 13) c).pc x' (step (I.cmpR 10 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 10 13) c).pc = 38 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_38 (c : St) (x : Int) (hk : c.pc = 38) (h : FR 38 x c) : ∃ x', FR (step (I.bc Cond.ne 3) c).pc x' (step (I.bc Cond.ne 3) c) := by
  simp only [FR] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.ne.holds c = true
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.ne 3) c).pc = 41 := by simp [step, hc, hk]; try omega
    rw [e]
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega

theorem qs_39 (c : St) (x : Int) (hk : c.pc = 39) (h : FR 39 x c) : ∃ x', FR (step (I.mov 0 9) c).pc x' (step (I.mov 0 9) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_40 (c : St) (x : Int) (hk : c.pc = 40) (h : FR 40 x c) : ∃ x', FR (step (I.b 4) c).pc x' (step (I.b 4) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

theorem qs_41 (c : St) (x : Int) (hk : c.pc = 41) (h : FR 41 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 42 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_42 (c : St) (x : Int) (hk : c.pc = 42) (h : FR 42 x c) : ∃ x', FR (step (I.adds 9 9 10) c).pc x' (step (I.adds 9 9 10) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.adds 9 9 10) c).pc = 43 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_43 (c : St) (x : Int) (hk : c.pc = 43) (h : FR 43 x c) : ∃ x', FR (step (I.csel 0 13 9 Cond.vs) c).pc x' (step (I.csel 0 13 9 Cond.vs) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.csel 0 13 9 Cond.vs) c).pc = 44 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_44 (c : St) (x : Int) (hk : c.pc = 44) (h : FR 44 x c) : ∃ x', FR (step (I.str 0 1) c).pc x' (step (I.str 0 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 0 1) c).pc = 45 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_45 (c : St) (x : Int) (hk : c.pc = 45) (h : FR 45 x c) : ∃ x', FR (step (I.movz 13) c).pc x' (step (I.movz 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.movz 13) c).pc = 46 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_46 (c : St) (x : Int) (hk : c.pc = 46) (h : FR 46 x c) : ∃ x', FR (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 47 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_47 (c : St) (x : Int) (hk : c.pc = 47) (h : FR 47 x c) : ∃ x', FR (step (I.cmpR 9 13) c).pc x' (step (I.cmpR 9 13) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.cmpR 9 13) c).pc = 48 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_48 (c : St) (x : Int) (hk : c.pc = 48) (h : FR 48 x c) : ∃ x', FR (step (I.bc Cond.eq 4) c).pc x' (step (I.bc Cond.eq 4) c) := by
  simp only [FR] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  by_cases hc : Cond.eq.holds c = true
  · exfalso
    simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hc
    try omega
  · refine ⟨x, ?_⟩
    have hca := hc
    try simp (disch := omega) [Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hca
    have e : (step (I.bc Cond.eq 4) c).pc = 49 := by simp [step, hc, hk]
    rw [e]
    simp only [FR]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, hca, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_49 (c : St) (x : Int) (hk : c.pc = 49) (h : FR 49 x c) : ∃ x', FR (step (I.ldr 9 1) c).pc x' (step (I.ldr 9 1) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.ldr 9 1) c).pc = 50 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_50 (c : St) (x : Int) (hk : c.pc = 50) (h : FR 50 x c) : ∃ x', FR (step (I.str 9 0) c).pc x' (step (I.str 9 0) c) := by
  refine ⟨x, ?_⟩
  have e : (step (I.str 9 0) c).pc = 51 := by simp [step, hk]; try omega
  rw [e]
  simp only [FR] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | omega | (simp (disch := omega) [step, St.set, St.flagsSub, cmpV, enc_zero', enc_lit1, Cond.holds, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, enc_sub, enc_add, enc_eq0_iff, enc_msb, enc_ssub_ov, enc_sadd_ov, enc_dec_eq, enc_dec_niche]; try (first | omega | exact enc_eq0_iff _ (by omega) (by omega))))

theorem qs_52 (c : St) (x : Int) (hk : c.pc = 52) (h : FR 52 x c) : ∃ x', FR (step (I.movz 0) c).pc x' (step (I.movz 0) c) := by
  have h' : False := by simpa [FR] using h
  exact h'.elim

def bodyR : Array I2 := loopCode novR0 tgtR cR vR [asR0] (0 + 1 + 1)
def P2R : Array I2 := fcodeG 1 bodyR
def QR (c : St) : Prop := ∃ x, FR c.pc x c
theorem bodyR_size : bodyR.size = 51 := by decide +kernel
theorem P2R_size : P2R.size = 55 := by decide +kernel
def blOKR : Bool := (List.range P2R.size).all (fun p => match P2R[p]? with
  | some (.bl t) => decide (t = -(p : Int) ∧ p = 27)
  | _ => true)
theorem blOKR_t : blOKR = true := by decide +kernel
def bkOKR : Bool := (List.range P2R.size).all (fun p => match P2R[p]? with
  | some (.bk t) => decide (p = 51 ∧ t = 49)
  | _ => true)
theorem bkOKR_t : bkOKR = true := by decide +kernel
theorem P2R_idx {p : Nat} {i : I2} (h : P2R[p]? = some i) : p < P2R.size := (Array.getElem?_eq_some_iff.mp h).1
theorem bl_at {p : Nat} {t : Int} (h : P2R[p]? = some (I2.bl t)) : p = 27 := by
  have := (List.all_eq_true.mp blOKR_t) p (List.mem_range.mpr (P2R_idx h))
  rw [h] at this; simp at this; exact this.2

theorem qbase (c : St) (x : I) (hge : 2 ≤ c.pc) (hlt : c.pc < 53) (hP : P2R[c.pc]? = some (I2.base x)) (hQ : QR c) : QR (step x c) := by
  obtain ⟨x0, h⟩ := hQ
  have hd : c.pc = 2 ∨ c.pc = 3 ∨ c.pc = 4 ∨ c.pc = 5 ∨ c.pc = 6 ∨ c.pc = 7 ∨ c.pc = 8 ∨ c.pc = 9 ∨ c.pc = 10 ∨ c.pc = 11 ∨ c.pc = 12 ∨ c.pc = 13 ∨ c.pc = 14 ∨ c.pc = 15 ∨ c.pc = 16 ∨ c.pc = 17 ∨ c.pc = 18 ∨ c.pc = 19 ∨ c.pc = 20 ∨ c.pc = 21 ∨ c.pc = 22 ∨ c.pc = 23 ∨ c.pc = 24 ∨ c.pc = 25 ∨ c.pc = 26 ∨ c.pc = 27 ∨ c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 30 ∨ c.pc = 31 ∨ c.pc = 32 ∨ c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 35 ∨ c.pc = 36 ∨ c.pc = 37 ∨ c.pc = 38 ∨ c.pc = 39 ∨ c.pc = 40 ∨ c.pc = 41 ∨ c.pc = 42 ∨ c.pc = 43 ∨ c.pc = 44 ∨ c.pc = 45 ∨ c.pc = 46 ∨ c.pc = 47 ∨ c.pc = 48 ∨ c.pc = 49 ∨ c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52 := by omega
  rcases hd with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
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
  · rw [hk] at hP h; have e : P2R[7]? = some (I2.base (I.b 46)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_7 c x0 hk h
  · rw [hk] at hP h; have e : P2R[8]? = some (I2.base (I.ldr 0 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_8 c x0 hk h
  · rw [hk] at hP h; have e : P2R[9]? = some (I2.base (I.mov 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_9 c x0 hk h
  · rw [hk] at hP h; have e : P2R[10]? = some (I2.base (I.movi 10 (1))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_10 c x0 hk h
  · rw [hk] at hP h; have e : P2R[11]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_11 c x0 hk h
  · rw [hk] at hP h; have e : P2R[12]? = some (I2.base (I.subs 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_12 c x0 hk h
  · rw [hk] at hP h; have e : P2R[13]? = some (I2.base (I.csel 0 13 9 Cond.vs)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_13 c x0 hk h
  · rw [hk] at hP h; have e : P2R[14]? = some (I2.base (I.str 0 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_14 c x0 hk h
  · rw [hk] at hP h; have e : P2R[15]? = some (I2.base (I.ldr 0 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_15 c x0 hk h
  · rw [hk] at hP h; have e : P2R[16]? = some (I2.base (I.mov 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_16 c x0 hk h
  · rw [hk] at hP h; have e : P2R[17]? = some (I2.base (I.movi 10 (1))) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_17 c x0 hk h
  · rw [hk] at hP h; have e : P2R[18]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_18 c x0 hk h
  · rw [hk] at hP h; have e : P2R[19]? = some (I2.base (I.subs 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_19 c x0 hk h
  · rw [hk] at hP h; have e : P2R[20]? = some (I2.base (I.csel 0 13 9 Cond.vs)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_20 c x0 hk h
  · rw [hk] at hP h; have e : P2R[21]? = some (I2.base (I.str 0 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_21 c x0 hk h
  · rw [hk] at hP h; have e : P2R[22]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_22 c x0 hk h
  · rw [hk] at hP h; have e : P2R[23]? = some (I2.base (I.ldr 9 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_23 c x0 hk h
  · rw [hk] at hP h; have e : P2R[24]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_24 c x0 hk h
  · rw [hk] at hP h; have e : P2R[25]? = some (I2.base (I.bc Cond.eq 4)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_25 c x0 hk h
  · rw [hk] at hP h; have e : P2R[26]? = some (I2.base (I.ldr 0 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_26 c x0 hk h
  · exfalso; rw [hk] at hP; have e : P2R[27]? = some (I2.bl (-27)) := by decide +kernel
    rw [e] at hP; cases hP
  · rw [hk] at hP h; have e : P2R[28]? = some (I2.base (I.b 2)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_28 c x0 hk h
  · rw [hk] at hP h; have e : P2R[29]? = some (I2.base (I.movz 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_29 c x0 hk h
  · rw [hk] at hP h; have e : P2R[30]? = some (I2.base (I.mov 10 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_30 c x0 hk h
  · rw [hk] at hP h; have e : P2R[31]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_31 c x0 hk h
  · rw [hk] at hP h; have e : P2R[32]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_32 c x0 hk h
  · rw [hk] at hP h; have e : P2R[33]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_33 c x0 hk h
  · rw [hk] at hP h; have e : P2R[34]? = some (I2.base (I.bc Cond.ne 3)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_34 c x0 hk h
  · rw [hk] at hP h; have e : P2R[35]? = some (I2.base (I.mov 0 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_35 c x0 hk h
  · rw [hk] at hP h; have e : P2R[36]? = some (I2.base (I.b 8)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_36 c x0 hk h
  · rw [hk] at hP h; have e : P2R[37]? = some (I2.base (I.cmpR 10 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_37 c x0 hk h
  · rw [hk] at hP h; have e : P2R[38]? = some (I2.base (I.bc Cond.ne 3)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_38 c x0 hk h
  · rw [hk] at hP h; have e : P2R[39]? = some (I2.base (I.mov 0 9)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_39 c x0 hk h
  · rw [hk] at hP h; have e : P2R[40]? = some (I2.base (I.b 4)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_40 c x0 hk h
  · rw [hk] at hP h; have e : P2R[41]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_41 c x0 hk h
  · rw [hk] at hP h; have e : P2R[42]? = some (I2.base (I.adds 9 9 10)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_42 c x0 hk h
  · rw [hk] at hP h; have e : P2R[43]? = some (I2.base (I.csel 0 13 9 Cond.vs)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_43 c x0 hk h
  · rw [hk] at hP h; have e : P2R[44]? = some (I2.base (I.str 0 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_44 c x0 hk h
  · rw [hk] at hP h; have e : P2R[45]? = some (I2.base (I.movz 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_45 c x0 hk h
  · rw [hk] at hP h; have e : P2R[46]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_46 c x0 hk h
  · rw [hk] at hP h; have e : P2R[47]? = some (I2.base (I.cmpR 9 13)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_47 c x0 hk h
  · rw [hk] at hP h; have e : P2R[48]? = some (I2.base (I.bc Cond.eq 4)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_48 c x0 hk h
  · rw [hk] at hP h; have e : P2R[49]? = some (I2.base (I.ldr 9 1)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_49 c x0 hk h
  · rw [hk] at hP h; have e : P2R[50]? = some (I2.base (I.str 9 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_50 c x0 hk h
  · exfalso; rw [hk] at hP; have e : P2R[51]? = some (I2.bk 49) := by decide +kernel
    rw [e] at hP; cases hP
  · rw [hk] at hP h; have e : P2R[52]? = some (I2.base (I.movz 0)) := by decide +kernel
    rw [e] at hP; cases hP; exact qs_52 c x0 hk h

theorem qcall (c c'' : St) (hpc : c.pc = 27) (hQ : QR c) (h1 : c''.pc = c.pc + 1) (hr : c''.r 0 = encode (some 0)) (hm : c''.m = c.m) : QR c'' := by
  obtain ⟨x, h⟩ := hQ
  rw [hpc] at h
  simp only [FR] at h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨x, ?_⟩
  rw [h1, hpc]
  simp only [FR]
  exact ⟨a0, a1, by rw [hm]; exact a2, by rw [hm]; exact a3, by rw [hm]; exact a4, hr⟩

theorem qbk (c : St) (t : Nat) (hpc : c.pc = 51) (ht : t = 49) (hQ : QR c) : QR { c with pc := c.pc - t } := by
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

end SirZBody
