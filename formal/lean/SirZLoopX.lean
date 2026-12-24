import SirZLoopW
import SirZLoopR
import SirZLoopP
open SirZT SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (20): 自分への非末尾呼びを持つループの実機の実例(SirZLoopX)

`g x = if x ≤ 0 then 0 else g ((x - 1) + g 0)`(自分への末尾呼びの引数の中に、定数の引数での自分への非末尾呼び)。
実機の列(`P2X = fcodeG 1 bodyX`)の呼び `bl 0` は関数の頭(自分自身)に戻る。
-/
namespace SirZBody

/-- `real_loop_returns_reachL` の「最初に着く」版: 出口の判定を `Stable` でなく、与えられた実機の走りが最初の到着(`PathS`)であることで行う(関数の `leave`・`ret` が出口の後ろにある形用)。 -/
theorem real_loop_returns_reachL2 (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : FwdL q) (s0 : St)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk) κ P2 a q (StopLen (a + q.size) s0.stk.length))
    (P : List Item) (hlab : LabOKL P q) (D : List (List RL)) (hD : DACL ar q D) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZT.W) (s' : St) (hreal : (∃ k, PathS P2 (StopLen (a + q.size) s0.stk.length) k s0 s') ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨k, hp⟩ := hreal.1
  have hpc : StopLen (a + q.size) s0.stk.length s' := ⟨hreal.2.1, by rw [hreal.2.2.2]; exact Nat.le_refl _⟩
  have hrun := real_run_loopS (StopLen (a + q.size) s0.stk.length) (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk) κ ar hκ P2 a q hE hF hC
    ?_ ?_ ?_ (fun c hc h => ⟨h, by rw [hc.2]; exact Nat.le_refl _⟩) s' hpc.1 hpc k s0 ⟨Steps2.refl s0, rfl⟩ (by omega) (by omega) hp
  · have hpc1 := hpc.1
    have hv : s'.r 0 = v := hreal.2.2.1
    exact loop_body_returns κ ar h8 hκ q P hlab D hD hD0 (relS a s0) (relS a s') v hrun (by simp [relS]; omega) hv
      (by simp [relS, hs0]) f hrel hf0
  · intro c x hge hlt hq hI
    have hEj := hE (c.pc - a) hlt
    have hx : q[c.pc - a] = LC.ic (IC.base x) := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only [show a + (c.pc - a) = c.pc by omega] at hEj
    exact ⟨hI.1.trans (Steps2.go' (.base x) c.pc rfl hEj (Steps2.refl _)), by rw [hbs c x hge hlt hq]; exact hI.2⟩
  · intro c t hge hlt hq hI
    have hEj := hE (c.pc - a) hlt
    have hx : q[c.pc - a] = LC.back t := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only [show a + (c.pc - a) = c.pc by omega] at hEj
    exact ⟨hI.1.trans (Steps2.go' (.bk t) c.pc rfl hEj (Steps2.refl _)), hI.2⟩
  · intro c c'' id t m hge hlt hq ht hI hp _ _ _ hk
    exact ⟨hI.1.trans (Steps2.go' (.bl t) c.pc rfl ht hp.toSteps2), by rw [hk]; exact hI.2⟩



theorem loop_real_chkL2 (κ : Nat → FSt → SirZT.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : fwdbL q = true) (s0 : St)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk) κ P2 a q (StopLen (a + q.size) s0.stk.length))
    (P : List Item) (hlab : labOKbL P q = true) (D : List (List RL)) (hD : dacbL ar q D = true) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZT.W) (s' : St) (hreal : (∃ k, PathS P2 (StopLen (a + q.size) s0.stk.length) k s0 s') ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v :=
  real_loop_returns_reachL2 κ ar h8 hκ P2 a q hE (fwdbL_sound q hF) s0 hbs hC P (labOKbL_sound P q hlab) D (dacbL_sound ar q D hD) hD0 hs0 v s' hreal f hrel hf0

def asX : SirZT.E := SirZT.E.op .add sub1 (SirZT.E.call1 0 (SirZT.E.lit 0))
def bodyX : Array I2 := loopCode novR0 tgtR cR vR [asX] (0 + 1 + 1)
def P2X : Array I2 := fcodeG 1 bodyX

theorem asX_val (z : Int) (h1 : 1 ≤ z) (h2 : z ≤ 1000) : sem2 Φr (envOf [some z]) asX = some (z - 1) := by
  have hM := M_big
  have e1 : clamp (z - 1) = some (z - 1) := by simp [clamp]; omega
  have e2 : clamp (1 : Int) = some 1 := by simp [clamp]; omega
  have e0 : clamp (0 : Int) = some 0 := by simp [clamp]; omega
  have e3 : clamp (z - 1 + 0) = some (z - 1) := by simp [clamp]; omega
  have hs := sub1_val z h1 h2
  simp only [asX, sem2, hs, callSem, List.all_cons, List.all_nil, Option.isSome_some, Bool.and_self, ite_true, Φr,
    show (0 : Int) ≤ 0 by omega, arith, arithInt, e3, e0]

theorem LΦ_valX : ∀ n (z : Int), 0 ≤ z → z ≤ 1000 → z.toNat = n → LΦ Φr cR vR [asX] (n + 1) (envOf [some z]) = some 0 := by
  intro n
  induction n with
  | zero =>
    intro z h0 h1 hz
    have : z = 0 := by omega
    subst this
    have := M_big
    simp [LΦ, cR_true 0 (by omega) (by omega), vR, sem2, clamp]; omega
  | succ n ih =>
    intro z h0 h1 hz
    have hz1 : 1 ≤ z := by omega
    have ih' := ih (z - 1) (by omega) (by omega) (by omega)
    rw [LΦ, if_neg (by rw [cR_false z hz1]; simp)]
    simp only [List.map_cons, List.map_nil, asX_val z hz1 h1, callSem, List.all_cons, List.all_nil, Option.isSome_some, Bool.and_self, ite_true]
    exact ih'

theorem LDom_valX (z0 : Int) : ∀ n (z : Int), 0 ≤ z → z ≤ z0 → z0 ≤ 1000 → z.toNat = n →
    LDom Φr (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z0.toNat else False)
      cR vR [asX] (n + 1) (envOf [some z]) := by
  intro n
  induction n with
  | zero =>
    intro z h0 h1 h2 hz
    have : z = 0 := by omega
    subst this
    refine ⟨fun _ => by simp [vR, Term], fun h => ?_⟩
    have := cR_true 0 (by omega) (by omega)
    simp [this] at h
  | succ n ih =>
    intro z h0 h1 h2 hz
    have hz1 : 1 ≤ z := by omega
    refine ⟨fun h => ?_, fun _ => ⟨?_, fun _ => ?_⟩⟩
    · have := cR_false z hz1
      rw [this] at h; cases h
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [asX, sub1, Term]
      refine ⟨⟨trivial, trivial⟩, trivial, fun _ => ?_⟩
      have hl : sem2 Φr (envOf [some z]) (SirZT.E.lit 0) = some 0 := by
        have := M_big
        simp [sem2, clamp]; omega
      rw [hl]
      simp only [ite_true]
      refine ⟨⟨0, rfl, by omega, by omega⟩, ?_⟩
      show (0 : Int).toNat < z0.toNat
      omega
    · simp only [List.map_cons, List.map_nil]
      rw [asX_val z hz1 (by omega)]
      exact ih (z - 1) (by omega) (by omega) h2 (by omega)

/-- 関数全体の走り(深さ版): `x0 = z`(0 ≤ z ≤ 1000)で頭に入ると、`StopLen e |stk|` に途中で当たらずに戻り先へ着き `x0 = 0` -/
theorem fn_deepX (z : Int) (hz0 : 0 ≤ z) (hz1 : z ≤ 1000) (s : St) (hs : s.pc = 0) (hr : s.r 0 = encode (some z)) :
    ∃ s' m, PathS P2X (StopLen (0 + 1 + [asX].length + (loopCode novR0 tgtR cR vR [asX] (0 + 1 + [asX].length)).size) s.stk.length) m s s' ∧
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
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR P2X 0
    (fun _ _ => False) 
    cR vR [asX] (by simp [cR, SirZT.Cn.lits, SirZT.E.lits]; omega) (by simp [cR, Cn.maxVar, SirZT.E.maxVar])
    (by simp [vR, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asX, sub1, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    0 rfl rfl (fun k x h => by simpa [P2X, bodyX] using h)
    (fun n f vs s0 hf hpc hl ha hr hreg hns hdm => hdm.elim)
    (fun vs => match vs with | [some w] => w.toNat | _ => 0) (fun vs => ∃ w, vs = [some w] ∧ 0 ≤ w ∧ w ≤ 1000)
    (fun vs => (match vs with | [some w] => w.toNat | _ => 0) + 1)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        exact LDom_valX w w.toNat w h0 (Int.le_refl _) h1 rfl)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        simp only [Φr, if_pos h0]
        exact (LΦ_valX w.toNat w h0 h1 rfl).symm)
  obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := this [some z] s hs rfl (by intro w hw; simp at hw; subst hw; exact ⟨z, rfl⟩)
    (by intro w hw; simp at hw; subst hw; intro y hy; cases hy; omega)
    (by intro j hj; simp at hj; subst hj; simpa using hr) ⟨z, rfl, hz0, hz1⟩
  exact ⟨s', m, hp, h1, by simpa [Φr, hz0] using h2, h3, h4, h5⟩

/-! ## 実機の走り(具体的な値): 関数の頭から `x0 = 2` で入る -/
def sinitX : St := { r := fun j => if j = 0 then encode (some 2) else 0, m := fun _ => 0, z := false, n := false, v := false, pc := 0, lr := P2X.size, stk := [] }
def s0X : St := exec P2X 2 sinitX

theorem pathS_exec (p : Array I2) (Stp : St → Prop) : ∀ (n : Nat) (s : St), (∀ i < n, ¬ Stp (exec p i s) ∧ (exec p i s).pc < p.size) →
    PathS p Stp n s (exec p n s) := by
  intro n
  induction n with
  | zero => intro s _; exact PathS.here s
  | succ n ih =>
    intro s h
    have h0 := h 0 (by omega)
    simp only [exec] at h0
    refine PathS.go n s _ h0.1 h0.2 ?_
    have : p[s.pc] = p.getD s.pc I2.ret := by simp [Array.getD, h0.2]
    rw [this]
    exact ih _ (fun i hi => by simpa [exec] using h (i + 1) (by omega))

def eX : Nat := 2 + bodyX.size

/-- 具体的な走りで見る事実: 最初に外(深さ 0 の関数の後ろ)へ着くのは 92 命令目で、そこで `x0 = 0`。それまでは `StopLen eX 1` に当たらず範囲内 -/
def firstOKX : Bool := (List.range 92).all (fun i => decide (¬ ((exec P2X i s0X).pc = eX ∧ (exec P2X i s0X).stk.length ≤ 1)) && decide ((exec P2X i s0X).pc < P2X.size))
theorem firstOKX_t : firstOKX = true := by decide +kernel
theorem endX_t : (exec P2X 92 s0X).pc = eX ∧ (exec P2X 92 s0X).stk.length ≤ 1 ∧ (exec P2X 92 s0X).r 0 = encode (some 0) := by
  decide +kernel
set_option maxRecDepth 200000 in
theorem endX_stk : (exec P2X 92 s0X).stk = s0X.stk := by with_unfolding_all rfl

def blOKX : Bool := (List.range P2X.size).all (fun p => match P2X[p]? with
  | some (.bl t) => decide (t = -(p : Int))
  | _ => true)
theorem blOKX_t : blOKX = true := by decide +kernel

def κX : Nat → FSt → SirZT.W := fun _ _ => encode (some 0)
def idX : Nat → Nat := fun _ => 0
def f0X : FSt := { r := s0X.r, m := s0X.m, n := s0X.n, z := s0X.z, c := false, v := s0X.v, pc := 0, iovf := s0X.iovf }
def itemsX : List SirZF.Item := [.lab 1, .ins (emb (I.ldr 9 0)), .ins (emb (I.movi 10 0)), .ins (emb (I.cmpR 9 10)), .bcL (embC .gt) 7, .ins (emb (I.movi 0 0)), .bL 41, .lab 7, .ins (emb (I.ldr 0 0)), .ins (emb (I.mov 9 0)), .ins (emb (I.movi 10 1)), .ins (emb (I.subs 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 14, .ins (emb (I.mov 0 9)), .lab 14, .ins (emb (I.str 0 1)), .ins (emb (I.movi 0 0)), .ins (FI.call 0), .ins (emb (I.mov 10 0)), .ins (emb (I.ldr 9 1)), .ins (emb (I.movz 13)), .ins (emb (I.cmpR 9 13)), .bcL (embC .ne) 24, .ins (emb (I.mov 0 10)), .bL 32, .lab 24, .ins (emb (I.cmpR 10 13)), .bcL (embC .ne) 28, .ins (emb (I.mov 0 9)), .bL 32, .lab 28, .ins (emb (I.adds 9 9 10)), .ins (emb (I.ccmpVc 9)), .ovL 32, .ins (emb (I.mov 0 9)), .lab 32, .ins (emb (I.str 0 1)), .ins (emb (I.movz 13)), .ins (emb (I.ldr 9 1)), .ins (emb (I.cmpR 9 13)), .bcL (embC .eq) 40, .ins (emb (I.ldr 9 1)), .ins (emb (I.str 9 0)), .bL 1, .lab 40, .ins (emb (I.movz 0)), .lab 41]

theorem hG_X : ∀ k x, bodyX[k]? = some x → P2X[2 + k]? = some x := by
  intro k x h
  have hk : k < bodyX.size := Classical.byContradiction fun hh => by
    rw [Array.getElem?_eq_none (by omega)] at h; cases h
  have := fG_body 1 bodyX k hk
  have e : 1 + 1 + k = 2 + k := by omega
  rw [e] at this
  show (fcodeG 1 bodyX)[2 + k]? = some x
  rw [this]
  rw [Array.getElem?_eq_getElem hk] at h
  simpa using h

/-- 到達可能状態の不変条件: 戻り先 `lr` とスタックの枠の戻り先は 18(呼びの次)か 44(関数の外)、呼びの所(17)では `x0 = 0` -/
def GoodX (c : St) : Prop :=
  (c.lr = 18 ∨ c.lr = 44) ∧ (∀ fr ∈ c.stk, fr.2 = 18 ∨ fr.2 = 44) ∧ (c.pc = 17 → c.r 0 = encode (some 0))

def okI (k : Nat) : I2 → Bool
  | .base (.bc _ t) => decide (k + t ≠ 17) && decide (k + 1 ≠ 17)
  | .base (.b t) => decide (k + t ≠ 17)
  | .base .bvsC => decide (k + 2 ≠ 17) && decide (k + 1 ≠ 17)
  | .base (.movi d n) => (decide (d = 0) && decide (n = 0)) || decide (k + 1 ≠ 17)
  | .base _ => decide (k + 1 ≠ 17)
  | .enter => decide (k + 1 ≠ 17)
  | .leave => decide (k + 1 ≠ 17)
  | .alloca => decide (k + 1 ≠ 17)
  | .sto _ _ => decide (k + 1 ≠ 17)
  | .ldo _ _ => decide (k + 1 ≠ 17)
  | .bl t => decide ((Int.ofNat k + t).toNat ≠ 17) && (decide (k + 1 = 18) || decide (k + 1 = 44))
  | .ret => true
  | .bk t => decide (k - t ≠ 17)
  | .jmp t => decide (t ≠ 17)

theorem good_step_base (x : I) (k : Nat) (h : okI k (.base x) = true) (c : St) (hc : GoodX c) (hk : c.pc = k) :
    GoodX (step x c) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hl := (step_ls x c)
  refine ⟨by rw [hl.1]; exact h1, by rw [hl.2]; exact h2, ?_⟩
  cases x with
  | movz d => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | mov d a => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | cmpR a b => simp [okI] at h; simp [step, St.flagsSub, hk]; intro e; omega
  | cmpI a n => simp [okI] at h; simp [step, St.flagsSub, hk]; intro e; omega
  | cmpAsr a b sh => simp [okI] at h; simp [step, St.flagsSub, hk]; intro e; omega
  | adds d a b => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | subs d a b => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | mul d a b => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | smulh d a b => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | sdiv d a b => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | msub d a b c' => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | csel d a b c' => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | bc cd t =>
    simp [okI] at h
    simp only [step]
    split
    · simp [hk]; intro e; omega
    · simp [hk]; intro e; omega
  | b t => simp [okI] at h; simp [step, hk]; intro e; omega
  | movi d n =>
    simp [okI] at h
    by_cases hd : d = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := hd
      simp [step, St.set, encode]
    · have : k + 1 ≠ 17 := by
        rcases h with h | h <;> first | omega | exact absurd h hd
      simp [step, St.set, hk]; intro e; omega
  | str a k' => simp [okI] at h; simp [step, hk]; intro e; omega
  | ldr d k' => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | neg d a => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | ccmpVc a => simp [okI] at h; simp only [step]; split <;> simp [St.flagsSub, hk] <;> intro e <;> omega
  | ccmpEq a => simp [okI] at h; simp only [step]; split <;> simp [St.flagsSub, hk] <;> intro e <;> omega
  | bvsC => simp [okI] at h; simp only [step]; split <;> simp [St.set, hk] <;> intro e <;> omega
  | adrpI => simp [okI] at h; simp [step, St.set, hk]; intro e; omega
  | strF => simp [okI] at h; simp [step, hk]; intro e; omega
  | minG => simp [okI] at h; simp [step, St.set, hk]; intro e; omega

theorem good_step (i : I2) (k : Nat) (h : okI k i = true) (c : St) (hc : GoodX c) (hk : c.pc = k) : GoodX (step2 i c) := by
  cases i with
  | base x => exact good_step_base x k h c hc hk
  | enter =>
    obtain ⟨h1, h2, h3⟩ := hc
    simp [okI] at h
    refine ⟨by simpa [step2] using h1, ?_, by simp [step2, hk]; intro e; omega⟩
    intro fr hfr
    simp only [step2, List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · exact h1
    · exact h2 fr hfr
  | leave =>
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [okI, decide_eq_true_eq, ne_eq] at h
    cases hs : c.stk with
    | nil =>
      have e : step2 I2.leave c = { c with pc := c.pc + 1 } := by simp [step2, hs]
      rw [e]
      refine ⟨h1, fun fr hfr => ?_, fun e' => ?_⟩
      · exact absurd hfr (by simp [hs])
      · exfalso; simp at e'; omega
    | cons fr rest =>
      have hf := h2 fr (by rw [hs]; simp)
      have e : step2 I2.leave c = { c with pc := c.pc + 1, m := fr.1, lr := fr.2, stk := rest } := by
        obtain ⟨m0, l0⟩ := fr; simp [step2, hs]
      rw [e]
      refine ⟨hf, fun x hx => h2 x (by rw [hs]; exact List.mem_cons_of_mem _ hx), fun e' => ?_⟩
      exfalso; simp at e'; omega
  | bl t =>
    obtain ⟨h1, h2, h3⟩ := hc
    simp [okI] at h
    refine ⟨by simp [step2]; omega, by simpa [step2] using h2, ?_⟩
    simp [step2, hk]; intro e; omega
  | ret =>
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨by simpa [step2] using h1, by simpa [step2] using h2, ?_⟩
    simp [step2]; intro e; omega
  | bk t => obtain ⟨h1, h2, h3⟩ := hc; simp [okI] at h; refine ⟨h1, h2, ?_⟩; simp [step2, hk]; intro e; omega
  | jmp t => obtain ⟨h1, h2, h3⟩ := hc; simp [okI] at h; refine ⟨h1, h2, ?_⟩; simp [step2]; intro e; omega
  | alloca => obtain ⟨h1, h2, h3⟩ := hc; simp [okI] at h; refine ⟨h1, h2, ?_⟩; simp [step2, hk]; intro e; omega
  | sto a j => obtain ⟨h1, h2, h3⟩ := hc; simp [okI] at h; refine ⟨h1, h2, ?_⟩; simp [step2, hk]; intro e; omega
  | ldo d j => obtain ⟨h1, h2, h3⟩ := hc; simp [okI] at h; refine ⟨h1, h2, ?_⟩; simp [step2, hk]; intro e; omega

def allOKX : Bool := (List.range P2X.size).all (fun k => match P2X[k]? with | some i => okI k i | none => false)
theorem allOKX_t : allOKX = true := by decide +kernel

theorem good_reach {s t : St} (hs : GoodX s) (h : Steps2 P2X s t) : GoodX t := by
  induction h with
  | refl s => exact hs
  | step s s2 hlt _ ih =>
    refine ih (good_step _ s.pc ?_ s hs rfl)
    have := (List.all_eq_true.mp allOKX_t) s.pc (List.mem_range.mpr hlt)
    rw [Array.getElem?_eq_getElem hlt] at this
    simpa using this

theorem good_s0X : GoodX s0X := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro fr hfr
  have h42 : (s0X.stk.map Prod.snd) = [44] := by decide +kernel
  have := List.mem_map_of_mem (f := Prod.snd) hfr
  rw [h42] at this
  simp at this
  exact Or.inr this

def blPosX : Bool := (List.range P2X.size).all (fun p => match P2X[p]? with
  | some (.bl _) => decide (p = 17)
  | _ => true)
theorem blPosX_t : blPosX = true := by decide +kernel

theorem hC_X (s0 : St) (hs0 : GoodX s0) (q : Array LC) (hq : toLCs idX 2 bodyX = some q) (hsz : q.size = bodyX.size) :
    CallContractS (fun c => Steps2 P2X s0 c ∧ c.stk = s0.stk) κX P2X 2 q (StopLen (2 + q.size) s0.stk.length) := by
  intro j h id t hq' hP s hI hpc
  have h16 : s.pc = 17 := by
    have := (List.all_eq_true.mp blPosX_t) (2 + j) (List.mem_range.mpr (Classical.byContradiction fun hh => by
      rw [Array.getElem?_eq_none (by simp [P2X, fcodeG, bodyX] at hh ⊢; omega)] at hP; cases hP))
    rw [hP] at this
    simpa [hpc] using this
  have hr0 : s.r 0 = encode (some 0) := (good_reach hs0 hI.1).2.2 h16
  have ht : t = -((2 + j : Nat) : Int) := by
    have := (List.all_eq_true.mp blOKX_t) (2 + j) (List.mem_range.mpr (Classical.byContradiction fun hh => by
      rw [Array.getElem?_eq_none (by simp [P2X, fcodeG, bodyX] at hh ⊢; omega)] at hP; cases hP))
    rw [hP] at this
    simpa using this
  have hst : (step2 (.bl t) s).pc = 0 := by
    show (Int.ofNat s.pc + t).toNat = 0
    rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
  have hbr : (step2 (.bl t) s).r 0 = encode (some 0) := hr0
  obtain ⟨s'', m, hp, h1, h2, h3, h4, h5⟩ := fn_deepX 0 (by omega) (by omega) (step2 (.bl t) s) hst hbr
  have hlr : (step2 (.bl t) s).lr = 2 + j + 1 := by simp [step2, hpc]
  refine ⟨m, s'', ?_, by rw [h1, hlr], by rw [h2]; rfl, h3, h5⟩
  have hstk : (step2 (.bl t) s).stk = s0.stk := hI.2
  have e1 : (0 + 1 + [asX].length + (loopCode novR0 tgtR cR vR [asX] (0 + 1 + [asX].length)).size) = 2 + q.size := by
    rw [hsz]; simp [bodyX]
  rw [hstk, e1] at hp
  exact hp

/-- 枠の積みの不変条件: 空なら関数の後ろ(`pc ≥ 43`)で、`pc = 43` なら `lr = 44`。空でなければ一番下の枠の戻り先は 44 -/
def Good2 (c : St) : Prop :=
  GoodX c ∧ (c.stk = [] → 43 ≤ c.pc ∧ (c.pc = 43 → c.lr = 44)) ∧ (c.stk ≠ [] → (c.stk.getLast?.map Prod.snd = some 44))

def okS (k : Nat) : I2 → Bool
  | .leave => decide (k = 42)
  | .ret => decide (k = 43)
  | _ => decide (k < 43)

theorem good2_step (i : I2) (k : Nat) (h1 : okI k i = true) (h2 : okS k i = true) (c : St) (hc : Good2 c) (hk : c.pc = k) :
    Good2 (step2 i c) := by
  obtain ⟨hg, hs1, hs2⟩ := hc
  have hg' := good_step i k h1 c hg hk
  have hne : ∀ (j : Nat), k < 43 → c.stk ≠ [] := fun j hj e => by have := (hs1 e).1; omega
  cases i with
  | leave =>
    simp only [okS, decide_eq_true_eq] at h2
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
    simp only [okS, decide_eq_true_eq] at h2
    refine ⟨hg', fun hr => ?_, fun hr => ?_⟩
    · have hr' : c.stk = [] := hr
      have := hs1 hr'
      have hl := this.2 (by omega)
      show 43 ≤ c.lr ∧ (c.lr = 43 → _)
      omega
    · exact hs2 hr
  | enter =>
    simp only [okS, decide_eq_true_eq] at h2
    have hn := hne 0 (by omega)
    refine ⟨hg', fun hr => by simp [step2] at hr, fun _ => ?_⟩
    have := hs2 hn
    cases hs : c.stk with
    | nil => exact absurd hs hn
    | cons r1 rs => rw [hs] at this; simpa [step2, hs, List.getLast?_cons_cons] using this
  | base x =>
    simp only [okS, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    have hl := step_ls x c
    refine ⟨hg', fun hr => absurd (by have hr' : (step x c).stk = [] := hr; rw [hl.2] at hr'; exact hr') hn, fun _ => ?_⟩
    show (step x c).stk.getLast?.map Prod.snd = some 44
    rw [hl.2]; exact hs2 hn
  | bl t =>
    simp only [okS, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    refine ⟨hg', fun hr => absurd hr hn, fun _ => ?_⟩
    exact hs2 hn
  | bk t =>
    simp only [okS, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | jmp t =>
    simp only [okS, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | alloca =>
    simp only [okS, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | sto a j =>
    simp only [okS, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | ldo d j =>
    simp only [okS, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩

def allOKS : Bool := (List.range P2X.size).all (fun k => match P2X[k]? with | some i => okS k i | none => false)
theorem allOKS_t : allOKS = true := by decide +kernel

theorem good2_reach {s t : St} (hs : Good2 s) (h : Steps2 P2X s t) : Good2 t := by
  induction h with
  | refl s => exact hs
  | step s s2 hlt _ ih =>
    refine ih (good2_step _ s.pc ?_ ?_ s hs rfl)
    · have := (List.all_eq_true.mp allOKX_t) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using this
    · have := (List.all_eq_true.mp allOKS_t) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using this

theorem good2_s0X : Good2 s0X := by
  refine ⟨good_s0X, fun h => ?_, fun _ => ?_⟩
  · exact absurd h (by decide +kernel)
  · decide +kernel

theorem P2X_40 : P2X[42]? = some I2.leave := by decide +kernel
theorem P2X_41 : P2X[43]? = some I2.ret := by decide +kernel
theorem P2X_get (p : Nat) (h : p < P2X.size) (i : I2) (h' : P2X[p]? = some i) : P2X[p] = i := by
  rw [Array.getElem?_eq_getElem h] at h'; simpa using h'
theorem P2X_size : P2X.size = 44 := by decide +kernel

/-- 出口 `pc = 42` に深さ 1 で着いた状態から先へ進んで再び `pc = 42` にいるなら、動いていない(`leave`・`ret` で関数の外へ出る) -/
theorem arrive_unique {s'' s' : St} (hg : Good2 s'') (hpc : s''.pc = 42) (hlen : s''.stk.length ≤ 1)
    (h : Steps2 P2X s'' s') (hp' : s'.pc = 42) : s' = s'' := by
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
    have h42 : fr.2 = 44 := by
      have := hs2 hne
      rw [hfr] at this
      simpa [List.getLast?] using this
    have e0 := P2X_get _ hlt I2.leave (by rw [hpc]; exact P2X_40)
    rw [e0] at h1
    have e1 : step2 I2.leave s'' = { s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } := by
      obtain ⟨m0, l0⟩ := fr; simp [step2, hfr]
    rw [e1] at h1
    cases h1 with
    | refl => simp at hp'; omega
    | step _ _ hlt2 h2 =>
      have hh : (({ s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } : St)).pc = 43 := by simp [hpc]
      have e2 := P2X_get _ hlt2 I2.ret (by rw [hh]; exact P2X_41)
      rw [e2] at h2
      cases h2 with
      | refl => simp [step2, h42] at hp'
      | step _ _ hlt3 _ => simp [step2, h42, P2X_size] at hlt3


/-! ## 一般の入力 `x = z`(0 ≤ z ≤ 1000)-/
def s0G (z : Int) : St := { r := fun _ => 0, m := fun j => if j = 0 then encode (some z) else 0, z := false, n := false, v := false, pc := 2, lr := 44, stk := [(fun _ => 0, 44)] }

theorem good2_s0G (z : Int) : Good2 (s0G z) := by
  refine ⟨⟨by simp [s0G], ?_, by simp [s0G]⟩, fun h => absurd h (by simp [s0G]), fun _ => ?_⟩
  · intro fr hfr; simp [s0G] at hfr; subst hfr; simp
  · simp [s0G, List.getLast?]

theorem hreal_gen (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ s', (∃ k, PathS P2X (StopLen eX (s0G z).stk.length) k (s0G z) s') ∧ s'.pc = eX ∧ s'.r 0 = encode (some 0) ∧ s'.stk = (s0G z).stk := by
  have hM := M_big
  have hb : eX = 0 + 1 + [asX].length + (loopCode novR0 tgtR cR vR [asX] (0 + 1 + [asX].length)).size := by
    simp [eX, bodyX]
  obtain ⟨s', hst, hpc, hr, hstk⟩ := loop_ok_deep novR0 Φr
    (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z.toNat else False)
    (StopLen eX 0)
    (fun f vs _ => by
      cases vs with
      | nil => intro w h; simp [Φr] at h
      | cons a t => cases t with
        | cons _ _ => intro w h; simp [Φr] at h
        | nil => cases a with
          | none => intro w h; simp [Φr] at h
          | some y => intro w h; simp only [Φr] at h; split at h <;> simp at h <;> subst h <;> omega)
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR P2X
    (fun f vs s hpc hl ha hin hreg hns hdom => by
      by_cases hf : f = 0
      · simp only [hf, if_true] at hdom
        obtain ⟨⟨w, rfl, hw0, hw1⟩, _⟩ := hdom
        have hs0 : s.pc = 0 := by simpa [tgtR] using hpc
        obtain ⟨s', m, hp, a1, a2, a3, a4, a5⟩ := fn_deepX w hw0 hw1 s hs0 (by simpa using hreg 0 (by simp))
        refine ⟨s', ⟨m, PathS.mono (fun u hu => ?_) hp⟩, a1, ?_, a3, a4, a5⟩
        · rw [← hb]; exact StopLen.mono (Nat.zero_le _) u hu
        · rw [a2]; simp [Φr, hw0]
      · simp [hf] at hdom)
    cR vR [asX] (by simp [cR, SirZT.Cn.lits, SirZT.E.lits]; omega) (by simp [cR, Cn.maxVar, SirZT.E.maxVar])
    (by simp [vR, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asX, sub1, SirZT.E.lits2, SirZT.E.arOk, SirZT.E.maxVar, arR]; omega)
    2 (fun k x h => by simpa [bodyX] using hG_X k x h)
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
        | some y => exact ⟨y, rfl⟩) (s0G z)
    (LDom_valX z z.toNat z h0 (Int.le_refl _) h1 rfl) rfl
    (fun u hu hu' => by
      have : u.stk.length = 1 := by rw [hu]; rfl
      have h2 := hu'.2; omega)
    (fun j hj => by
      simp at hj; subst hj; simp [s0G, envOf])
  have hst2 := hst.toSteps2
  have hlen : s'.stk.length ≤ 1 := by rw [hstk]; simp [s0G]
  have hpc' : s'.pc = eX := by rw [hpc]; simp [eX, bodyX]
  obtain ⟨k, s'', hp, hpc2, hr2⟩ := pathS_of_steps2_hit (Stp := StopLen eX 1) hst2 ⟨hpc', hlen⟩
  have hg := good2_reach (good2_s0G z) hp.toSteps2
  have he : eX = 42 := by decide +kernel
  have hu : s' = s'' := arrive_unique hg (by rw [← he]; exact hpc2.1) hpc2.2 hr2 (by rw [hpc', he])
  subst hu
  have e : (s0G z).stk.length = 1 := by simp [s0G]
  refine ⟨s', ⟨k, by rw [e]; exact hp⟩, hpc', ?_, hstk⟩
  rw [hr]
  have := LΦ_valX z.toNat z h0 h1 rfl
  rw [this]

theorem hκ_X : ArgDepA (fun _ => 1) κX := fun _ _ _ _ => rfl

/-- **実例**: 自分への非末尾呼びを引数に持つループ `g x = if x ≤ 0 then 0 else g ((x-1) + g 0)` が、実機の走り(自分の頭へ `bl 0` で戻る関数)で `x = 2` から動くとき、
Python が出した命令の列 `itemsX` を(呼びを神託 `κX` に置き換えた)抽象機械で走らせると、実機と同じ `x0` で止まる。 -/
theorem loop_exampleX : ∃ g, HaltsK κX itemsX f0X g ∧ g.r 0 = encode (LΦ Φr cR vR [asX] 3 (envOf [some 2])) := by
  have hs : (toLCs idX 2 bodyX).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idX 2 bodyX with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsX q = true := by
    have : (match toLCs idX 2 bodyX with | some q => labOKbL itemsX q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idX 2 bodyX with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyX.size := by
    have : (match toLCs idX 2 bodyX with | some q => decide (q.size = bodyX.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  have hl : s0X.stk.length = 1 := by decide +kernel
  have he : 2 + q.size = eX := by rw [hsz]; rfl
  have hv : LΦ Φr cR vR [asX] 3 (envOf [some 2]) = some 0 := LΦ_valX 2 (2 : Int) (by decide) (by decide) rfl
  have hfirst := (List.all_eq_true.mp firstOKX_t)
  refine loop_real_chkL2 κX (fun _ => 1) (fun _ => by decide) hκ_X P2X 2 q
    (embedL_of_toLCs idX P2X bodyX 2 q hq hG_X) hF s0X (fun c x _ _ _ => (step_ls x c).2) (hC_X s0X good_s0X q hq hsz)
    itemsX hL (autoDL q) hD.1 hD.2 (by decide +kernel) (encode (some 0)) (exec P2X 92 s0X)
    ⟨⟨92, ?_⟩, by rw [he]; exact endX_t.1, endX_t.2.2, endX_stk⟩ f0X ?_ rfl
  · refine pathS_exec P2X _ 92 s0X (fun i hi => ?_)
    have := hfirst i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨fun h => this.1 ?_, this.2⟩
    rw [he, hl] at h; exact h
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


def f0G (z : Int) : FSt := { r := (s0G z).r, m := (s0G z).m, n := false, z := false, c := false, v := false, pc := 0 }

/-- **一般の入力**: `0 ≤ z ≤ 1000` の任意の `z` で、`g x = if x ≤ 0 then 0 else g ((x-1) + g 0)` の実機の走り(枠の底の戻り先 44)と、Python が出した命令列 `itemsX` の抽象機械が同じ `x0` で止まる -/
theorem loop_exampleG (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ g, HaltsK κX itemsX (f0G z) g ∧ g.r 0 = encode (LΦ Φr cR vR [asX] (z.toNat + 1) (envOf [some z])) := by
  have hs : (toLCs idX 2 bodyX).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idX 2 bodyX with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsX q = true := by
    have : (match toLCs idX 2 bodyX with | some q => labOKbL itemsX q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idX 2 bodyX with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyX.size := by
    have : (match toLCs idX 2 bodyX with | some q => decide (q.size = bodyX.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  rw [LΦ_valX z.toNat z h0 h1 rfl]
  obtain ⟨s', hpath, hpc, hr, hstk⟩ := hreal_gen z h0 h1
  have he : 2 + q.size = eX := by rw [hsz]; rfl
  have hl : (s0G z).stk.length = 1 := by simp [s0G]
  refine loop_real_chkL2 κX (fun _ => 1) (fun _ => by decide) hκ_X P2X 2 q
    (embedL_of_toLCs idX P2X bodyX 2 q hq hG_X) hF (s0G z) (fun c x _ _ _ => (step_ls x c).2)
    (hC_X (s0G z) (good2_s0G z).1 q hq hsz)
    itemsX hL (autoDL q) hD.1 hD.2 (by simp [s0G]) (encode (some 0)) s'
    ⟨by rw [he]; exact hpath, by rw [he]; exact hpc, hr, hstk⟩ (f0G z) ?_ rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end SirZBody

#print axioms SirZBody.loop_exampleG
#print axioms SirZBody.loop_exampleX
#print axioms SirZBody.fn_deepX
