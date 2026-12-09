import SirZLoopV
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (W): 停止の条件を長さで書く版(SirZLoopW)

`StopAt e X0`(スタックが `X0` と等しい)は、再帰の帰納法の仮定(内側の入口のスタックに対する結論)を外側の道に移せない。
`StopLen e n`(`pc = e` かつ スタックの長さが `n` 以下)なら、`n ≤ n'` のとき `StopLen e n ⊆ StopLen e n'` なので `PathS.mono` で移せる。
`SirZLoopS/T/U` の深さ版の結論を `StopLen` で作り直す。
-/
namespace SirZBody

def StopLen (e n : Nat) (s : St) : Prop := s.pc = e ∧ s.stk.length ≤ n

/-- 止まる条件が大きい(`Stp ⊆ Stp'`)方の `PathS` は、小さい方の `PathS` でもある -/
theorem PathS.mono {P2 : Array I2} {Stp Stp' : St → Prop} (h : ∀ u, Stp u → Stp' u) {k : Nat} {s t : St}
    (hp : PathS P2 Stp' k s t) : PathS P2 Stp k s t := by
  induction hp with
  | here s => exact PathS.here s
  | go k s t hn hlt _ ih => exact PathS.go k s t (fun hs => hn (h s hs)) hlt ih

theorem StopLen.mono {e n n' : Nat} (hn : n ≤ n') (u : St) (h : StopLen e n u) : StopLen e n' u := ⟨h.1, Nat.le_trans h.2 hn⟩

theorem fcodeG_ok_at_deepL (n : Nat) (B : Array I2) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcodeG n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int) (e : Nat) (he0 : e ≠ a) (he1 : e ≠ a + ((1 + n) + B.size + 1))
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (R k))
    (hbody : ∀ sb : St, sb.pc = a + 1 + n → sb.stk = (s.m, s.lr) :: s.stk → (∀ k < n, sb.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 1 + n + k]? = some x) →
      ∃ s' m, PathS P (StopLen e s.stk.length) m sb s' ∧ s'.pc = a + 1 + n + B.size ∧ s'.r 0 = encode res ∧ s'.stk = sb.stk) :
    ∃ s' m, PathS P (StopLen e s.stk.length) m s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  have hdeep : ∀ u : St, u.stk = (s.m, s.lr) :: s.stk → ¬ StopLen e s.stk.length u := fun u hu h => by
    have h2 := h.2; rw [hu] at h2; simp at h2; omega
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have hP0 : P[s.pc]? = some I2.enter := by rw [hs]; simpa using hG 0 _ (fG_enter n B)
  have hlt0 : s.pc < P.size := (Array.getElem?_eq_some_iff.mp hP0).1
  have hget0 : P[s.pc] = I2.enter := (Array.getElem?_eq_some_iff.mp hP0).2
  have p0 : PathS P (StopLen e s.stk.length) 1 s s1 := by
    refine PathS.go 0 s s1 (fun h => he0 (by rw [← hs]; exact h.1.symm)) hlt0 ?_
    rw [hget0, ← hs1]; exact PathS.here _
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1⟩ := pstore_nostr_m n { s1 with pc := 0 } rfl
  obtain ⟨m1, hst⟩ := PathS.embed (Stp := StopLen e s.stk.length) ((s.m, s.lr) :: s.stk)
    (fun u hu => hdeep u (by exact hu)) ht (by simp [e1k]) P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fG_stores n B i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : PathS P (StopLen e s.stk.length) m1 s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢; exact this
  have htpc : ({ t with pc := t.pc + (a + 1) } : St).pc = a + 1 + n := by simp [pt]; omega
  obtain ⟨u, m2, hu, pu, ru, ku⟩ := hbody { t with pc := t.pc + (a + 1) } htpc (by simp [kt1, e1k]) (by
      intro k hk
      show t.m k = _
      rw [mt1 k hk]; show s1.r k = _; rw [e1r]; exact hr k hk)
    (fun k x hk => by
      have := hG _ _ (by
        have hlt : k < B.size := by
          cases Nat.lt_or_ge k B.size with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none h] at hk
        rw [fG_body n B k hlt]; simp [Array.getElem?_eq_getElem hlt] at hk; rw [hk])
      simpa [Nat.add_assoc] using this)
  have hstk : u.stk = (s.m, s.lr) :: s.stk := by simp [ku, kt1, e1k]
  have hu1pc : u.pc = a + ((1 + n) + B.size) := by rw [pu]; omega
  let u2 := step2 I2.leave u
  have hu2 : u2 = { u with pc := u.pc + 1, m := s.m, lr := s.lr, stk := s.stk } := by
    simp [u2, step2, hstk]
  have hL := hG _ _ (fG_leave n B)
  have hltL : u.pc < P.size := by rw [hu1pc]; exact (Array.getElem?_eq_some_iff.mp hL).1
  have hgetL : P[u.pc] = I2.leave := by
    have := (Array.getElem?_eq_some_iff.mp hL).2; simpa [hu1pc] using this
  have hu2pc : u2.pc = a + ((1 + n) + B.size + 1) := by simp [hu2, hu1pc]; omega
  have hR := hG _ _ (fG_ret n B)
  have hltR : u2.pc < P.size := by rw [hu2pc]; exact (Array.getElem?_eq_some_iff.mp hR).1
  have hgetR : P[u2.pc] = I2.ret := by
    have := (Array.getElem?_eq_some_iff.mp hR).2; simpa [hu2pc] using this
  have p3 : PathS P (StopLen e s.stk.length) 2 u (step2 I2.ret u2) := by
    refine PathS.go 1 u _ (hdeep u hstk) hltL ?_
    rw [hgetL]
    refine PathS.go 0 (step2 I2.leave u) _ (fun h => he1 (by rw [← hu2pc]; exact h.1.symm)) hltR ?_
    rw [hgetR]; exact PathS.here _
  refine ⟨step2 I2.ret u2, 1 + (m1 + (m2 + 2)), p0.trans (hst'.trans (hu.trans p3)) , ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]


theorem calleeA_ok_deepL (C : Array I2) (D : List (List RL)) (ar : Nat) (hchk : calleeChk C D ar = true) (P : Array I2) (b : Nat)
    (hP : ∀ i < C.size, P.getD (b + i) I2.ret = C.getD i I2.ret) (hsz : b + C.size ≤ P.size)
    (s : St) (t : Int) (hst : (step2 (.bl t) s).pc = b) (e : Nat) (he0 : e ≠ b) (he1 : e ≠ b + (C.size - 1)) :
    ∃ s'' m, PathS P (StopLen e s.stk.length) m (step2 (.bl t) s) s'' ∧ s''.pc = s.pc + 1 ∧ s''.r 0 = κC C ar (liftF s) ∧
      s''.m = s.m ∧ s''.stk = s.stk := by
  have hcc := calleeChk_sound C D ar hchk
  obtain ⟨h3, hc0, hcl, hcr, hd0, hdr, hd1, hbody⟩ := hcc
  have hcc' : CC C D ar := ⟨h3, hc0, hcl, hcr, hd0, hdr, hd1, hbody⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = step2 (.bl t) s := ⟨_, rfl⟩
  have s0pc : s0.pc = b := by rw [hs0]; exact hst
  have s0r : s0.r = s.r := by simp [hs0, step2]
  have s0m : s0.m = s.m := by simp [hs0, step2]
  have s0k : s0.stk = s.stk := by simp [hs0, step2]
  have s0l : s0.lr = s.pc + 1 := by simp [hs0, step2]
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s0 := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = canon s.r ar := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = step2 I2.enter t0 := ⟨_, rfl⟩
  have s1pc : s1.pc = b + 1 := by simp [hs1, step2, s0pc]
  have t1pc : t1.pc = 1 := by simp [ht1, step2, ht0, canon]
  have hI : Inv C D b ((s.m, s.pc + 1) :: s.stk) (s.pc + 1) t1.stk t1.lr s1 t1 := by
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · intro k hk
      have hk0 := hd1 k (by rw [t1pc] at hk; exact hk)
      obtain ⟨i, hi, rfl⟩ := hd0 k hk0
      simp [RegAt, hs1, ht1, step2, s0r, ht0, canon, hi]
    · intro k _; simp [hs1, ht1, step2]
    · simp [hs1, step2, s0m, s0k, s0l]
    · simp [hs1, step2, s0l]
  have hdeep : ∀ u : St, u.stk = (s.m, s.pc + 1) :: s.stk → ¬ StopLen e s.stk.length u := fun u hu h => by
    have h2 := h.2; rw [hu] at h2; simp at h2; omega
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := callee_reach C D ar hcc' P b hP _ _ _ _ C.size s1 t1 (by omega) hI
  obtain ⟨m1, hm1⟩ := callee_path C D ar hcc' P b hP hsz _ _ _ _ (StopLen e s.stk.length) hdeep n s1 t1 hn4 hI
  have hPb : P.getD b I2.ret = I2.enter := by simpa using (hP 0 (by omega)).trans hc0
  have hltb : s0.pc < P.size := by rw [s0pc]; omega
  have hgetb : P[s0.pc] = I2.enter := by
    have : P.getD s0.pc I2.ret = P[s0.pc] := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltb]
    rw [← this, s0pc]; exact hPb
  have p1 : PathS P (StopLen e s.stk.length) (m1 + 1) s0 (exec P n s1) := by
    refine PathS.go m1 s0 _ (fun (h : StopLen e s.stk.length s0) => he0 (by rw [← s0pc]; exact h.1.symm)) hltb ?_
    rw [hgetb, ← hs1]; exact hm1
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hn1
  obtain ⟨u, hu⟩ : ∃ u, u = exec P n s1 := ⟨_, rfl⟩
  rw [← hu] at p1 u3 u4 u5 u6 u7
  have upc : u.pc = b + (C.size - 2) := by rw [u3, hn2]; omega
  have hPl : P.getD u.pc I2.ret = I2.leave := by rw [upc]; exact (hP (C.size - 2) (by omega)).trans hcl
  obtain ⟨u2s, hu2s⟩ : ∃ u2s, u2s = step2 I2.leave u := ⟨_, rfl⟩
  have hu2 : u2s = { u with pc := u.pc + 1, m := s.m, lr := s.pc + 1, stk := s.stk } := by
    rw [hu2s]; simp [step2, u6, u7]
  have u2pc : u2s.pc = b + (C.size - 1) := by rw [hu2]; simp [upc]; omega
  have hPr : P.getD u2s.pc I2.ret = I2.ret := by rw [u2pc]; exact (hP (C.size - 1) (by omega)).trans hcr
  have hltu : u.pc < P.size := by rw [upc]; omega
  have hgetu : P[u.pc] = I2.leave := by
    have : P.getD u.pc I2.ret = P[u.pc] := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltu]
    rw [← this]; exact hPl
  have hltr : u2s.pc < P.size := by rw [u2pc]; omega
  have hgetr : P[u2s.pc] = I2.ret := by
    have : P.getD u2s.pc I2.ret = P[u2s.pc] := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltr]
    rw [← this]; exact hPr
  have p3 : PathS P (StopLen e s.stk.length) 2 u (step2 I2.ret u2s) := by
    refine PathS.go 1 u _ (hdeep u u6) hltu ?_
    rw [hgetu, ← hu2s]
    refine PathS.go 0 u2s _ (fun (h : StopLen e s.stk.length u2s) => he1 (by rw [← u2pc]; exact h.1.symm)) hltr ?_
    rw [hgetr]; exact PathS.here _
  refine ⟨step2 I2.ret u2s, (m1 + 1) + 2, by rw [← hs0]; exact p1.trans p3, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · have hr0 : u.r 0 = (exec C n t1).r 0 := u4 (RL.r 0) (by rw [hn2]; exact hdr)
    have hk : κC C ar (liftF s) = (exec C n t1).r 0 := by
      have e1 : exec C (n + 1) t0 = exec C n t1 := by
        rw [exec_step C n t0 I2.enter (by rw [ht0]; exact hc0), ← ht1]
      have e2 : runL C C.size t0 = exec C (n + 1) t0 := by
        refine runL_exec C (n + 1) t0 C.size (by omega) (by rw [e1]; exact hn2) (fun i hi => ?_)
        cases i with
        | zero => show t0.pc < C.size - 2; rw [ht0]; show 0 < C.size - 2; omega
        | succ j => rw [exec_step C j t0 I2.enter (by rw [ht0]; exact hc0), ← ht1]; exact hn4 j (by omega)
      have e3 : κC C ar (liftF s) = (runL C C.size t0).r 0 := by simp [κC, liftF, ht0]
      rw [e3, e2, e1]
    rw [hk, ← hr0]; simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]


theorem real_loop_returns_reachL (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : FwdL q) (s0 : St)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk) κ P2 a q (StopLen (a + q.size) s0.stk.length)) (hS : Stable P2 (a + q.size))
    (P : List Item) (hlab : LabOKL P q) (D : List (List RL)) (hD : DACL ar q D) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZAsm.W) (s' : St) (hreal : Steps2 P2 s0 s' ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  obtain ⟨k, s'', hp, hpc, hs''⟩ := pathS_of_steps2_hit (Stp := StopLen (a + q.size) s0.stk.length) hreal.1 ⟨hreal.2.1, by rw [hreal.2.2.2]; exact Nat.le_refl _⟩
  have hrun := real_run_loopS (StopLen (a + q.size) s0.stk.length) (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk) κ ar hκ P2 a q hE hF hC
    ?_ ?_ ?_ (fun c hc h => ⟨h, by rw [hc.2]; exact Nat.le_refl _⟩) s'' hpc.1 hpc k s0 ⟨Steps2.refl s0, rfl⟩ (by omega) (by omega) hp
  · have hpc1 := hpc.1
    have hv : s''.r 0 = v := by rw [← hreal.2.2.1]; exact (hS s'' s' hs'' hpc.1 hreal.2.1).symm
    exact loop_body_returns κ ar h8 hκ q P hlab D hD hD0 (relS a s0) (relS a s'') v hrun (by simp [relS]; omega) hv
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


/-- 自分への末尾呼びを持つ関数の契約(深さ版): `selftail_fn_ok` の結論を、`StopLen e |s.stk|`(`e` は関数の `leave` の番地)に途中で当たらない `PathS` として。
呼び先の契約 `hcall` も同じ `Stp` の `StepsS` で、`hns`(呼び先の入口のスタックが `n` より深い)を仮定にもつ。 -/
theorem selftail_fn_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (c : Cn) (v : SirZAsm.E) (as : List SirZAsm.E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a : Nat)
    (hP : ∀ k x, (fcodeG as.length (loopCode nov tgt c v as (a + 1 + as.length)))[k]? = some x → P[a + k]? = some x) :
    ∀ k (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      LDom Φ Dom c v as k (envOf vs) →
      (hcall : ∀ f (vs : List (Option Int)) (s0 : St), s0.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
        (∀ k (h : k < vs.length), s0.r k = encode vs[k]) →
        (∀ u : St, u.stk = s0.stk → ¬ StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length u) → Dom f vs →
        ∃ s', StepsS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) s0 s' ∧ s'.pc = s0.lr ∧
          s'.r 0 = encode (Φ f vs) ∧ s'.m = s0.m ∧ s'.lr = s0.lr ∧ s'.stk = s0.stk) →
      ∃ s' m, PathS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) m s s' ∧
        s'.pc = s.lr ∧ s'.r 0 = encode (LΦ Φ c v as k (envOf vs)) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k vs s hs hlen hall hin hreg hD hcall
  have hsz : (loopCode nov tgt c v as (a + 1 + as.length)).size = (loopCode nov tgt c v as (a + 1 + as.length)).size := rfl
  refine fcodeG_ok_at_deepL as.length _ P a hP (envOf vs) (LΦ Φ c v as k (envOf vs)) _ (by omega) (by omega) s hs ?_ ?_
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'
  · intro sb hsb hstk hm hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := loop_ok_deep nov Φ Dom (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length)
      hΦ hnov1 hnov tgt ar P hcall c v as hc hcv hv has (a + 1 + as.length) hGB
      k (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) sb hD (by omega)
      (fun w hw h => by have := h.2; rw [hw, hstk] at this; simp at this; omega) hm
    obtain ⟨m, hm'⟩ := hu
    exact ⟨u, m, hm', by omega, ru, ku⟩

/-- **ループ形 + 自分への非末尾呼び(深さ版)**: `selftail_rec_ok` の結論を、`StopLen e |s.stk|`(`e` は `leave` の番地)に途中で当たらない `PathS` として。
他の関数への呼び `hcall0` は、各 `n` について `StopLen e n` の `StepsS` で与える。自分への呼びは、尺度 `μ` の強い帰納法の仮定を `PathS.mono` で外側の `Stp` に移す。 -/
theorem selftail_rec_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2) (self : Nat) (Dom0 : Nat → List (Option Int) → Prop)
    (c : Cn) (v : SirZAsm.E) (as : List SirZAsm.E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a : Nat) (htg : tgt self = a) (har : ar self = as.length)
    (hP : ∀ k x, (fcodeG as.length (loopCode nov tgt c v as (a + 1 + as.length)))[k]? = some x → P[a + k]? = some x)
    (hcall0 : ∀ (n : Nat) f (vs : List (Option Int)) (s : St), f ≠ self → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) →
      (∀ u : St, u.stk = s.stk → ¬ StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) n u) → Dom0 f vs →
      ∃ s', StepsS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) n) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (μ : List (Option Int) → Nat) (DomS : List (Option Int) → Prop) (K : List (Option Int) → Nat)
    (hdom : ∀ vs, DomS vs → LDom Φ (fun f ws => if f = self then DomS ws ∧ μ ws < μ vs else Dom0 f ws) c v as (K vs) (envOf vs))
    (hself : ∀ vs, DomS vs → Φ self vs = LΦ Φ c v as (K vs) (envOf vs)) :
    ∀ (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) → DomS vs →
      ∃ s' m, PathS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) m s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ self vs) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  suffices H : ∀ n (vs : List (Option Int)), μ vs = n → ∀ (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) → DomS vs →
      ∃ s' m, PathS P (StopLen (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) s.stk.length) m s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ self vs) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk from fun vs s => H (μ vs) vs rfl s
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro vs hμ s hs hlen hall hin hreg hD
    have key := selftail_fn_ok_deep nov Φ (fun f ws => if f = self then DomS ws ∧ μ ws < μ vs else Dom0 f ws) hΦ hnov1 hnov tgt ar P
      c v as hc hcv hv has a hP (K vs) vs s hs hlen hall hin hreg (hdom vs hD)
      (fun f ws s0 hpc hl ha hr hreg0 hns0 hdm => by
        by_cases hf : f = self
        · subst hf
          simp only [if_true] at hdm
          obtain ⟨hdS, hlt⟩ := hdm
          obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := ih (μ ws) (by omega) ws rfl s0 (by rw [hpc, htg]) (by rw [hl, har]) ha hr hreg0 hdS
          have hlen' : s.stk.length < s0.stk.length := Nat.lt_of_not_ge (fun hcon =>
            hns0 { s0 with pc := (a + 1 + as.length + (loopCode nov tgt c v as (a + 1 + as.length)).size) } rfl ⟨rfl, by simpa using hcon⟩)
          exact ⟨s', ⟨m, PathS.mono (fun u hu => ⟨hu.1, Nat.le_trans hu.2 (by omega)⟩) hp⟩, h1, h2, h3, h4, h5⟩
        · simp only [hf, if_false] at hdm
          exact hcall0 s.stk.length f ws s0 hf hpc hl ha hr hreg0 hns0 hdm)
    obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := key
    exact ⟨s', m, hp, h1, by rw [h2, hself vs hD], h3, h4, h5⟩

/-- **ループ形の橋(深さ対応・本体の写しを `EmbedL` で直接受ける版)**: `loop_real_chk'` の、自分への非末尾呼びを許す版。
呼び先の契約は `CallContractS`(`StopLen (a+|q|) |s0.stk|` に途中で当たらない道・スタック不変)で与える。 -/
theorem loop_real_chkL' (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : fwdbL q = true) (s0 : St)
    (hbs : ∀ (c : St) x, a ≤ c.pc → c.pc - a < q.size → q[c.pc - a]? = some (LC.ic (IC.base x)) → (step x c).stk = c.stk)
    (hC : CallContractS (fun c => Steps2 P2 s0 c ∧ c.stk = s0.stk) κ P2 a q (StopLen (a + q.size) s0.stk.length))
    (hS : Stable P2 (a + q.size))
    (P : List Item) (hlab : labOKbL P q = true) (D : List (List RL)) (hD : dacbL ar q D = true) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZAsm.W) (s' : St) (hreal : Steps2 P2 s0 s' ∧ s'.pc = a + q.size ∧ s'.r 0 = v ∧ s'.stk = s0.stk)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v :=
  real_loop_returns_reachL κ ar h8 hκ P2 a q hE (fwdbL_sound q hF) s0 hbs hC hS P (labOKbL_sound P q hlab) D (dacbL_sound ar q D hD) hD0 hs0 v s' hreal f hrel hf0

end SirZBody
#print axioms SirZBody.loop_real_chkL'
