-- TPL SC1
theorem bodyR_size@S@ : bodyR@S@.size = @N@ := by decide +kernel
theorem P2R_size@S@ : P2R@S@.size = @SIZE@ := by decide +kernel
def blOKR@S@ : Bool := (List.range P2R@S@.size).all (fun p => match P2R@S@[p]? with
  | some (.bl t) => decide (t = -(p : Int) ∧ @CALLP@)
  | _ => true)
theorem blOKR_t@S@ : blOKR@S@ = true := by decide +kernel
def bkOKR@S@ : Bool := (List.range P2R@S@.size).all (fun p => match P2R@S@[p]? with
  | some (.bk t) => decide (p = @BK@ ∧ t = @BKT@)
  | _ => true)
theorem bkOKR_t@S@ : bkOKR@S@ = true := by decide +kernel
theorem P2R_idx@S@ {p : Nat} {i : I2} (h : P2R@S@[p]? = some i) : p < P2R@S@.size := (Array.getElem?_eq_some_iff.mp h).1
theorem bl_at@S@ {p : Nat} {t : Int} (h : P2R@S@[p]? = some (I2.bl t)) : @CALLP@ := by
-- TPL END
-- TPL SC2A
def eR@S@ : Nat := 2 + bodyR@S@.size
theorem fn_deepR@S@ (z : Int) (hz0 : 0 ≤ z) (hz1 : z ≤ 1000) (s : St) (hs : s.pc = 0) (hr : s.r 0 = encode (some z)) :
    ∃ s' m, PathS P2R@S@ (StopLen (0 + 1 + [asR@S@].length + (loopCode novR0 tgtR c@S@ vR [asR@S@] (0 + 1 + [asR@S@].length)).size) s.stk.length) m s s' ∧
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
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR P2R@S@ 0
    (fun _ _ => False) 
    c@S@ vR [asR@S@] (by simp [c@S@, SirZAsm.Cn.lits, SirZAsm.E.lits]; omega) (by simp [c@S@, Cn.maxVar, SirZAsm.E.maxVar])
    (by simp [vR, SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asR@S@, sub1, @SUBS@SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    0 rfl rfl (fun k x h => by simpa [P2R@S@, bodyR@S@] using h)
    (fun n f vs s0 hf hpc hl ha hr hreg hns hdm => hdm.elim)
    (fun vs => match vs with | [some w] => w.toNat | _ => 0) (fun vs => ∃ w, vs = [some w] ∧ 0 ≤ w ∧ w ≤ 1000)
    (fun vs => (match vs with | [some w] => w.toNat | _ => 0) + 1)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        exact LDom_val@S@ w w.toNat w h0 (Int.le_refl _) h1 rfl)
    (by rintro vs ⟨w, rfl, h0, h1⟩
        simp only [Φr, if_pos h0]
        exact (LΦ_val@S@ w.toNat w h0 h1 rfl).symm)
  obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := this [some z] s hs rfl (by intro w hw; simp at hw; subst hw; exact ⟨z, rfl⟩)
    (by intro w hw; simp at hw; subst hw; intro y hy; cases hy; omega)
    (by intro j hj; simp at hj; subst hj; simpa using hr) ⟨z, rfl, hz0, hz1⟩
  exact ⟨s', m, hp, h1, by simpa [Φr, hz0] using h2, h3, h4, h5⟩

theorem hG_R@S@ : ∀ k x, bodyR@S@[k]? = some x → P2R@S@[2 + k]? = some x := by
  intro k x h
  have hk : k < bodyR@S@.size := Classical.byContradiction fun hh => by
    rw [Array.getElem?_eq_none (by omega)] at h; cases h
  have := fG_body 1 bodyR@S@ k hk
  have e : 1 + 1 + k = 2 + k := by omega
  rw [e] at this
  show (fcodeG 1 bodyR@S@)[2 + k]? = some x
  rw [this]
  rw [Array.getElem?_eq_getElem hk] at h
  simpa using h


def GoodR@S@ (c : St) : Prop := (@LRD[c.lr]@) ∧ (∀ fr ∈ c.stk, @LRD[fr.2]@)

def okIR@S@ (k : Nat) : I2 → Bool
  | .bl _ => @OKRET@
  | _ => true

theorem good_stepR@S@ (i : I2) (k : Nat) (h : okIR@S@ k i = true) (c : St) (hc : GoodR@S@ c) (hk : c.pc = k) : GoodR@S@ (step2 i c) := by
  obtain ⟨h1, h2⟩ := hc
  cases i with
  | base x => have hl := step_ls x c; exact ⟨by show @LRD[(step x c).lr]@; rw [hl.1]; exact h1, by show ∀ fr ∈ (step x c).stk, @LRD[fr.2]@; rw [hl.2]; exact h2⟩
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
    simp [okIR@S@] at h
    exact ⟨by simp [step2]; omega, by simpa [step2] using h2⟩
  | ret => exact ⟨by simpa [step2] using h1, by simpa [step2] using h2⟩
  | bk t => exact ⟨h1, h2⟩
  | jmp t => exact ⟨h1, h2⟩
  | alloca => exact ⟨h1, h2⟩
  | sto a j => exact ⟨h1, h2⟩
  | ldo d j => exact ⟨h1, h2⟩

def allOKR@S@ : Bool := (List.range P2R@S@.size).all (fun k => match P2R@S@[k]? with | some i => okIR@S@ k i | none => false)
theorem allOKR_t@S@ : allOKR@S@ = true := by decide +kernel
/-- 枠の積みの不変条件: 空なら関数の後ろ(`pc ≥ @RETI@`)で、`pc = @RETI@` なら `lr = @SIZE@`。空でなければ一番下の枠の戻り先は @SIZE@ -/
def Good2R@S@ (c : St) : Prop :=
  GoodR@S@ c ∧ (c.stk = [] → @RETI@ ≤ c.pc ∧ (c.pc = @RETI@ → c.lr = @SIZE@)) ∧ (c.stk ≠ [] → (c.stk.getLast?.map Prod.snd = some @SIZE@))

def okSR@S@ (k : Nat) : I2 → Bool
  | .leave => decide (k = @LEAVE@)
  | .ret => decide (k = @RETI@)
  | _ => decide (k < @RETI@)

theorem good2_stepR@S@ (i : I2) (k : Nat) (h1 : okIR@S@ k i = true) (h2 : okSR@S@ k i = true) (c : St) (hc : Good2R@S@ c) (hk : c.pc = k) :
    Good2R@S@ (step2 i c) := by
  obtain ⟨hg, hs1, hs2⟩ := hc
  have hg' := good_stepR@S@ i k h1 c hg hk
  have hne : ∀ (j : Nat), k < @RETI@ → c.stk ≠ [] := fun j hj e => by have := (hs1 e).1; omega
  cases i with
  | leave =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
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
    simp only [okSR@S@, decide_eq_true_eq] at h2
    refine ⟨hg', fun hr => ?_, fun hr => ?_⟩
    · have hr' : c.stk = [] := hr
      have := hs1 hr'
      have hl := this.2 (by omega)
      show @RETI@ ≤ c.lr ∧ (c.lr = @RETI@ → _)
      omega
    · exact hs2 hr
  | enter =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
    have hn := hne 0 (by omega)
    refine ⟨hg', fun hr => by simp [step2] at hr, fun _ => ?_⟩
    have := hs2 hn
    cases hs : c.stk with
    | nil => exact absurd hs hn
    | cons r1 rs => rw [hs] at this; simpa [step2, hs, List.getLast?_cons_cons] using this
  | base x =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    have hl := step_ls x c
    refine ⟨hg', fun hr => absurd (by have hr' : (step x c).stk = [] := hr; rw [hl.2] at hr'; exact hr') hn, fun _ => ?_⟩
    show (step x c).stk.getLast?.map Prod.snd = some @SIZE@
    rw [hl.2]; exact hs2 hn
  | bl t =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    refine ⟨hg', fun hr => absurd hr hn, fun _ => ?_⟩
    exact hs2 hn
  | bk t =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | jmp t =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | alloca =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | sto a j =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩
  | ldo d j =>
    simp only [okSR@S@, decide_eq_true_eq] at h2
    have hn := hne 0 h2
    exact ⟨hg', fun hr => absurd hr hn, fun _ => hs2 hn⟩

def allOKSR@S@ : Bool := (List.range P2R@S@.size).all (fun k => match P2R@S@[k]? with | some i => okSR@S@ k i | none => false)
theorem allOKSR_t@S@ : allOKSR@S@ = true := by decide +kernel

theorem good2_reachR@S@ {s t : St} (hs : Good2R@S@ s) (h : Steps2 P2R@S@ s t) : Good2R@S@ t := by
  induction h with
  | refl s => exact hs
  | step s s2 hlt _ ih =>
    refine ih (good2_stepR@S@ _ s.pc ?_ ?_ s hs rfl)
    · have := (List.all_eq_true.mp allOKR_t@S@) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using this
    · have := (List.all_eq_true.mp allOKSR_t@S@) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using this

def s0R@S@ (z : Int) : St := { r := fun _ => 0, m := fun j => if j = 0 then encode (some z) else 0, z := false, n := false, v := false, pc := 2, lr := @SIZE@, stk := [(fun _ => 0, @SIZE@)] }

theorem good2_s0R@S@ (z : Int) : Good2R@S@ (s0R@S@ z) := by
  refine ⟨⟨by simp [s0R@S@], ?_⟩, fun h => absurd h (by simp [s0R@S@]), fun _ => ?_⟩
  · intro fr hfr; simp [s0R@S@] at hfr; subst hfr; simp
  · simp [s0R@S@, List.getLast?]
theorem P2R_leave@S@ : P2R@S@[@LEAVE@]? = some I2.leave := by decide +kernel
theorem P2R_ret@S@ : P2R@S@[@RETI@]? = some I2.ret := by decide +kernel
theorem P2R_get@S@ (p : Nat) (h : p < P2R@S@.size) (i : I2) (h' : P2R@S@[p]? = some i) : P2R@S@[p] = i := by
  rw [Array.getElem?_eq_getElem h] at h'; simpa using h'


/-- 出口 `pc = @LEAVE@` に深さ 1 で着いた状態から先へ進んで再び `pc = @LEAVE@` にいるなら、動いていない(`leave`・`ret` で関数の外へ出る) -/
theorem arrive_uniqueR@S@ {s'' s' : St} (hg : Good2R@S@ s'') (hpc : s''.pc = @LEAVE@) (hlen : s''.stk.length ≤ 1)
    (h : Steps2 P2R@S@ s'' s') (hp' : s'.pc = @LEAVE@) : s' = s'' := by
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
    have h42 : fr.2 = @SIZE@ := by
      have := hs2 hne
      rw [hfr] at this
      simpa [List.getLast?] using this
    have e0 := P2R_get@S@ _ hlt I2.leave (by rw [hpc]; exact P2R_leave@S@)
    rw [e0] at h1
    have e1 : step2 I2.leave s'' = { s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } := by
      obtain ⟨m0, l0⟩ := fr; simp [step2, hfr]
    rw [e1] at h1
    cases h1 with
    | refl => simp at hp'; omega
    | step _ _ hlt2 h2 =>
      have hh : (({ s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } : St)).pc = @RETI@ := by simp [hpc]
      have e2 := P2R_get@S@ _ hlt2 I2.ret (by rw [hh]; exact P2R_ret@S@)
      rw [e2] at h2
      cases h2 with
      | refl => simp [step2, h42] at hp'
      | step _ _ hlt3 _ => simp [step2, h42, P2R_size@S@] at hlt3


theorem hreal_genR@S@ (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ s', (∃ k, PathS P2R@S@ (StopLen eR@S@ (s0R@S@ z).stk.length) k (s0R@S@ z) s') ∧ s'.pc = eR@S@ ∧ s'.r 0 = encode (some 0) ∧ s'.stk = (s0R@S@ z).stk := by
  have hM := M_big
  have hb : eR@S@ = 0 + 1 + [asR@S@].length + (loopCode novR0 tgtR c@S@ vR [asR@S@] (0 + 1 + [asR@S@].length)).size := by
    simp [eR@S@, bodyR@S@]
  obtain ⟨s', hst, hpc, hr, hstk⟩ := loop_ok_deep novR0 Φr
    (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z.toNat else False)
    (StopLen eR@S@ 0)
    (fun f vs _ => by
      cases vs with
      | nil => intro w h; simp [Φr] at h
      | cons a t => cases t with
        | cons _ _ => intro w h; simp [Φr] at h
        | nil => cases a with
          | none => intro w h; simp [Φr] at h
          | some y => intro w h; simp only [Φr] at h; split at h <;> simp at h <;> subst h <;> omega)
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtR arR P2R@S@
    (fun f vs s hpc hl ha hin hreg hns hdom => by
      by_cases hf : f = 0
      · simp only [hf, if_true] at hdom
        obtain ⟨⟨w, rfl, hw0, hw1⟩, _⟩ := hdom
        have hs0 : s.pc = 0 := by simpa [tgtR] using hpc
        obtain ⟨s', m, hp, a1, a2, a3, a4, a5⟩ := fn_deepR@S@ w hw0 hw1 s hs0 (by simpa using hreg 0 (by simp))
        refine ⟨s', ⟨m, PathS.mono (fun u hu => ?_) hp⟩, a1, ?_, a3, a4, a5⟩
        · rw [← hb]; exact StopLen.mono (Nat.zero_le _) u hu
        · rw [a2]; simp [Φr, hw0]
      · simp [hf] at hdom)
    c@S@ vR [asR@S@] (by simp [c@S@, SirZAsm.Cn.lits, SirZAsm.E.lits]; omega) (by simp [c@S@, Cn.maxVar, SirZAsm.E.maxVar])
    (by simp [vR, SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asR@S@, sub1, @SUBS@SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    2 (fun k x h => by simpa [bodyR@S@] using hG_R@S@ k x h)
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
        | some y => exact ⟨y, rfl⟩) (s0R@S@ z)
    (LDom_val@S@ z z.toNat z h0 (Int.le_refl _) h1 rfl) rfl
    (fun u hu hu' => by
      have : u.stk.length = 1 := by rw [hu]; rfl
      have h2 := hu'.2; omega)
    (fun j hj => by
      simp at hj; subst hj; simp [s0R@S@, envOf])
  have hst2 := hst.toSteps2
  have hlen : s'.stk.length ≤ 1 := by rw [hstk]; simp [s0R@S@]
  have hpc' : s'.pc = eR@S@ := by rw [hpc]; simp [eR@S@, bodyR@S@]
  obtain ⟨k, s'', hp, hpc2, hr2⟩ := pathS_of_steps2_hit (Stp := StopLen eR@S@ 1) hst2 ⟨hpc', hlen⟩
  have hg := good2_reachR@S@ (good2_s0R@S@ z) hp.toSteps2
  have he : eR@S@ = @LEAVE@ := by decide +kernel
  have hu : s' = s'' := arrive_uniqueR@S@ hg (by rw [← he]; exact hpc2.1) hpc2.2 hr2 (by rw [hpc', he])
  subst hu
  have e : (s0R@S@ z).stk.length = 1 := by simp [s0R@S@]
  refine ⟨s', ⟨k, by rw [e]; exact hp⟩, hpc', ?_, hstk⟩
  rw [hr]
  have := LΦ_val@S@ z.toNat z h0 h1 rfl
  rw [this]

def f0R@S@ (z : Int) : FSt := { r := (s0R@S@ z).r, m := (s0R@S@ z).m, n := false, z := false, c := false, v := false, pc := 0 }
-- TPL END
-- TPL SC2B

theorem hκ_R@S@ : ArgDepA (fun _ => 1) κR := fun _ _ _ _ => rfl

theorem bl_t@S@ {p : Nat} {t : Int} (h : P2R@S@[p]? = some (I2.bl t)) : t = -(p : Int) := by
  have := (List.all_eq_true.mp blOKR_t@S@) p (List.mem_range.mpr (P2R_idx@S@ h))
  rw [h] at this; simp at this; exact this.1

theorem hC_R@S@ (s0 : St) (q : Array LC) (hsz : q.size = bodyR@S@.size) :
    CallContractS (fun c => Steps2 P2R@S@ s0 c ∧ c.stk = s0.stk ∧ QR@S@ c) κR P2R@S@ 2 q (StopLen (2 + q.size) s0.stk.length) := by
  intro j h id t hq' hP s hI hpc
-- IF1
  have h27 : s.pc = @CALL@ := by rw [hpc]; exact bl_at@S@ hP
  have ht : t = -((2 + j : Nat) : Int) := bl_t@S@ hP
  obtain ⟨x, hF⟩ := hI.2.2
  rw [h27] at hF
  simp only [FR@S@] at hF
  obtain ⟨@OBT@⟩ := hF
  have hst : (step2 (.bl t) s).pc = 0 := by
    show (Int.ofNat s.pc + t).toNat = 0
    rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
  have hbr : (step2 (.bl t) s).r 0 = encode (some (x - 1)) := a@R0@
  obtain ⟨s'', m, hp, h1, h2, h3, h4, h5⟩ := fn_deepR@S@ (x - 1) (by omega) (by omega) (step2 (.bl t) s) hst hbr
-- IFN
  have hcall : @CALLS_OR@ := by rw [hpc]; exact bl_at@S@ hP
  have ht : t = -((2 + j : Nat) : Int) := bl_t@S@ hP
  obtain ⟨x, hF⟩ := hI.2.2
  have hst : (step2 (.bl t) s).pc = 0 := by
    show (Int.ofNat s.pc + t).toNat = 0
    rw [hpc, ht]; simp [Int.ofNat_eq_natCast]; omega
  obtain ⟨y, hy0, hy1, hbr⟩ : ∃ y : Int, 0 ≤ y ∧ y ≤ 1000 ∧ (step2 (.bl t) s).r 0 = encode (some y) := by
@CALLCASES@
  obtain ⟨s'', m, hp, h1, h2, h3, h4, h5⟩ := fn_deepR@S@ y hy0 hy1 (step2 (.bl t) s) hst hbr
-- ENDIF
  have hlr : (step2 (.bl t) s).lr = 2 + j + 1 := by simp [step2, hpc]
  refine ⟨m, s'', ?_, by rw [h1, hlr], by rw [h2]; rfl, h3, h5⟩
  have hstk : (step2 (.bl t) s).stk = s0.stk := hI.2.1
  have e1 : (0 + 1 + [asR@S@].length + (loopCode novR0 tgtR c@S@ vR [asR@S@] (0 + 1 + [asR@S@].length)).size) = 2 + q.size := by
    rw [hsz]; simp [bodyR@S@]
  rw [hstk, e1] at hp
  exact hp

/-- **一般の入力**: `0 ≤ z ≤ 1000` の任意の `z` で、`g x = if x ≤ 0 then 0 else g ((x-1) + g (x-1))`(呼びの引数 `x-1` が定数でない)の実機の走り(枠の底の戻り先 @SIZE@)と、Python が出した命令列 `itemsR@S@` の抽象機械が同じ `x0` で止まる -/
theorem loop_exampleZ@S@ (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ g, HaltsK κR itemsR@S@ (f0R@S@ z) g ∧ g.r 0 = encode (LΦ Φr c@S@ vR [asR@S@] (z.toNat + 1) (envOf [some z])) := by
  have hs : (toLCs idX 2 bodyR@S@).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idX 2 bodyR@S@ with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsR@S@ q = true := by
    have : (match toLCs idX 2 bodyR@S@ with | some q => labOKbL itemsR@S@ q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idX 2 bodyR@S@ with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyR@S@.size := by
    have : (match toLCs idX 2 bodyR@S@ with | some q => decide (q.size = bodyR@S@.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  rw [LΦ_val@S@ z.toNat z h0 h1 rfl]
  obtain ⟨s', hpath, hpc, hr, hstk⟩ := hreal_genR@S@ z h0 h1
  have hq51 : q.size = @N@ := by rw [hsz]; exact bodyR_size@S@
  have he : 2 + q.size = eR@S@ := by rw [hsz]; rfl
  refine loop_real_chkL3 κR (fun _ => 1) (fun _ => by decide) hκ_R@S@ P2R@S@ 2 q
    (embedL_of_toLCs idX P2R@S@ bodyR@S@ 2 q hq hG_R@S@) hF (s0R@S@ z) QR@S@ ⟨z, by
      show FR@S@ 2 z (s0R@S@ z)
      simp only [FR@S@]; exact ⟨h0, h1, by simp [s0R@S@]⟩⟩ (fun c x _ _ _ => (step_ls x c).2)
    (fun c x hge hlt hP hQ => qbase@S@ c x hge (by omega) hP hQ)
    (fun c t hge hlt hP hQ => by
      have := (List.all_eq_true.mp bkOKR_t@S@) c.pc (List.mem_range.mpr (P2R_idx@S@ hP))
      rw [hP] at this; simp at this
      exact qbk@S@ c t this.1 this.2 hQ)
    (fun c c'' id t hge hlt hq' hP hQ hpc hr hm hk => qcall@S@ c c'' (bl_at@S@ hP) hQ hpc hr hm)
    (hC_R@S@ (s0R@S@ z) q hsz)
    itemsR@S@ hL (autoDL q) hD.1 hD.2 (by simp [s0R@S@]) (encode (some 0)) s'
    ⟨by rw [he]; exact hpath, by rw [he]; exact hpc, hr, hstk⟩ (f0R@S@ z) ?_ rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩


end SirZBody

#print axioms SirZBody.loop_exampleZ@S@
-- TPL END
