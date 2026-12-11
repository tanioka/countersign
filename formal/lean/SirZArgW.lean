import SirZArgV
open SirZAsm SirZArgS SirZF SirZStkArg SirZBody
namespace SirZBody

/-!
# 9 個以上の引数の呼びの深さ対応(項目 3・段階 4e(b)): 切片 2
`stkL_ok`・`callEndS_okc`・`argPhS_ok`・`args2S_ok`・`callNS_ok` の `StepsS` 版(複製)。
-/

theorem stkL_ok_deep (base L : Nat) (lt : Nat → Option Int) (v : Nat → Option Int) (P : Array I2) (a0 : Nat) (Stp : St → Prop) :
    ∀ (n : Nat), (∀ k x, (stkCodeL base L lt n)[k]? = some x → P[a0 + k]? = some x) →
    ∀ (s : St), s.pc = a0 → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ j < n, lt j = none → s.m (base + L + j) = encode (v j)) →
      (∀ j < n, ∀ c, lt j = some c → v j = some c) →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = a0 + 2 * n ∧ (∀ j < n, s'.out j = encode (v j)) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk ∧ (∀ k, k ≠ 9 → s'.r k = s.r k) := by
  intro n
  induction n with
  | zero =>
    intro _ s hs _ _ _
    exact ⟨s, StepsS.refl s, by simp [hs], by simp, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro hG s hs hns hm hv
    have hG' : ∀ k x, (stkCodeL base L lt n)[k]? = some x → P[a0 + k]? = some x := by
      intro k x hk
      apply hG k x
      have : k < (stkCodeL base L lt n).size := (Array.getElem?_eq_some_iff.mp hk).1
      simp [stkCodeL, Array.getElem?_append, this]
      exact (Array.getElem?_eq_some_iff.mp hk).2
    obtain ⟨t, ht, tp, tO, tm, tl, tk, tr⟩ := ih hG' s hs hns (fun j hj => hm j (by omega)) (fun j hj => hv j (by omega))
    have hsz := stkCodeL_size base L lt n
    obtain ⟨X, hX⟩ : ∃ X : I, X = (match lt n with | some c => I.movi 9 c | none => I.ldr 9 (base + L + n)) := ⟨_, rfl⟩
    have g1 : P[a0 + 2 * n]? = some (I2.base X) := by
      apply hG (2 * n) _ (by simp [stkCodeL, Array.getElem?_append, hsz]; exact hX.symm)
    have g2 : P[a0 + (2 * n + 1)]? = some (I2.sto 9 n) := by
      apply hG (2 * n + 1) _ (by simp [stkCodeL, Array.getElem?_append, hsz, Array.getElem?_push])
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.base X) t := ⟨_, rfl⟩
    obtain ⟨u2, hu2⟩ : ∃ u2, u2 = step2 (I2.sto 9 n) u1 := ⟨_, rfl⟩
    have s1 : StepsS P Stp t u1 := by
      rw [hu1]; exact StepsS.go' (hns t (by rw [tk])) _ (a0 + 2 * n) (by rw [tp]) g1 (StepsS.refl _)
    have u1p : u1.pc = a0 + (2 * n + 1) := by
      rw [hu1, hX]; cases lt n <;> simp [step2, step, St.set, tp] <;> omega
    have s2 : StepsS P Stp u1 u2 := by
      rw [hu2]; exact StepsS.go' (hns u1 (by rw [hu1, hX]; cases lt n <;> simp [step2, step, St.set, tk])) _ (a0 + (2 * n + 1)) u1p g2 (StepsS.refl _)
    have hr9 : u1.r 9 = encode (v n) := by
      rw [hu1, hX]
      cases hl : lt n with
      | none => simp [step2, step, St.set]; rw [tm]; exact hm n (by omega) hl
      | some c => simp [step2, step, St.set]; rw [hv n (by omega) c hl]; rfl
    have u1m : u1.m = t.m := by rw [hu1, hX]; cases lt n <;> simp [step2, step, St.set]
    have u1o : u1.out = t.out := by rw [hu1, hX]; cases lt n <;> simp [step2, step, St.set]
    have u1l : u1.lr = t.lr := by rw [hu1, hX]; cases lt n <;> simp [step2, step, St.set]
    have u1k : u1.stk = t.stk := by rw [hu1, hX]; cases lt n <;> simp [step2, step, St.set]
    have u1r : ∀ k, k ≠ 9 → u1.r k = t.r k := by
      intro k hk; rw [hu1, hX]; cases lt n <;> simp [step2, step, St.set, hk]
    refine ⟨u2, ht.trans (s1.trans s2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hu2, step2, step, St.set, u1p]; omega
    · intro j hj
      by_cases hjn : j = n
      · subst hjn; simp [hu2, step2, step, St.set, hr9]
      · simp [hu2, step2, step, St.set, hjn, u1o]; exact tO j (by omega)
    · simp [hu2, step2, step, St.set, u1m, tm]
    · simp [hu2, step2, step, St.set, u1l, tl]
    · simp [hu2, step2, step, St.set, u1k, tk]
    · intro k hk; simp [hu2, step2, step, St.set, u1r k hk, tr k hk]

theorem callEndS_okc_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), 8 < ar f → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), k < 8 → s.r k = encode vs[k]) →
      (∀ j (h : 8 + j < vs.length), s.out j = encode vs[8 + j]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List SirZAsm.E) (hl : ∀ a ∈ as, a.lits2c) (d f a' : Nat) (har : ar f = as.length) (hgt : 8 < as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTailS nov base tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (s : St) (hs : s.pc = a') (hns : ∀ u : St, u.stk = s.stk → ¬ Stp u) (hslot : ∀ j (h : j < as.length), lateAtS as j = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', StepsS P Stp s s' ∧ s'.pc = a' + (siteTailS nov base tgt a' d f as).size ∧
      s'.r 0 = encode (callSem (Φ f) (as.map (sem2 Φ ρ))) ∧ s'.m = s.m ∧ s'.stk = s.stk := by
  obtain ⟨s1, h1, k1, m1, A, B⟩ := tail_okS nov Φ hΦ hnov ρ hρ hvs base as hl d { s with pc := 0 } rfl
    (by intro j hj hn; exact hslot j hj hn)
  have hT : ∀ k x, ((tailILS nov base d as).map I2.base)[k]? = some x → P[a' + k]? = some x := by
    intro k x hk
    apply hG
    have hlt : k < (tailILS nov base d as).size := by
      cases Nat.lt_or_ge k (tailILS nov base d as).size with
      | inl h => exact h
      | inr h => simp [Array.getElem?_eq_none (by simpa using h)] at hk
    have hpre := siteTailS_pre nov base tgt a' d f as k hlt
    rw [hpre]
    simp [Array.getElem?_eq_getElem hlt] at hk
    rw [hk]
  have hemb := embed_atS hns h1 P a' hs hT
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a' } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  have hu0k : u0.stk = s.stk := by rw [hu0]; simpa using k1
  have hsz := siteTailS_size nov base tgt a' d f as
  by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
  · obtain ⟨hpc1, hr1⟩ := A hall
    have hu0pc : u0.pc = a' + (tailILS nov base d as).size := by rw [hu0]; simp [hpc1]; omega
    -- `sub sp`
    obtain ⟨v0, hv0⟩ : ∃ v0, v0 = step2 I2.alloca u0 := ⟨_, rfl⟩
    have g0 : StepsS P Stp u0 v0 := by
      rw [hv0]; exact StepsS.go' (hns u0 hu0k) _ (a' + (tailILS nov base d as).size) hu0pc
        (hG _ _ (siteTailS_alloc1 nov base tgt a' d f as)) (StepsS.refl _)
    have v0pc : v0.pc = a' + (tailILS nov base d as).size + 1 := by simp [hv0, step2, hu0pc]
    have v0m : v0.m = s.m := by simp [hv0, step2, hu0, m1]
    have v0r : v0.r = u0.r := by simp [hv0, step2]
    have v0k : v0.stk = s.stk := by simp [hv0, step2, hu0k]
    -- 9 個目以降をスタックに書く
    have hGstk : ∀ k x, (stkCodeL base (d + 8) (fun j => lateAt as (8 + j)) (as.length - 8))[k]? = some x →
        P[(a' + (tailILS nov base d as).size + 1) + k]? = some x := by
      intro k x hk
      have hlt : k < 2 * (as.length - 8) := by
        have := (Array.getElem?_eq_some_iff.mp hk).1
        rw [stkCodeL_size] at this; exact this
      have := hG ((tailILS nov base d as).size + 1 + k) x (by rw [siteTailS_stk nov base tgt a' d f as k hlt]; exact hk)
      simpa [Nat.add_assoc] using this
    have hmS : ∀ j < as.length - 8, (fun j => lateAt as (8 + j)) j = none →
        v0.m (base + (d + 8) + j) = encode ((fun j => (as[8 + j]?.map (sem2 Φ ρ)).getD none) j) := by
      intro j hj hn
      have hj' : 8 + j < as.length := by omega
      have := hslot (8 + j) hj' (by simpa [lateAtS] using hn)
      have e : base + (d + 8) + j = base + d + (8 + j) := by omega
      rw [e, v0m]; simp [List.getElem?_eq_getElem hj']
      exact this
    have hvS : ∀ j < as.length - 8, ∀ c, (fun j => lateAt as (8 + j)) j = some c →
        (fun j => (as[8 + j]?.map (sem2 Φ ρ)).getD none) j = some c := by
      intro j hj c hc
      have hj' : 8 + j < as.length := by omega
      simp only [] at hc ⊢
      rw [lateAt_get as (8 + j) hj'] at hc
      simp [List.getElem?_eq_getElem hj', lateN_sem Φ ρ _ c hc]
    obtain ⟨w, hw, wp, wo, wm, wl, wk, wr⟩ := stkL_ok_deep base (d + 8) (fun j => lateAt as (8 + j))
      (fun j => (as[8 + j]?.map (sem2 Φ ρ)).getD none) P
      (a' + (tailILS nov base d as).size + 1) Stp (as.length - 8) hGstk v0 v0pc (fun u hu => hns u (hu.trans v0k)) hmS hvS
    have hwk : w.stk = s.stk := by rw [wk, v0k]
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.bl ((tgt f : Int) - ((a' : Int) + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8) : Nat)))) w := ⟨_, rfl⟩
    have hwpc : w.pc = a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8)) := by rw [wp]; omega
    have u1pc : u1.pc = tgt f := by
      simp [hu1, step2, wp]; omega
    have u1lr : u1.lr = a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8)) + 1 := by
      simp [hu1, step2, wp]; omega
    have g1 : StepsS P Stp w u1 := by
      rw [hu1]; exact StepsS.go' (hns w hwk) _ (a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8))) hwpc
        (hG _ _ (siteTailS_bl nov base tgt a' d f as)) (StepsS.refl _)
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hcall f (as.map (sem2 Φ ρ)) u1 (by omega) u1pc (by simp [har]) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact hall a ha) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact sem2_inRc Φ hΦ ρ hρ a (hl a ha)) (by
      intro k hk hk8
      have hk' : k < as.length := by simpa using hk
      have hk9 : k ≠ 9 := by omega
      simp [hu1, step2, wr k hk9, v0r, hu0, List.getElem_map]; exact hr1 k hk' hk8) (by
      intro j hj
      have hj' : 8 + j < as.length := by simpa using hj
      have := wo j (by omega)
      simp [hu1, step2, this, List.getElem?_eq_getElem hj', List.getElem_map]) (fun u hu => hns u (hu.trans (by simp [hu1, step2, hwk]))) (hD hall)
    have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
    have hcs : callSem (Φ f) (as.map (sem2 Φ ρ)) = Φ f (as.map (sem2 Φ ρ)) := by simp [callSem, hvall]
    have u2pc : u2.pc = a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8)) + 1 := by rw [p2, u1lr]
    have hmk : u2.m = s.m := by rw [m2]; simp [hu1, step2, wm, v0m]
    have hstk2 : u2.stk = s.stk := by rw [k2]; simp [hu1, step2, wk, hv0, hu0, k1]
    -- `add sp`
    obtain ⟨u4, hu4⟩ : ∃ u4, u4 = step2 I2.alloca u2 := ⟨_, rfl⟩
    have g4 : StepsS P Stp u2 u4 := by
      rw [hu4]; exact StepsS.go' (hns u2 hstk2) _ (a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8) + 1)) (by rw [u2pc]; omega)
        (hG _ _ (siteTailS_alloc2 nov base tgt a' d f as)) (StepsS.refl _)
    have u4pc : u4.pc = a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8) + 1) + 1 := by
      simp [hu4, step2, u2pc] <;> omega
    by_cases hany : as.any (mb nov) = true
    · obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.b 2)) u4 := ⟨_, rfl⟩
      have g3 : StepsS P Stp u4 u3 := by
        rw [hu3]; exact StepsS.go' (hns u4 (by simp [hu4, step2, hstk2])) _ (a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8) + 2)) (by rw [u4pc]; omega)
          (hG _ _ (siteTailS_b2 nov base tgt a' d f as hany)) (StepsS.refl _)
      refine ⟨u3, (hemb.trans g0).trans (hw.trans (g1.trans (g2.trans (g4.trans g3)))), ?_, ?_, ?_, ?_⟩
      · simp [hu3, step2, step, u4pc, hsz, hany]; omega
      · rw [hcs]; simp [hu3, step2, step, hu4, r2]
      · simp [hu3, step2, step, hu4, hmk]
      · simp [hu3, step2, step, hu4, hstk2]
    · refine ⟨u4, (hemb.trans g0).trans (hw.trans (g1.trans (g2.trans g4))), ?_, ?_, ?_, ?_⟩
      · rw [u4pc, hsz]; simp [hany]; omega
      · rw [hcs]; simp [hu4, step2, r2]
      · simp [hu4, step2, hmk]
      · simp [hu4, step2, hstk2]
  · have hex : ∃ a ∈ as, sem2 Φ ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
      cases h : sem2 Φ ρ a with
      | none => exact absurd ⟨a, ha, h⟩ hn
      | some z => exact ⟨z, rfl⟩))
    have hpc1 := B hex
    have hany : as.any (mb nov) = true := by
      obtain ⟨a, ha, hn⟩ := hex
      cases h : mb nov a with
      | true => simp [List.any_eq_true]; exact ⟨a, ha, h⟩
      | false =>
          obtain ⟨z, hz⟩ := mb_sound2c nov Φ hΦ hnov ρ hρ hvs a (hl a ha) h
          rw [hn] at hz; cases hz
    have hu0pc : u0.pc = a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8) + 3) := by
      rw [hu0]; simp [hpc1]; omega
    obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.movz 0)) u0 := ⟨_, rfl⟩
    have g3 : StepsS P Stp u0 u3 := by
      rw [hu3]; exact StepsS.go' (hns u0 hu0k) _ (a' + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8) + 3)) hu0pc
        (hG _ _ (siteTailS_mz nov base tgt a' d f as hany)) (StepsS.refl _)
    have hcs : callSem (Φ f) (as.map (sem2 Φ ρ)) = none := by
      have : (as.map (sem2 Φ ρ)).all Option.isSome = false := by
        cases h : (as.map (sem2 Φ ρ)).all Option.isSome with
        | false => rfl
        | true => exact absurd ((all_some_iff2 Φ ρ as).1 h) hall
      simp [callSem, this]
    refine ⟨u3, hemb.trans g3, ?_, ?_, ?_, ?_⟩
    · simp [hu3, step2, step, hu0pc, hsz, hany]; omega
    · rw [hcs]; simp [hu3, step2, step, St.set, hu0]; rfl
    · simp [hu3, step2, step, St.set, hu0, m1]
    · simp [hu3, step2, step, St.set, hu0, k1]

theorem argPhS_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (Stp : St → Prop)
    (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) (i : Nat) (e : SirZAsm.E) (a dd : Nat)
    (ih : CompOkS nov Φ Dom Stp ρ base tgt P e a dd) :
    ∀ s : St, s.pc = a → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argCodeS i nov base tgt a dd e)[k]? = some x → P[a + k]? = some x) → Term Φ Dom ρ e →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = a + (argCodeS i nov base tgt a dd e).size ∧
        (lateN e = none → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧
        (∀ j < base + dd, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hns hm hG hT
  by_cases hl : (lateN e).isSome = true
  · refine ⟨s, by simpa [argCodeS, hl] using StepsS.refl s, by simp [argCodeS, hl, hs], ?_, fun _ _ => rfl, rfl⟩
    intro hn; simp [hn] at hl
  · have hc : argCodeS i nov base tgt a dd e = compileS2 nov base tgt a dd e ++ #[I2.base (I.str 0 (base + dd))] := by
      simp only [argCodeS]; rw [if_neg hl]
    rw [hc] at hG ⊢
    have hG1 := place_left hG
    obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hns hm hG1 hT
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + dd)) s1 := ⟨_, rfl⟩
    have hstr : StepsS P Stp s1 s2 := by
      rw [hs2]
      exact StepsS.go' (hns s1 k1) (I2.base (I.str 0 (base + dd))) (a + (compileS2 nov base tgt a dd e).size) p1
        (by simpa using place_right hG 0 _ (by simp)) (StepsS.refl _)
    have s2m : ∀ j, s2.m j = if j = base + dd then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
    refine ⟨s2, h1.trans hstr, by simp [hs2, step, p1]; omega, ?_, ?_, ?_⟩
    · intro _; rw [s2m, if_pos rfl, r1]
    · intro j hj; rw [s2m, if_neg (by omega)]; exact m1 j hj
    · rw [hs2, (step_ls _ _).2]; exact k1

theorem args2S_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (Stp : St → Prop)
    (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) :
    ∀ (as : List SirZAsm.E), (∀ x ∈ as, ∀ a d, CompOkS nov Φ Dom Stp ρ base tgt P x a d) → (∀ x ∈ as, Term Φ Dom ρ x) →
    ∀ (i a d : Nat) (s : St), s.pc = a → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argsCodeS nov base tgt i a d as)[k]? = some x → P[a + k]? = some x) →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = a + (argsCodeS nov base tgt i a d as).size ∧
        (∀ k (h : k < as.length), lateN as[k] = none → s'.m (base + d + k) = encode (sem2 Φ ρ as[k])) ∧
        (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro as
  induction as with
  | nil =>
      intro _ _ i a d s hs _ _ _
      exact ⟨s, StepsS.refl _, by simp [argsCodeS, hs], by simp, by simp, rfl⟩
  | cons x xs ih =>
      intro hc ht i a d s hs hns hm hG
      have hG0 : ∀ k y, (argCodeS i nov base tgt a d x ++
          argsCodeS nov base tgt (i + 1) (a + (argCodeS i nov base tgt a d x).size) (d + 1) xs)[k]? = some y → P[a + k]? = some y := by
        simpa [argsCodeS] using hG
      obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPhS_ok_deep nov Φ Dom Stp ρ base tgt P i x a d (hc x (by simp) a d) s hs hns hm
        (place_left hG0) (ht x (by simp))
      obtain ⟨s3, h3, p3, n3, m3, k3⟩ := ih (fun y hy => hc y (by simp [hy])) (fun y hy => ht y (by simp [hy]))
        (i + 1) (a + (argCodeS i nov base tgt a d x).size) (d + 1) s1 p1 (fun w hw => hns w (hw.trans k1)) (by
          intro k hk; rw [m1 k (by omega)]; exact hm k hk)
        (by simpa [Nat.add_assoc] using place_right hG0)
      refine ⟨s3, h1.trans h3, ?_, ?_, ?_, ?_⟩
      · rw [p3]; simp [argsCodeS]; omega
      · intro k hk hn
        cases k with
        | zero =>
            simp only [Nat.add_zero]
            rw [m3 (base + d) (by omega)]; exact hs1 (by simpa using hn)
        | succ k =>
            have := n3 k (by simpa using hk) (by simpa using hn)
            have e : base + d + (k + 1) = base + (d + 1) + k := by omega
            rw [e, this]; simp
      · intro j hj; rw [m3 j (by omega)]; exact m1 j hj
      · rw [k3]; exact k1

theorem callNS_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), 8 < ar f → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), k < 8 → s.r k = encode vs[k]) →
      (∀ j (h : 8 + j < vs.length), s.out j = encode vs[8 + j]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (args : SirZAsm.E) (a d : Nat) (har : ar f = args.argList.length) (hgt : ¬ args.argList.length ≤ 8)
    (hl : ∀ x ∈ args.argList, x.lits2c)
    (hc : ∀ x ∈ args.argList, ∀ a d, CompOkS nov Φ Dom Stp ρ base tgt P x a d) :
    ∀ s : St, s.pc = a → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (compileS2 nov base tgt a d (.callN f args))[k]? = some x → P[a + k]? = some x) →
      (∀ x ∈ args.argList, Term Φ Dom ρ x) →
      ((∀ v ∈ semArgs Φ ρ args, ∃ z, v = some z) → Dom f (semArgs Φ ρ args)) →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = a + (compileS2 nov base tgt a d (.callN f args)).size ∧
        s'.r 0 = encode (sem2 Φ ρ (.callN f args)) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hns hm hG hT hD
  have hcode : compileS2 nov base tgt a d (.callN f args) = argsCodeS nov base tgt 0 a d args.argList
      ++ siteTailS nov base tgt (a + (argsCodeS nov base tgt 0 a d args.argList).size) d f args.argList := by
    simp [compileS2, hgt, compileArgsS_eq]
  rw [hcode] at hG ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := args2S_ok_deep nov Φ Dom Stp ρ base tgt P args.argList hc hT 0 a d s hs hns hm (place_left hG)
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEndS_okc_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt ar P hcall args.argList hl d f _ har (by omega)
    (by intro hh; rw [← semArgs_eq]; apply hD; intro v hv; rw [semArgs_eq] at hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact hh x hx)
    (place_right hG) s1 p1 (fun w hw => hns w (hw.trans k1)) (by
      intro j hj hn
      apply hs1 j hj
      rw [lateAtS_get args.argList j hj] at hn; exact hn)
  refine ⟨s5, h1.trans h5, ?_, ?_, ?_, ?_⟩
  · rw [p5]; simp only [Array.size_append]; omega
  · rw [r5]; simp [sem2, semArgs_eq]
  · intro j hj; rw [m5]; exact m1 j hj
  · rw [k5]; exact k1


#print axioms SirZBody.callNS_ok_deep
#print axioms SirZBody.callEndS_okc_deep
#print axioms SirZBody.stkL_ok_deep
end SirZBody
