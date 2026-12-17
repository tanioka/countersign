import SirZLoopU
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (V): `Steps2` の代わりに `PathS` で運ぶ道具と、`callEnd_ok` の深さ版(SirZLoopV)

`StepsS P Stp s t`: `Stp` に途中で当たらない道(歩数は隠す)。`Steps2` の補題(`trans`・`go'`・`embed_at`)の深さ版を作り、
呼びを含む補題群(`callEnd_ok` → `call1_ok` → … → `compileS2_ok` → `loop_ok`)を順に深さ版にする。
各状態のスタックが `X` のとき止まらない(`hns`)ことを仮定して持ち回る。
-/
namespace SirZBody

def StepsS (P : Array I2) (Stp : St → Prop) (s t : St) : Prop := ∃ m, PathS P Stp m s t

theorem StepsS.refl {P : Array I2} {Stp : St → Prop} (s : St) : StepsS P Stp s s := ⟨0, PathS.here s⟩

theorem StepsS.trans {P : Array I2} {Stp : St → Prop} {a b c : St} (h1 : StepsS P Stp a b) (h2 : StepsS P Stp b c) :
    StepsS P Stp a c := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨j, hj⟩ := h2; exact ⟨k + j, hk.trans hj⟩

theorem StepsS.toSteps2 {P : Array I2} {Stp : St → Prop} {a b : St} (h : StepsS P Stp a b) : Steps2 P a b :=
  h.elim fun _ hk => hk.toSteps2

theorem StepsS.go' {P : Array I2} {Stp : St → Prop} {s s2 : St} (hn : ¬ Stp s) (i : I2) (k : Nat) (hk : s.pc = k)
    (h : P[k]? = some i) (h2 : StepsS P Stp (step2 i s) s2) : StepsS P Stp s s2 := by
  have hlt : k < P.size := (Array.getElem?_eq_some_iff.mp h).1
  have hget : P[s.pc] = i := by subst hk; exact (Array.getElem?_eq_some_iff.mp h).2
  obtain ⟨m, hm⟩ := h2
  exact ⟨m + 1, PathS.go m s s2 hn (by omega) (by rw [hget]; exact hm)⟩

theorem embed_atS {q : Array I} {s c : St} {Stp : St → Prop} (hns : ∀ u : St, u.stk = s.stk → ¬ Stp u)
    (h : Steps q { s with pc := 0 } c) (P : Array I2) (b : Nat) (hs : s.pc = b)
    (hP : ∀ k x, (q.map I2.base)[k]? = some x → P[b + k]? = some x) :
    StepsS P Stp s { c with pc := c.pc + b } := by
  have hP' : ∀ i (hi : i < q.size), ∃ h : b + i < P.size, P[b + i] = I2.base q[i] := by
    apply emb_hP
    intro i hi
    exact hP i _ (by simp [hi])
  obtain ⟨m, hm⟩ := PathS.embed (Stp := Stp) s.stk hns h rfl P b hP'
  have e : ({ { s with pc := 0 } with pc := ({ s with pc := 0 } : St).pc + b } : St) = s := by
    cases s; simp_all
  rw [e] at hm; exact ⟨m, hm⟩

theorem callEnd_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List SirZAsm.E) (hl : ∀ a ∈ as, a.lits2) (d f a' : Nat) (har : ar f = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTail nov base tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (s : St) (hs : s.pc = a') (hns : ∀ u : St, u.stk = s.stk → ¬ Stp u) (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', StepsS P Stp s s' ∧ s'.pc = a' + (siteTail nov base tgt a' d f as).size ∧
      s'.r 0 = encode (callSem (Φ f) (as.map (sem2 Φ ρ))) ∧ s'.m = s.m ∧ s'.stk = s.stk := by
  obtain ⟨s1, h1, k1, m1, A, B⟩ := tail_okL nov Φ hΦ hnov ρ hρ hvs base as hl d { s with pc := 0 } rfl
    (by intro j hj hn; exact hslot j hj hn)
  have hT : ∀ k x, ((tailIL nov base d as).map I2.base)[k]? = some x → P[a' + k]? = some x := by
    intro k x hk
    apply hG
    have hlt : k < (tailIL nov base d as).size := by
      cases Nat.lt_or_ge k (tailIL nov base d as).size with
      | inl h => exact h
      | inr h => simp [Array.getElem?_eq_none (by simpa using h)] at hk
    have hpre := siteTail_pre nov base tgt a' d f as k hlt
    rw [hpre]
    simp [Array.getElem?_eq_getElem hlt] at hk
    rw [hk]
  have hemb := embed_atS hns h1 P a' hs hT
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a' } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  have hu0k : u0.stk = s.stk := by rw [hu0]; simpa using k1
  have hsz := siteTail_size nov base tgt a' d f as
  by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
  · obtain ⟨hpc1, hr1⟩ := A hall
    have hu0pc : u0.pc = a' + (tailIL nov base d as).size := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.bl ((tgt f : Int) - ((a' : Int) + ((tailIL nov base d as).size : Nat)))) u0 := ⟨_, rfl⟩
    have u1pc : u1.pc = tgt f := by
      simp [hu1, step2, hu0pc]; omega
    have u1lr : u1.lr = a' + (tailIL nov base d as).size + 1 := by simp [hu1, step2, hu0pc]
    have g1 : StepsS P Stp u0 u1 := by
      rw [hu1]; exact StepsS.go' (hns _ hu0k) _ (a' + (tailIL nov base d as).size) hu0pc
        (hG _ _ (siteTail_bl nov base tgt a' d f as)) (StepsS.refl _)
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hcall f (as.map (sem2 Φ ρ)) u1 u1pc (by simp [har]) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact hall a ha) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact sem2_inR Φ hΦ ρ hρ a (hl a ha)) (by
      intro k hk
      have hk' : k < as.length := by simpa using hk
      simp [hu1, step2, hu0, List.getElem_map]; exact hr1 k hk') (fun u hu => hns u (hu.trans (by rw [hu1]; simp [step2, hu0k]))) (hD hall)
    have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
    have hcs : callSem (Φ f) (as.map (sem2 Φ ρ)) = Φ f (as.map (sem2 Φ ρ)) := by simp [callSem, hvall]
    have u2pc : u2.pc = a' + (tailIL nov base d as).size + 1 := by rw [p2, u1lr]
    have hmk : u2.m = s.m := by rw [m2]; simp [hu1, step2, hu0, m1]
    have hstk2 : u2.stk = s.stk := by rw [k2]; simp [hu1, step2, hu0, k1]
    by_cases hany : as.any (mb nov) = true
    · obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.b 2)) u2 := ⟨_, rfl⟩
      have g3 : StepsS P Stp u2 u3 := by
        rw [hu3]; exact StepsS.go' (hns _ hstk2) _ (a' + ((tailIL nov base d as).size + 1)) (by rw [u2pc]; omega)
          (hG _ _ (siteTail_b2 nov base tgt a' d f as hany)) (StepsS.refl _)
      refine ⟨u3, hemb.trans (g1.trans (g2.trans g3)), ?_, ?_, ?_, ?_⟩
      · simp [hu3, step2, step, u2pc, hsz, hany]; omega
      · rw [hcs]; simp [hu3, step2, step, r2]
      · simp [hu3, step2, step, hmk]
      · simp [hu3, step2, step, hstk2]
    · refine ⟨u2, hemb.trans (g1.trans g2), ?_, ?_, hmk, hstk2⟩
      · rw [u2pc, hsz]; simp [hany]; omega
      · rw [hcs]; exact r2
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
          obtain ⟨z, hz⟩ := mb_sound2 nov Φ hΦ hnov ρ hρ hvs a (hl a ha) h
          rw [hn] at hz; cases hz
    have hu0pc : u0.pc = a' + ((tailIL nov base d as).size + 2) := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.movz 0)) u0 := ⟨_, rfl⟩
    have g3 : StepsS P Stp u0 u3 := by
      rw [hu3]; exact StepsS.go' (hns _ hu0k) _ (a' + ((tailIL nov base d as).size + 2)) hu0pc
        (hG _ _ (siteTail_mz nov base tgt a' d f as hany)) (StepsS.refl _)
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



/-- `CompOk` の深さ版: `StepsS P Stp` で運ぶ。`hns` は、走らせる状態のスタックのままなら止まらない -/
def CompOkS (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (Stp : St → Prop) (ρ : Nat → Option Int)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : SirZAsm.E) (a d : Nat) : Prop :=
  ∀ s : St, s.pc = a → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ k < base, s.m k = encode (ρ k)) →
    (∀ k x, (compileS2 nov base tgt a d e)[k]? = some x → P[a + k]? = some x) → Term Φ Dom ρ e →
    ∃ s', StepsS P Stp s s' ∧ s'.pc = a + (compileS2 nov base tgt a d e).size ∧
      s'.r 0 = encode (sem2 Φ ρ e) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk

theorem argPh_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (Stp : St → Prop)
    (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : SirZAsm.E) (a dd : Nat)
    (ih : CompOkS nov Φ Dom Stp ρ base tgt P e a dd) :
    ∀ s : St, s.pc = a → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argCode nov base tgt a dd e)[k]? = some x → P[a + k]? = some x) → Term Φ Dom ρ e →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = a + (argCode nov base tgt a dd e).size ∧
        (lateN e = none → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧
        (∀ j < base + dd, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hns hm hG hT
  by_cases hl : (lateN e).isSome = true
  · refine ⟨s, by simpa [argCode, hl] using StepsS.refl s, by simp [argCode, hl, hs], ?_, fun _ _ => rfl, rfl⟩
    intro hn; simp [hn] at hl
  · have hn : lateN e = none := by simpa using hl
    have hc : argCode nov base tgt a dd e = compileS2 nov base tgt a dd e ++ #[I2.base (I.str 0 (base + dd))] := by
      simp [argCode, hl]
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

theorem call1_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x : SirZAsm.E) (a d : Nat) (har : ar f = 1) (hx : x.lits2) (ih : CompOkS nov Φ Dom Stp ρ base tgt P x a d) :
    CompOkS nov Φ Dom Stp ρ base tgt P (.call1 f x) a d := by
  intro s hs hns hm hG hTm
  have hc : compileS2 nov base tgt a d (.call1 f x) = argCode nov base tgt a d x
      ++ siteTail nov base tgt (a + (argCode nov base tgt a d x).size) d f [x] := by simp [compileS2, argCode]
  rw [hc] at hG ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_ok_deep nov Φ Dom Stp ρ base tgt P x a d ih s hs hns hm (place_left hG) hTm.1
  obtain ⟨s3, h3, p3, r3, m3, k3⟩ := callEnd_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt ar P hcall [x]
    (by intro a ha; simp at ha; subst ha; exact hx) d f _ (by simpa using har)
    (by intro hh; apply hTm.2; intro v hv; simp at hv; subst hv; exact hh x (by simp))
    (by simpa [Nat.add_assoc] using place_right hG) s1 p1 (fun u hu => hns u (hu.trans k1))
    (by intro j hj hn; simp at hj; subst hj; simpa using hs1 hn)
  refine ⟨s3, h1.trans h3, ?_, ?_, ?_, ?_⟩
  · rw [p3]; simp only [Array.size_append]; omega
  · rw [r3]; rfl
  · intro j hj; rw [m3]; exact m1 j hj
  · rw [k3]; exact k1


theorem neg2_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : SirZAsm.E) (a d : Nat) (he : e.lits2) (hne : ∀ n, e ≠ .lit n)
    (ih : CompOkS nov Φ Dom Stp ρ base tgt P e a d) : CompOkS nov Φ Dom Stp ρ base tgt P (.neg e) a d := by
  intro s hs hns hm hG hTm
  rw [compileS2_neg nov base tgt a d e hne] at hG ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hns hm (place_left hG) hTm
  have hin : InR (sem2 Φ ρ e) := sem2_inR Φ hΦ ρ hρ e he
  have hT := negTail_ok (mb nov e) { s1 with pc := 0 } rfl (sem2 Φ ρ e) hin r1
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs e he hf)
  have h5 : Steps (negTail (mb nov e)) { s1 with pc := 0 } (run (negTail (mb nov e)) 10 { s1 with pc := 0 }) :=
    run_steps _ _ _
  have hb := place_right hG
  have h6 := embed_atS (fun u hu => hns u (hu.trans k1)) h5 P (a + (compileS2 nov base tgt a d e).size) p1 (by simpa using hb)
  have hls := Steps.ls_eq h5
  refine ⟨_, h1.trans h6, ?_, ?_, ?_, ?_⟩
  · have := hT.2.1; simp only [Array.size_append, Array.size_map] at this ⊢; omega
  · simp only []; rw [hT.1]; simp [sem2]
  · intro j hj; simp only []; rw [hT.2.2]; exact m1 j hj
  · simp only []; rw [hls.2]; exact k1

theorem op2_simple_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (o : AOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hv : r.maxVar ≤ base) (hsr : simpleR r = true) (ih : CompOkS nov Φ Dom Stp ρ base tgt P l a d) :
    CompOkS nov Φ Dom Stp ρ base tgt P (.op o l r) a d := by
  intro s hs hns hm hG hTm
  have hc : compileS2 nov base tgt a d (.op o l r) = compileS2 nov base tgt a d l ++
      (#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base := by
    simp [compileS2, hsr]
  rw [hc] at hG ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hns hm (place_left hG) hTm.1
  have hrl := simpleR_lits r hsr hr
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  obtain ⟨s2, h2, q2, r2, m2⟩ := opTailS_ok ρ hρ base o (mb nov l) (mb nov r) r (sem2 Φ ρ l) hsr hrl hv
    { s1 with pc := 0 } rfl (by intro k hk; show s1.m k = _; rw [m1 k (by omega)]; exact hm k hk) r1 hin
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs l hl hf)
    (fun hf => by
      obtain ⟨z, hz⟩ := mb_sound2 nov Φ hΦ hnov ρ hρ hvs r hr hf
      exact ⟨z, by rw [← sem2_lits Φ ρ r hrl]; exact hz⟩)
  have h6 := embed_atS (fun u hu => hns u (hu.trans k1)) h2 P (a + (compileS2 nov base tgt a d l).size) p1 (by simpa using place_right hG)
  have hls := Steps.ls_eq h2
  refine ⟨_, h1.trans h6, ?_, ?_, ?_, ?_⟩
  · have := q2; simp only [Array.size_append, Array.size_map] at this ⊢; omega
  · simp only []; rw [r2]; show _ = encode (arith o (sem2 Φ ρ l) (sem2 Φ ρ r)); rw [sem2_lits Φ ρ r hrl]
  · intro j hj; simp only []; rw [m2]; exact m1 j hj
  · simp only []; rw [hls.2]; exact k1


theorem op2_gen_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (o : AOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hsr : simpleR r = false)
    (ihl : CompOkS nov Φ Dom Stp ρ base tgt P l a d)
    (ihr : ∀ a', CompOkS nov Φ Dom Stp ρ base tgt P r a' (d + 1)) :
    CompOkS nov Φ Dom Stp ρ base tgt P (.op o l r) a d := by
  intro s hs hns hm hG hTm
  have hc : compileS2 nov base tgt a d (.op o l r) = compileS2 nov base tgt a d l ++ #[I2.base (I.str 0 (base + d))]
      ++ compileS2 nov base tgt (a + (compileS2 nov base tgt a d l).size + 1) (d + 1) r
      ++ (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base := by
    simp [compileS2, hsr]
  rw [hc] at hG ⊢
  have hG1 := place_left hG
  have hG2 := place_left hG1
  have hGl := place_left hG2
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ihl s hs hns hm hGl hTm.1
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  have hin' : InR (sem2 Φ ρ r) := sem2_inR Φ hΦ ρ hρ r hr
  -- str
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + d)) s1 := ⟨_, rfl⟩
  have e2pc : s2.pc = a + (compileS2 nov base tgt a d l).size + 1 := by simp [hs2, step, p1]
  have hstr : StepsS P Stp s1 s2 := by
    rw [hs2]
    exact StepsS.go' (hns s1 k1) (I2.base (I.str 0 (base + d))) (a + (compileS2 nov base tgt a d l).size) p1
      (by simpa using place_right hG2 0 _ (by simp)) (StepsS.refl _)
  have hns2 : ∀ u : St, u.stk = s2.stk → ¬ Stp u := fun u hu => hns u (hu.trans (by rw [hs2, (step_ls _ _).2]; exact k1))
  have s2m : ∀ j, s2.m j = if j = base + d then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
  have s2ls := step_ls (I.str 0 (base + d)) s1
  obtain ⟨s3, h3, p3, r3, m3, k3⟩ := ihr (a + (compileS2 nov base tgt a d l).size + 1) s2 e2pc hns2 (by
    intro k hk
    have : k ≠ base + d := by omega
    rw [s2m, if_neg this, m1 k (by omega)]; exact hm k hk) (by simpa [Nat.add_assoc] using place_right hG1) hTm.2
  obtain ⟨s4, h4, q4, r4, m4⟩ := opTailN_ok ρ o (mb nov l) (mb nov r) r (base + d) (sem2 Φ ρ l) (sem2 Φ ρ r)
    { s3 with pc := 0 } rfl r3 (by
      have a1 : s3.m (base + d) = s2.m (base + d) := m3 (base + d) (by omega)
      show s3.m (base + d) = _
      rw [a1, s2m, if_pos rfl, r1]) hin hin'
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs l hl hf)
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs r hr hf)
    (fun hf => by have := nzlit_simple r hf; rw [hsr] at this; cases this)
  have h6 := embed_atS (fun u hu => hns2 u (hu.trans k3)) h4 P (a + (compileS2 nov base tgt a d l).size + 1 + (compileS2 nov base tgt (a + (compileS2 nov base tgt a d l).size + 1) (d + 1) r).size)
    p3 (by simpa [Nat.add_assoc] using place_right hG)
  have hls := Steps.ls_eq h4
  refine ⟨_, h1.trans (hstr.trans (h3.trans h6)), ?_, ?_, ?_, ?_⟩
  · have := q4; simp only [Array.size_append, Array.size_map, Array.size_singleton] at this ⊢; omega
  · simp only []; rw [r4]; rfl
  · intro j hj; simp only []; rw [m4]
    show s3.m j = _
    rw [m3 j (by omega), s2m, if_neg (by omega)]; exact m1 j hj
  · simp only []; rw [hls.2]; show s3.stk = _; rw [k3]; rw [hs2, s2ls.2]; exact k1

theorem prep2_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (Stp : St → Prop) (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : SirZAsm.E) (a' dd : Nat)
    (ih : CompOkS nov Φ Dom Stp ρ base tgt P e a' dd)
    (PE : Array I2) (hPE : PE = if simpleR e = true then #[] else compileS2 nov base tgt a' dd e ++ #[I2.base (I.str 0 (base + dd))])
    (s : St) (hs : s.pc = a') (hns : ∀ u : St, u.stk = s.stk → ¬ Stp u) (hm : ∀ k < base, s.m k = encode (ρ k))
    (hG : ∀ k x, PE[k]? = some x → P[a' + k]? = some x) (hTe : Term Φ Dom ρ e) :
    ∃ s', StepsS P Stp s s' ∧ s'.pc = a' + PE.size ∧ (∀ j < base + dd, s'.m j = s.m j) ∧
      (simpleR e = false → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧ s'.stk = s.stk := by
  by_cases hsim : simpleR e = true
  · rw [hPE, if_pos hsim]
    refine ⟨s, StepsS.refl _, ?_, ?_, ?_, rfl⟩
    · simp [hs]
    · intro _ _; rfl
    · intro hf; rw [hsim] at hf; cases hf
  · have hsim' : simpleR e = false := by simpa using hsim
    rw [hPE, if_neg hsim] at hG ⊢
    obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hns hm (place_left hG) hTe
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + dd)) s1 := ⟨_, rfl⟩
    have hstr : StepsS P Stp s1 s2 := by
      rw [hs2]
      exact StepsS.go' (hns s1 k1) (I2.base (I.str 0 (base + dd))) (a' + (compileS2 nov base tgt a' dd e).size) p1
        (by simpa using place_right hG 0 _ (by simp)) (StepsS.refl _)
    have s2m : ∀ j, s2.m j = if j = base + dd then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
    refine ⟨s2, h1.trans hstr, ?_, ?_, ?_, ?_⟩
    · simp [hs2, step, p1]; omega
    · intro j hj; rw [s2m, if_neg (by omega)]; exact m1 j hj
    · intro _; rw [s2m, if_pos rfl, r1]
    · rw [hs2, (step_ls _ _).2]; exact k1

theorem cmp2_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (c : CmpOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hvl : l.maxVar ≤ base) (hvr : r.maxVar ≤ base)
    (ihl : ∀ a d, CompOkS nov Φ Dom Stp ρ base tgt P l a d) (ihr : ∀ a d, CompOkS nov Φ Dom Stp ρ base tgt P r a d) :
    CompOkS nov Φ Dom Stp ρ base tgt P (.cmp c l r) a d := by
  intro s hs hns hm hG hTm
  let d1 := if simpleR l = true then d else d + 1
  have hc : compileS2 nov base tgt a d (.cmp c l r) =
      (if simpleR l = true then #[] else compileS2 nov base tgt a d l ++ #[I2.base (I.str 0 (base + d))])
      ++ (if simpleR r = true then #[] else compileS2 nov base tgt
          (a + (if simpleR l = true then #[] else compileS2 nov base tgt a d l ++ #[I2.base (I.str 0 (base + d))]).size) d1 r
          ++ #[I2.base (I.str 0 (base + d1))])
      ++ (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)]
        ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d))).map I2.base := by
    simp [compileS2, d1]
  rw [hc] at hG ⊢
  have hG1 := place_left hG
  have hGL := place_left hG1
  have hGR := place_right hG1
  have hGT := place_right hG
  obtain ⟨sA, hA, pA, mA, eA, kA⟩ := prep2_ok_deep nov Φ Dom Stp ρ base tgt P l a d (ihl a d) _ rfl s hs hns hm hGL hTm.1
  obtain ⟨sB, hB, pB, mB, eB, kB⟩ := prep2_ok_deep nov Φ Dom Stp ρ base tgt P r _ d1 (ihr _ d1) _ rfl sA
    pA (fun u hu => hns u (hu.trans kA)) (by intro k hk; rw [mA k (by omega)]; exact hm k hk) hGR hTm.2
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  have hin' : InR (sem2 Φ ρ r) := sem2_inR Φ hΦ ρ hρ r hr
  obtain ⟨sC, hC, qC, rC, mC⟩ := cmpRest_ok ρ base d d1 c (mb nov l) (mb nov r) l r (sem2 Φ ρ l) (sem2 Φ ρ r)
    (fun h => ⟨simpleR_lits l h hl, hvl, (sem2_lits Φ ρ l (simpleR_lits l h hl))⟩)
    (fun h => ⟨simpleR_lits r h hr, hvr, (sem2_lits Φ ρ r (simpleR_lits r h hr))⟩)
    hin hin'
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs l hl hf)
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs r hr hf)
    { sB with pc := 0 } rfl (by intro k hk; show sB.m k = _; rw [mB k (by (show k < base + d1; simp only [d1]; split <;> omega)), mA k (by omega)]; exact hm k hk)
    (fun hf => by
      have h1 : d1 = d + 1 := by simp [d1, hf]
      show sB.m (base + d) = _
      rw [mB (base + d) (by omega), eA hf])
    (fun hf => by exact eB hf)
  have h6 := embed_atS (fun u hu => hns u (hu.trans (kB.trans kA))) hC P _ pB (by simpa [Nat.add_assoc] using hGT)
  refine ⟨_, hA.trans (hB.trans h6), ?_, ?_, ?_, ?_⟩
  · have := qC; simp only [Array.size_append, Array.size_map] at this pB ⊢; omega
  · simp only []; rw [rC]; rfl
  · intro j hj; simp only []; rw [mC]
    show sB.m j = _
    rw [mB j (by (show j < base + d1; simp only [d1]; split <;> omega)), mA j hj]
  · have hls := Steps.ls_eq hC
    simp only []; rw [hls.2]; show sB.stk = _; rw [kB, kA]
theorem call2_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x y : SirZAsm.E) (a d : Nat) (har : ar f = 2) (hx : x.lits2) (hy : y.lits2)
    (ihx : CompOkS nov Φ Dom Stp ρ base tgt P x a d) (ihy : ∀ a', CompOkS nov Φ Dom Stp ρ base tgt P y a' (d + 1)) :
    CompOkS nov Φ Dom Stp ρ base tgt P (.call2 f x y) a d := by
  intro s hs hns hm hG hTm
  have hc : compileS2 nov base tgt a d (.call2 f x y) = argCode nov base tgt a d x
      ++ argCode nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) y
      ++ siteTail nov base tgt (a + (argCode nov base tgt a d x).size
          + (argCode nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) y).size) d f [x, y] := by
    simp [compileS2, argCode]
  rw [hc] at hG ⊢
  have hG1 := place_left hG
  have hGx := place_left hG1
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_ok_deep nov Φ Dom Stp ρ base tgt P x a d ihx s hs hns hm hGx hTm.1
  obtain ⟨s2, h2, p2, hs2, m2, k2⟩ := argPh_ok_deep nov Φ Dom Stp ρ base tgt P y _ (d + 1) (ihy _) s1 p1 (fun u hu => hns u (hu.trans k1))
    (by intro k hk; rw [m1 k (by omega)]; exact hm k hk) (by simpa [Nat.add_assoc] using place_right hG1) hTm.2.1
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt ar P hcall [x, y]
    (by intro a ha; simp at ha; cases ha with | inl h => subst h; exact hx | inr h => subst h; exact hy) d f _ (by simpa using har)
    (by intro hh; apply hTm.2.2; intro v hv; simp at hv; cases hv with | inl h => subst h; exact hh x (by simp) | inr h => subst h; exact hh y (by simp))
    (by simpa [Nat.add_assoc] using place_right hG) s2 p2 (fun u hu => hns u (hu.trans (k2.trans k1)))
    (by
      intro j hj hn
      have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
      cases hj' with
      | inl h => subst h
                 simp at hn ⊢
                 rw [m2 (base + d) (by omega)]; exact hs1 hn
      | inr h => subst h
                 simp at hn ⊢
                 have := hs2 hn
                 rw [Nat.add_assoc]; exact this)
  refine ⟨s5, h1.trans (h2.trans h5), ?_, ?_, ?_, ?_⟩
  · rw [p5]; simp only [Array.size_append]; omega
  · rw [r5]; rfl
  · intro j hj; rw [m5, m2 j (by omega)]; exact m1 j hj
  · rw [k5, k2]; exact k1

theorem compileS2_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) :
    ∀ (e : SirZAsm.E), e.lits2 → e.arOk ar → e.maxVar ≤ base → ∀ a d, CompOkS nov Φ Dom Stp ρ base tgt P e a d := by
  intro e
  induction e with
  | anil => intro hl; exact hl.elim
  | acons a r _ _ => intro hl; exact hl.elim
  | callN f a _ => intro hl; exact hl.elim
  | lit n =>
      intro hl _ _ a d s hs hns hm hG _
      have hl' : -M ≤ n ∧ n ≤ M := hl
      have hc : clamp n = some n := by simp [clamp, hl']
      have hg : P[a]? = some (I2.base (I.movi 0 n)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
      refine ⟨step (I.movi 0 n) s, StepsS.go' (hns s rfl) (I2.base (I.movi 0 n)) a hs hg (StepsS.refl _), ?_, ?_, ?_, ?_⟩
      · simp [step, St.set, hs, compileS2]
      · simp [step, St.set, sem2, hc, encode]
      · intro j _; simp [step, St.set]
      · simp [step, St.set]
  | var k =>
      intro _ _ hv a d s hs hns hm hG _
      have hg : P[a]? = some (I2.base (I.ldr 0 k)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
      refine ⟨step (I.ldr 0 k) s, StepsS.go' (hns s rfl) (I2.base (I.ldr 0 k)) a hs hg (StepsS.refl _), ?_, ?_, ?_, ?_⟩
      · simp [step, St.set, hs, compileS2]
      · simp [step, St.set, sem2, hm k (by simp [E.maxVar] at hv; omega)]
      · intro j _; simp [step, St.set]
      · simp [step, St.set]
  | neg e ih =>
      intro hl har hv a d
      by_cases hlit : ∃ n, e = .lit n
      · obtain ⟨n, rfl⟩ := hlit
        intro s hs hns hm hG hTm
        have hl' : -M ≤ n ∧ n ≤ M := hl
        have hc : clamp n = some n := by simp [clamp, hl']
        have hg : P[a]? = some (I2.base (I.movi 0 (-n))) := by
          simpa [compileS2] using hG 0 _ (by simp [compileS2])
        refine ⟨step (I.movi 0 (-n)) s, StepsS.go' (hns s rfl) (I2.base (I.movi 0 (-n))) a hs hg (StepsS.refl _), ?_, ?_, ?_, ?_⟩
        · simp [step, St.set, hs, compileS2]
        · simp [step, St.set, sem2, hc, encode]
        · intro j _; simp [step, St.set]
        · simp [step, St.set]
      · exact neg2_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt P e a d hl (fun n h => hlit ⟨n, h⟩)
          (ih hl har (by simpa [E.maxVar] using hv) a d)
  | cmp c l r ihl ihr =>
      intro hl har hv a d
      exact cmp2_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt P c l r a d hl.1 hl.2
        (by simp only [E.maxVar] at hv; omega) (by simp only [E.maxVar] at hv; omega)
        (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega)) (ihr hl.2 har.2 (by simp only [E.maxVar] at hv; omega))
  | op o l r ihl ihr =>
      intro hl har hv a d
      by_cases hsr : simpleR r = true
      · exact op2_simple_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt P o l r a d hl.1 hl.2
          (by simp only [E.maxVar] at hv; omega) hsr (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega) a d)
      · have hsr' : simpleR r = false := by simpa using hsr
        exact op2_gen_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt P o l r a d hl.1 hl.2 hsr'
          (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega) a d)
          (fun a' => ihr hl.2 har.2 (by simp only [E.maxVar] at hv; omega) a' (d + 1))
  | call1 f x ih =>
      intro hl har hv a d
      exact call1_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt ar P hcall f x a d har.1 hl (ih hl har.2 (by simpa [E.maxVar] using hv) a d)
  | call2 f x y ihx ihy =>
      intro hl har hv a d
      exact call2_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt ar P hcall f x y a d har.1 hl.1 hl.2
        (ihx hl.1 har.2.1 (by simp only [E.maxVar] at hv; omega) a d)
        (fun a' => ihy hl.2 har.2.2 (by simp only [E.maxVar] at hv; omega) a' (d + 1))

theorem args2L_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (Stp : St → Prop) (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) :
    ∀ (as : List SirZAsm.E), (∀ x ∈ as, ∀ a d, CompOkS nov Φ Dom Stp ρ base tgt P x a d) → (∀ x ∈ as, Term Φ Dom ρ x) →
    ∀ (a d : Nat) (s : St), s.pc = a → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argsCodeL nov base tgt a d as)[k]? = some x → P[a + k]? = some x) →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = a + (argsCodeL nov base tgt a d as).size ∧
        (∀ i (h : i < as.length), lateN as[i] = none → s'.m (base + d + i) = encode (sem2 Φ ρ as[i])) ∧
        (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro as
  induction as with
  | nil =>
      intro _ _ a d s hs _ _ _
      exact ⟨s, StepsS.refl _, by simp [argsCodeL, hs], by simp, by simp, rfl⟩
  | cons x xs ih =>
      intro hc ht a d s hs hns hm hG
      have hG0 : ∀ k y, (argCode nov base tgt a d x ++
          argsCodeL nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) xs)[k]? = some y → P[a + k]? = some y := by
        simpa [argsCodeL] using hG
      obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_ok_deep nov Φ Dom Stp ρ base tgt P x a d (hc x (by simp) a d) s hs hns hm
        (place_left hG0) (ht x (by simp))
      obtain ⟨s3, h3, p3, n3, m3, k3⟩ := ih (fun y hy => hc y (by simp [hy])) (fun y hy => ht y (by simp [hy]))
        (a + (argCode nov base tgt a d x).size) (d + 1) s1 p1 (fun u hu => hns u (hu.trans k1)) (by
          intro k hk; rw [m1 k (by omega)]; exact hm k hk)
        (by simpa [Nat.add_assoc] using place_right hG0)
      refine ⟨s3, h1.trans h3, ?_, ?_, ?_, ?_⟩
      · rw [p3]; simp [argsCodeL]; omega
      · intro i hi hn
        cases i with
        | zero =>
            simp only [Nat.add_zero]
            rw [m3 (base + d) (by omega)]; exact hs1 (by simpa using hn)
        | succ i =>
            have := n3 i (by simpa using hi) (by simpa using hn)
            have e : base + d + (i + 1) = base + (d + 1) + i := by omega
            rw [e, this]; simp
      · intro j hj; rw [m3 j (by omega)]; exact m1 j hj
      · rw [k3]; exact k1

theorem loop_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (Stp : St → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : SirZAsm.E) (as : List SirZAsm.E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a0 : Nat) (hG : ∀ k x, (loopCode nov tgt c v as a0)[k]? = some x → P[a0 + k]? = some x) :
    ∀ k (ρ : Nat → Option Int), (∀ j, InR (ρ j)) → (∀ j, ∃ z, ρ j = some z) → ∀ (s : St),
      LDom Φ Dom c v as k ρ → s.pc = a0 → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ j < as.length, s.m j = encode (ρ j)) →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = a0 + (loopCode nov tgt c v as a0).size ∧
        s'.r 0 = encode (LΦ Φ c v as k ρ) ∧ s'.stk = s.stk := by
  intro k
  induction k with
  | zero => intro ρ _ _ s hD; exact absurd hD (by simp [LDom])
  | succ k ih =>
      intro ρ hρ hvs s hD hs hns hm
      obtain ⟨V, hV⟩ : ∃ V, V = lpV nov tgt c v as.length a0 := ⟨_, rfl⟩
      obtain ⟨A, hA⟩ : ∃ A, A = argsCodeL nov as.length tgt (a0 + lpFo nov tgt c v as.length a0) 0 as := ⟨_, rfl⟩
      obtain ⟨St', hSt⟩ : ∃ St', St' = stTail nov as.length 0 as (a0 + lpFo nov tgt c v as.length a0 + A.size) a0 := ⟨_, rfl⟩
      have hCs : (compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).size = (compileC nov as.length 0 0 c).size :=
        compileC_size nov as.length c 0 _ 0
      have hFo : lpFo nov tgt c v as.length a0 = (compileC nov as.length 0 0 c).size + V.size + 1 := by
        rw [hV]; rfl
      have hlc : loopCode nov tgt c v as a0 =
          ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ V) ++
            #[I2.base (I.b ((A ++ St').size + 1))] ++ (A ++ St') := by
        simp only [loopCode, lpT, loopT, hV, hA, hSt]
      have hVs : V = compileS2 nov as.length tgt (a0 + (compileC nov as.length 0 0 c).size) 0 v := by rw [hV]; rfl
      rw [hlc] at hG
      have hG1 := place_left hG
      have hG2 := place_left hG1
      have hGC := place_left hG2
      have hGV : ∀ k x, V[k]? = some x → P[(a0 + ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base).size) + k]? = some x :=
        place_right hG2
      have hGJ := place_right hG1
      have hGT := place_right hG
      -- 条件
      obtain ⟨s1, hC, hct, hcf, hcm⟩ := compileC_ok nov hnov1 ρ hρ hvs as.length c 0 (lpFo nov tgt c v as.length a0)
        { s with pc := 0 } hc hcv rfl (by intro j hj; exact hm j hj) (by rw [hCs, hFo]; omega)
      have hCe := embed_atS hns hC P a0 hs hGC
      have hCmm : ∀ j < as.length, s1.m j = s.m j := fun j hj => by simpa using hcm j (by omega)
      have hCstk := Steps.ls_eq hC
      have hns1 : ∀ u : St, u.stk = s1.stk → ¬ Stp u := fun u hu => hns u (hu.trans hCstk.2)
      by_cases hct' : ctruth ρ c = true
      · -- 条件が成り立つ: 値 `v`
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + (compileC nov as.length 0 0 c).size := by
          simp [hct hct', hCs]; omega
        have hcomp := compileS2_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs as.length tgt ar P hcall v hv.1 hv.2.1 hv.2.2
          (a0 + (compileC nov as.length 0 0 c).size) 0
        obtain ⟨s2, h2, p2, r2, _, k2⟩ := hcomp { s1 with pc := s1.pc + a0 } hpc1 hns1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
          (by
            intro k x hk
            rw [← hVs] at hk
            have := hGV k x hk
            simpa [hCs, Nat.add_assoc] using this)
          ((hD.1 hct'))
        rw [← hVs] at p2
        have hJpos : s2.pc = a0 + ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ V).size := by
          rw [p2]; simp [hCs]; omega
        have g3 : StepsS P Stp s2 (step (I.b ((A ++ St').size + 1)) s2) :=
          StepsS.go' (hns _ (k2.trans hCstk.2)) (I2.base (I.b ((A ++ St').size + 1))) _ hJpos (by simpa using hGJ 0 _ (by simp)) (StepsS.refl _)
        refine ⟨_, ((hCe.trans h2).trans g3), ?_, ?_, ?_⟩
        · rw [hlc]; simp [step, hJpos, hCs]; omega
        · simp [step, r2, LΦ, hct']
        · simp [step]; rw [k2]; simp [hCstk.2]
      · have hcf' : ctruth ρ c = false := by simpa using hct'
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + lpFo nov tgt c v as.length a0 := by
          simp [hcf hcf']; omega
        have hFo' : a0 + ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ V ++
            #[I2.base (I.b ((A ++ St').size + 1))]).size = a0 + lpFo nov tgt c v as.length a0 := by
          simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs]; omega
        have hGT' : ∀ k x, (A ++ St')[k]? = some x → P[(a0 + lpFo nov tgt c v as.length a0) + k]? = some x := by
          intro k x hk; have := hGT k x hk; rw [hFo'] at this; exact this
        have hGA := place_left hGT'
        have hGS := place_right hGT'
        have hGS' : ∀ k x, ((stI nov as.length 0 as).map I2.base ++ #[I2.bk (a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size - a0), I2.base (I.movz 0)])[k]? = some x →
            P[(a0 + lpFo nov tgt c v as.length a0 + A.size) + k]? = some x := by
          have := hGS; rw [hSt] at this; unfold stTail at this; exact this
        have hGI := place_left hGS'
        have hGB := place_right hGS'
        have hcompA : ∀ x ∈ as, ∀ a d, CompOkS nov Φ Dom Stp ρ as.length tgt P x a d := fun x hx =>
          compileS2_ok_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs as.length tgt ar P hcall x (has x hx).1 (has x hx).2.1 (has x hx).2.2
        have hDt := hD.2 hcf'
        obtain ⟨s3, h3, p3, m3, n3, k3⟩ := args2L_ok_deep nov Φ Dom Stp ρ as.length tgt P as hcompA hDt.1
          (a0 + lpFo nov tgt c v as.length a0) 0 { s1 with pc := s1.pc + a0 } hpc1 hns1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
          (by rw [← hA]; exact hGA)
        rw [← hA] at p3
        obtain ⟨s4, h4, k4, hall4, hnone4⟩ := stI_ok nov Φ hΦ hnov ρ hρ hvs as.length as (fun x hx => (has x hx).1) 0
          { s3 with pc := 0 } rfl (by intro j hj hn; exact m3 j hj hn)
        have hs3stk : s3.stk = s.stk := by rw [k3]; exact hCstk.2
        have h4e := embed_atS (fun u hu => hns u (hu.trans hs3stk)) h4 P (a0 + lpFo nov tgt c v as.length a0 + A.size) p3 hGI
        have hs4stk : s4.stk = s3.stk := k4
        by_cases hall : ∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z
        · obtain ⟨hp4, hm4⟩ := hall4 hall
          have hbk : ({ s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) } : St).pc =
              (a0 + lpFo nov tgt c v as.length a0 + A.size) + (stI nov as.length 0 as).size := by
            simp [hp4]; omega
          obtain ⟨s5, hs5⟩ : ∃ s5, s5 = step2 (I2.bk (a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size - a0))
              { s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) } := ⟨_, rfl⟩
          have g5 : StepsS P Stp { s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) } s5 := by
            rw [hs5]
            exact StepsS.go' (hns _ (hs4stk.trans hs3stk)) _ _ hbk (by simpa using hGB 0 (I2.bk (a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size - a0)) (by simp)) (StepsS.refl _)
          have hvsIn : ∀ v' ∈ as.map (sem2 Φ ρ), InR v' := by
            intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
            exact sem2_inR Φ hΦ ρ hρ x (has x hx).1
          have hvsAll : ∀ v' ∈ as.map (sem2 Φ ρ), ∃ z, v' = some z := by
            intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
            exact hall x hx
          obtain ⟨s6, h6, p6, r6, k6⟩ := ih (envOf (as.map (sem2 Φ ρ))) (envOf_inR_gen _ hvsIn) (envOf_some _) s5
            ((hDt.2 hall))
            (by
              rw [hs5]; simp [step2]
              have : a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size -
                  (a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size - a0) = a0 := by
                omega
              rw [hp4]; omega)
            (fun u hu => hns u (hu.trans (by rw [hs5]; simp [step2, hs4stk, hs3stk])))
            (by
              intro j hj
              have hjl : j < (as.map (sem2 Φ ρ)).length := by simpa using hj
              rw [envOf_eq _ hvsAll j hjl]
              rw [hs5]; simp [step2]
              simpa [List.getElem_map] using hm4 j hj)
          have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
          refine ⟨s6, ((hCe.trans h3).trans (h4e.trans (g5.trans h6))), ?_, ?_, ?_⟩
          · exact p6
          · rw [r6]; simp [LΦ, hcf', callSem, hvall]
          · rw [k6, hs5]; simp [step2, hs3stk, hs4stk]
        · have hex : ∃ x ∈ as, sem2 Φ ρ x = none := Classical.byContradiction (fun hn => hall (fun x hx => by
            cases h : sem2 Φ ρ x with
            | none => exact absurd ⟨x, hx, h⟩ hn
            | some z => exact ⟨z, rfl⟩))
          have hp4 := hnone4 hex
          have hmz : ({ s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) } : St).pc =
              (a0 + lpFo nov tgt c v as.length a0 + A.size) + (stI nov as.length 0 as).size + 1 := by
            simp [hp4]; omega
          have hb1 : (a0 + lpFo nov tgt c v as.length a0 + A.size) + (stI nov as.length 0 as).size + 1 =
              (a0 + lpFo nov tgt c v as.length a0 + A.size) + ((stI nov as.length 0 as).map I2.base).size + 1 := by simp
          have g5 : StepsS P Stp { s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) }
              (step (I.movz 0) { s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) }) :=
            StepsS.go' (hns _ (hs4stk.trans hs3stk)) (I2.base (I.movz 0)) _ hmz (by
              have := hGB 1 (I2.base (I.movz 0)) (by simp)
              simpa [hb1, Nat.add_assoc] using this) (StepsS.refl _)
          have hnall : ¬ (as.map (sem2 Φ ρ)).all Option.isSome = true := fun h => hall ((all_some_iff2 Φ ρ as).1 h)
          refine ⟨_, ((hCe.trans h3).trans (h4e.trans g5)), ?_, ?_, ?_⟩
          · rw [hlc]; simp [step, hp4, hSt, stTail_size, hCs]; omega
          · simp [step, St.set, LΦ, hcf', callSem, hnall, encode]
          · simp [step, St.set, hs4stk, hs3stk]

end SirZBody
#print axioms SirZBody.loop_ok_deep
