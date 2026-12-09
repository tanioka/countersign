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
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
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
      simp [hu1, step2, hu0, List.getElem_map]; exact hr1 k hk') (hD hall)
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



end SirZBody
#print axioms SirZBody.callEnd_ok_deep
