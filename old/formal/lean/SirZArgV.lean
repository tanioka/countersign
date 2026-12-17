import SirZLoopV
import SirZArgT
open SirZAsm SirZArgS SirZF SirZStkArg SirZBody
namespace SirZBody

/-!
# `callN` の深さ対応(項目 3・段階 4e(b)): 切片 1

`callEnd_ok_deep`(`SirZLoopV`)の `callN` 対応版(`lits2c` と `…c` 版の補題を使う)と、それを使う **`callN_ok_deep`**(引数 ≤ 8 の `callN` の意味保存を、
`StepsS`(スタックの深さを見る道)で運ぶ版)。`callN_ok` の深さ版。9 個以上(`callNS_ok` の深さ版)と `compileS2_ok_deep` への組み込みは次の段階。
-/

theorem callEnd_okc_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List SirZAsm.E) (hl : ∀ a ∈ as, a.lits2c) (d f a' : Nat) (har : ar f = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTail nov base tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (s : St) (hs : s.pc = a') (hns : ∀ u : St, u.stk = s.stk → ¬ Stp u) (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', StepsS P Stp s s' ∧ s'.pc = a' + (siteTail nov base tgt a' d f as).size ∧
      s'.r 0 = encode (callSem (Φ f) (as.map (sem2 Φ ρ))) ∧ s'.m = s.m ∧ s'.stk = s.stk := by
  obtain ⟨s1, h1, k1, m1, A, B⟩ := tail_okLc nov Φ hΦ hnov ρ hρ hvs base as hl d { s with pc := 0 } rfl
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
      exact sem2_inRc Φ hΦ ρ hρ a (hl a ha)) (by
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
          obtain ⟨z, hz⟩ := mb_sound2c nov Φ hΦ hnov ρ hρ hvs a (hl a ha) h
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

/-- `callN_ok` の深さ版(引数 ≤ 8): 引数の積み込み(`args2L_ok_deep`)のあと呼びの尾(`callEnd_okc_deep`)。 -/
theorem callN_ok_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (Stp : St → Prop) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (args : SirZAsm.E) (a d : Nat) (har : ar f = args.argList.length) (hle : args.argList.length ≤ 8) (hl : ∀ x ∈ args.argList, x.lits2c)
    (hc : ∀ x ∈ args.argList, ∀ a d, CompOkS nov Φ Dom Stp ρ base tgt P x a d) :
    ∀ s : St, s.pc = a → (∀ u : St, u.stk = s.stk → ¬ Stp u) → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (compileS2 nov base tgt a d (.callN f args))[k]? = some x → P[a + k]? = some x) →
      (∀ x ∈ args.argList, Term Φ Dom ρ x) →
      ((∀ v ∈ semArgs Φ ρ args, ∃ z, v = some z) → Dom f (semArgs Φ ρ args)) →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = a + (compileS2 nov base tgt a d (.callN f args)).size ∧
        s'.r 0 = encode (sem2 Φ ρ (.callN f args)) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hns hm hG hT hD
  have hcode : compileS2 nov base tgt a d (.callN f args) = argsCodeL nov base tgt a d args.argList
      ++ siteTail nov base tgt (a + (argsCodeL nov base tgt a d args.argList).size) d f args.argList := by
    simp [compileS2, hle, compileArgs_eq]
  rw [hcode] at hG ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := args2L_ok_deep nov Φ Dom Stp ρ base tgt P args.argList hc hT a d s hs hns hm (place_left hG)
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_okc_deep nov Φ Dom hΦ hnov Stp ρ hρ hvs base tgt ar P hcall args.argList hl d f _ har
    (by intro hh; rw [← semArgs_eq]; apply hD; intro v hv; rw [semArgs_eq] at hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact hh x hx)
    (place_right hG) s1 p1 (fun u hu => hns u (hu.trans k1)) hs1
  refine ⟨s5, h1.trans h5, ?_, ?_, ?_, ?_⟩
  · rw [p5]; simp only [Array.size_append]; omega
  · rw [r5]; simp [sem2, semArgs_eq]
  · intro j hj; rw [m5]; exact m1 j hj
  · rw [k5]; exact k1

#print axioms callEnd_okc_deep
#print axioms callN_ok_deep
end SirZBody
