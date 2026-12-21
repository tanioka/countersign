import SirZArgX
open SirZT SirZArgS SirZF SirZStkArg SirZBody
namespace SirZBody

/-- `stI_ok` の `lits2c` 版(複製) -/
theorem stI_okc (nov : AOp → SirZT.E → SirZT.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List SirZT.E) (hl : ∀ a ∈ as, a.lits2c) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (stI nov base d as) s s' ∧ s'.stk = s.stk ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (stI nov base d as).size ∧ (∀ k (h : k < as.length), s'.m k = encode (sem2 Φ ρ as[k]))) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (stI nov base d as).size + 1) := by
  by_cases hany : as.any (mb nov) = true
  · have hsite : stI nov base d as =
        (#[I.movz 13] ++ guardCode nov base as d ((guardCode nov base as d 0).size + 2 * as.length + 1)) ++ moveCodeL base d (lateAt as) as.length := by
      simp [stI, hany]
    obtain ⟨u1, hu1, up, ur13, ur, um⟩ := L_movz13 #[I.movz 13] (by simp) (by simp) s hs
    have hu1ls := Steps.ls_eq hu1
    obtain ⟨s2, hg, gm, gl, gk, gr13, gall, gnone⟩ := guard_ok2c nov Φ hΦ hnov ρ hρ hvs base as d
      ((guardCode nov base as d 0).size + 2 * as.length + 1) { u1 with pc := 0 } hl
      (by rw [guardCode_size]; omega) rfl ur13 (by
        intro j hj hmj; show u1.m _ = _; rw [um]; exact hslot j hj (by cases hh : lateN as[j] with | none => rfl | some c => exact absurd (lateN_mb nov _ c hh) (by simpa using hmj)))
    have hMG := Steps.append hu1 (by simp [up]) hg
    have hGs : (guardCode nov base as d ((guardCode nov base as d 0).size + 2 * as.length + 1)).size
        = (guardCode nov base as d 0).size := guardCode_size nov base as d _
    by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
    · have gp := gall hall
      obtain ⟨sL, hL, lp, lm1, lm2, ll, lk⟩ := moves_okL base d (lateAt as) as.length { s2 with pc := 0 } rfl
      have hTL := Steps.append hMG (by simp [gp, hGs]; omega) hL
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_⟩
      · show sL.stk = _; rw [lk]; show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · intro _
        refine ⟨?_, ?_⟩
        · show sL.pc + _ = _
          rw [lp, hsite]; simp [hGs, moveCodeL_size]; omega
        · intro k hk
          show sL.m k = _
          rw [lm1 k hk]
          exact moveVal Φ ρ as base d s2.m (fun j hj hn => by
            show s2.m _ = _; rw [gm]; show u1.m _ = _; rw [um]; exact hslot j hj hn) k hk
      · intro hex
        obtain ⟨a, ha, hn⟩ := hex
        obtain ⟨z, hz⟩ := hall a ha
        rw [hn] at hz; cases hz
    · have hex : ∃ a ∈ as, sem2 Φ ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
        cases h : sem2 Φ ρ a with
        | none => exact absurd ⟨a, ha, h⟩ hn
        | some z => exact ⟨z, rfl⟩))
      have gp := gnone hex
      have hTL := (hMG.left (moveCodeL base d (lateAt as) as.length))
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_⟩
      · show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · intro hall'; exact absurd hall' hall
      · intro _
        show s2.pc + 1 = _
        rw [gp, hsite]; simp [hGs, moveCodeL_size]; omega
  · have hn : ∀ a ∈ as, mb nov a = false := by
      intro a ha
      cases h : mb nov a with
      | false => rfl
      | true => exact absurd (by simp [List.any_eq_true]; exact ⟨a, ha, h⟩) hany
    have hG : guardCode nov base as d ((guardCode nov base as d 0).size + 2 * as.length + 1) = #[] :=
      guardCode_nil nov base as d _ hn
    have hsite : stI nov base d as = moveCodeL base d (lateAt as) as.length := by
      simp [stI, hany, hG]
    have hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z := fun a ha =>
      mb_sound2c nov Φ hΦ hnov ρ hρ hvs a (hl a ha) (hn a ha)
    obtain ⟨sL, hL, lp, lm1, lm2, ll, lk⟩ := moves_okL base d (lateAt as) as.length s hs
    refine ⟨sL, by rw [hsite]; exact hL, lk, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_⟩
      · rw [lp, hsite]; simp [moveCodeL_size]
      · intro k hk
        rw [lm1 k hk]; exact moveVal Φ ρ as base d s.m hslot k hk
    · intro hex
      obtain ⟨a, ha, hn'⟩ := hex
      obtain ⟨z, hz⟩ := hall a ha
      rw [hn'] at hz; cases hz

/-!
# `loop_ok_deep` への `callN` の組み込み(項目 3・段階 4e(b)): 切片 4
`loop_ok_deep`(`SirZLoopV`)を `compileS2_ok_deepS`(`callN` 対応)で動かす複製。値・実引数の式が `callN`(8 個まで・9 個以上)を含んでもよい。
-/

theorem loop_ok_deepS (nov : AOp → SirZT.E → SirZT.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (Stp : St → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), ar f ≤ 8 → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (hcallB : ∀ f (vs : List (Option Int)) (s : St), 8 < ar f → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), k < 8 → s.r k = encode vs[k]) →
      (∀ j (h : 8 + j < vs.length), s.out j = encode vs[8 + j]) → (∀ u : St, u.stk = s.stk → ¬ Stp u) → Dom f vs →
      ∃ s', StepsS P Stp s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : SirZT.E) (as : List SirZT.E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2c ∧ v.arOkS ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2c ∧ x.arOkS ar ∧ x.maxVar ≤ as.length)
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
      obtain ⟨s1, hC, hct, hcf, hcm⟩ := compileC_ok nov ρ (fun o l r h => hnov1 o l r h ρ) hρ hvs as.length c 0 (lpFo nov tgt c v as.length a0)
        { s with pc := 0 } hc hcv rfl (by intro j hj; exact hm j hj) (by rw [hCs, hFo]; omega)
      have hCe := embed_atS hns hC P a0 hs hGC
      have hCmm : ∀ j < as.length, s1.m j = s.m j := fun j hj => by simpa using hcm j (by omega)
      have hCstk := Steps.ls_eq hC
      have hns1 : ∀ u : St, u.stk = s1.stk → ¬ Stp u := fun u hu => hns u (hu.trans hCstk.2)
      by_cases hct' : ctruth ρ c = true
      · -- 条件が成り立つ: 値 `v`
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + (compileC nov as.length 0 0 c).size := by
          simp [hct hct', hCs]; omega
        have hcomp := (compileS2_ok_deepS nov Φ Dom hΦ hnov Stp ρ hρ hvs as.length tgt ar P hcall hcallB v).1 hv.1 hv.2.1 hv.2.2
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
          (compileS2_ok_deepS nov Φ Dom hΦ hnov Stp ρ hρ hvs as.length tgt ar P hcall hcallB x).1 (has x hx).1 (has x hx).2.1 (has x hx).2.2
        have hDt := hD.2 hcf'
        obtain ⟨s3, h3, p3, m3, n3, k3⟩ := args2L_ok_deep nov Φ Dom Stp ρ as.length tgt P as hcompA hDt.1
          (a0 + lpFo nov tgt c v as.length a0) 0 { s1 with pc := s1.pc + a0 } hpc1 hns1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
          (by rw [← hA]; exact hGA)
        rw [← hA] at p3
        obtain ⟨s4, h4, k4, hall4, hnone4⟩ := stI_okc nov Φ hΦ hnov ρ hρ hvs as.length as (fun x hx => (has x hx).1) 0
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
            exact sem2_inRc Φ hΦ ρ hρ x (has x hx).1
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

#print axioms SirZBody.loop_ok_deepS
end SirZBody
