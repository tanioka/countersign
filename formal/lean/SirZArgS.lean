import SirZArgN
open SirZAsm

/-!
# 引数 9 個以上の呼び(項目 3・段階 4a): スタック渡しの呼びの尾 `siteTailS` の定義

実機(AArch64)の引数レジスタは `x0..x7` の 8 個まで。9 個目以降は呼びの直前に `[sp, #8j]` へ書く(`I2.sto`)。
`siteTailS` は `siteTail` の一般化: 先頭 8 個は `loadCodeL` で `x0..x7` に読み、残り `n-8` 個は `stkCode`(`ldr x9, 枠; sto x9, j`)で
スタックに書き、`bl` する。見張り(`guardCode`)は **全引数** を見る。遅い字面(`lateN`)は添字 < 8 の引数だけ
(9 個目以降は枠に置いたものを `stkCode` が読むので、字面でも枠に評価して置く)。

ここでは **定義と、`n ≤ 8` なら既存の `siteTail` と同じコードになること**(`siteTailS_eq`)だけを示す。
まだ `compileS2` には載せていない(段階 4b)。
-/

namespace SirZArgS

theorem loadCodeL_congr (base d : Nat) (l1 l2 : Nat → Option Int) :
    ∀ n, (∀ k, k < n → l1 k = l2 k) → loadCodeL base d l1 n = loadCodeL base d l2 n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [loadCodeL]
    rw [ih (fun k hk => h k (by omega))]
    simp [loadI, h n (by omega)]

/-- 引数が 8 個以下なら、`siteTailS` は既存の `siteTail` と同じコード -/
theorem siteTailS_eq (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E)
    (h : as.length ≤ 8) : siteTailS nov base tgt a' d f as = siteTail nov base tgt a' d f as := by
  have h1 : min 8 as.length = as.length := by omega
  have h2 : as.length - 8 = 0 := by omega
  have hL : loadCodeL base d (lateAtS as) as.length = loadCodeL base d (lateAt as) as.length :=
    loadCodeL_congr base d _ _ _ (fun k hk => by simp [lateAtS]; intro h'; omega)
  have hT : tailILS nov base d as = tailIL nov base d as := by
    simp [tailILS, tailIL, h1, h2, hL]
  simp [siteTailS, siteTail, hT, h2, stkCode]


/-! ### 呼びの尾の `I` の部分(見張り + `x0..x7` への読み)の正しさ `tail_okS`(段階 4c-1)
見張りは全引数を見て、読みは先頭 8 個だけ。見張りが落ちる場合は、スタックへの書き・`bl`・`b 2` の後ろの `movz 0` へ飛ぶ(`+ 2*(n-8) + 2`)。 -/

theorem lateAtS_lt (as : List E) (k : Nat) (hk : k < as.length) (h8 : k < 8) : lateAtS as k = lateN as[k] := by
  simp [lateAtS, h8, lateAt_get as k hk]

theorem lateAtS_none_of_nmb (nov : AOp → E → E → Bool) (as : List E) (j : Nat) (hj : j < as.length)
    (h : mb nov as[j] = true) : lateAtS as j = none := by
  by_cases h8 : j < 8
  · rw [lateAtS_lt as j hj h8]
    cases hh : lateN as[j] with
    | none => rfl
    | some c => have := lateN_mb nov _ c hh; rw [h] at this; cases this
  · simp [lateAtS, h8]

theorem tail_okS (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), lateAtS as j = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (tailILS nov base d as) s s' ∧ s'.stk = s.stk ∧ s'.m = s.m ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (tailILS nov base d as).size ∧ ∀ k (h : k < as.length) (hk : k < 8), s'.r k = encode (sem2 Φ ρ as[k])) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (tailILS nov base d as).size + 2 * (as.length - 8) + 2) := by
  by_cases hany : as.any (mb nov) = true
  · have hsite : tailILS nov base d as =
        (#[I.movz 13] ++ guardCode nov base as d ((guardCode nov base as d 0).size + min 8 as.length + 2 * (as.length - 8) + 2)) ++ loadCodeL base d (lateAtS as) (min 8 as.length) := by
      simp [tailILS, hany]
    obtain ⟨u1, hu1, up, ur13, ur, um⟩ := L_movz13 #[I.movz 13] (by simp) (by simp) s hs
    have hu1ls := Steps.ls_eq hu1
    obtain ⟨s2, hg, gm, gl, gk, gr13, gall, gnone⟩ := guard_ok2c nov Φ hΦ hnov ρ hρ hvs base as d
      ((guardCode nov base as d 0).size + min 8 as.length + 2 * (as.length - 8) + 2) { u1 with pc := 0 } hl
      (by rw [guardCode_size]; omega) rfl ur13 (by
        intro j hj hmj; show u1.m _ = _; rw [um]; exact hslot j hj (lateAtS_none_of_nmb nov as j hj hmj))
    have hMG := Steps.append hu1 (by simp [up]) hg
    have hGs : (guardCode nov base as d ((guardCode nov base as d 0).size + min 8 as.length + 2 * (as.length - 8) + 2)).size
        = (guardCode nov base as d 0).size := guardCode_size nov base as d _
    by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
    · have gp := gall hall
      obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_okL base d (lateAtS as) (fun k => (as[k]?.map (sem2 Φ ρ)).getD none) (min 8 as.length)
        { s2 with pc := 0 } rfl (by
          intro k hk hlk
          have hk' : k < as.length := by omega
          show s2.m _ = _
          rw [gm]; show u1.m _ = _; rw [um]
          have := hslot k hk' hlk
          simp [List.getElem?_eq_getElem hk']; exact this) (by
          intro k hk c hc
          have hk' : k < as.length := by omega
          rw [lateAtS_lt as k hk' (by omega)] at hc
          simp [List.getElem?_eq_getElem hk', lateN_sem Φ ρ _ c hc])
      have hTL := Steps.append hMG (by simp [gp, hGs]; omega) hL
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_, ?_⟩
      · show sL.stk = _; rw [lk]; show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · show sL.m = _; rw [lm]; show s2.m = _; rw [gm]; show u1.m = _; rw [um]
      · intro _
        refine ⟨?_, ?_⟩
        · show sL.pc + _ = _
          rw [lp, hsite]; simp [hGs, loadCodeL_size]; omega
        · intro k hk hk8
          show sL.r k = _
          rw [lr k (by omega)]; simp [List.getElem?_eq_getElem hk]
      · intro hex
        obtain ⟨a, ha, hn⟩ := hex
        obtain ⟨z, hz⟩ := hall a ha
        rw [hn] at hz; cases hz
    · have hex : ∃ a ∈ as, sem2 Φ ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
        cases h : sem2 Φ ρ a with
        | none => exact absurd ⟨a, ha, h⟩ hn
        | some z => exact ⟨z, rfl⟩))
      have gp := gnone hex
      have hTL := (hMG.left (loadCodeL base d (lateAtS as) (min 8 as.length)))
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_, ?_⟩
      · show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · show s2.m = _; rw [gm]; show u1.m = _; rw [um]
      · intro hall'; exact absurd hall' hall
      · intro _
        show s2.pc + 1 = _
        rw [gp, hsite]; simp [hGs, loadCodeL_size]; omega
  · have hn : ∀ a ∈ as, mb nov a = false := by
      intro a ha
      cases h : mb nov a with
      | false => rfl
      | true => exact absurd (by simp [List.any_eq_true]; exact ⟨a, ha, h⟩) hany
    have hG : guardCode nov base as d ((guardCode nov base as d 0).size + min 8 as.length + 2 * (as.length - 8) + 2) = #[] :=
      guardCode_nil nov base as d _ hn
    have hsite : tailILS nov base d as = loadCodeL base d (lateAtS as) (min 8 as.length) := by
      simp [tailILS, hany, hG]
    have hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z := fun a ha =>
      mb_sound2c nov Φ hΦ hnov ρ hρ hvs a (hl a ha) (hn a ha)
    obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_okL base d (lateAtS as) (fun k => (as[k]?.map (sem2 Φ ρ)).getD none) (min 8 as.length)
      s hs (by
        intro k hk hlk
        have hk' : k < as.length := by omega
        have := hslot k hk' hlk
        simp [List.getElem?_eq_getElem hk']; exact this) (by
        intro k hk c hc
        have hk' : k < as.length := by omega
        rw [lateAtS_lt as k hk' (by omega)] at hc
        simp [List.getElem?_eq_getElem hk', lateN_sem Φ ρ _ c hc])
    refine ⟨sL, by rw [hsite]; exact hL, lk, lm, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_⟩
      · rw [lp, hsite]; simp [loadCodeL_size]
      · intro k hk hk8
        rw [lr k (by omega)]; simp [List.getElem?_eq_getElem hk]
    · intro hex
      obtain ⟨a, ha, hn'⟩ := hex
      obtain ⟨z, hz⟩ := hall a ha
      rw [hn'] at hz; cases hz





/-! ### 呼びの尾 `siteTailS` の番地(段階 4c-2) -/

theorem siteTailS_size (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) :
    (siteTailS nov base tgt a' d f as).size =
      (tailILS nov base d as).size + 2 * (as.length - 8) + 1 + (if as.any (mb nov) then 2 else 0) := by
  unfold siteTailS; split <;> simp [stkCode_size] <;> omega

theorem siteTailS_pre (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) (i : Nat)
    (hi : i < (tailILS nov base d as).size) :
    (siteTailS nov base tgt a' d f as)[i]? = some (I2.base (tailILS nov base d as)[i]) := by
  unfold siteTailS
  have hk := stkCode_size base (d + 8) (as.length - 8)
  split <;>
  · rw [Array.getElem?_append_left (by simp [hk] <;> omega), Array.getElem?_append_left (by simp [hk] <;> omega),
      Array.getElem?_append_left (by simp <;> omega)]
    simp [hi]

theorem siteTailS_stk (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) (i : Nat)
    (hi : i < 2 * (as.length - 8)) :
    (siteTailS nov base tgt a' d f as)[(tailILS nov base d as).size + i]? = (stkCode base (d + 8) (as.length - 8))[i]? := by
  unfold siteTailS
  have hk := stkCode_size base (d + 8) (as.length - 8)
  split <;>
  · rw [Array.getElem?_append_left (by simp [hk] <;> omega), Array.getElem?_append_left (by simp [hk] <;> omega),
      Array.getElem?_append_right (by simp <;> omega)]
    simp

theorem siteTailS_bl (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) :
    (siteTailS nov base tgt a' d f as)[(tailILS nov base d as).size + 2 * (as.length - 8)]? =
      some (I2.bl ((tgt f : Int) - ((a' : Int) + ((tailILS nov base d as).size + 2 * (as.length - 8) : Nat)))) := by
  unfold siteTailS
  have hk := stkCode_size base (d + 8) (as.length - 8)
  split <;>
  · rw [Array.getElem?_append_left (by simp [hk] <;> omega), Array.getElem?_append_right (by simp [hk])]
    simp [hk]

theorem siteTailS_b2 (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E)
    (h : as.any (mb nov) = true) :
    (siteTailS nov base tgt a' d f as)[(tailILS nov base d as).size + 2 * (as.length - 8) + 1]? = some (I2.base (I.b 2)) := by
  unfold siteTailS
  have hk := stkCode_size base (d + 8) (as.length - 8)
  simp only [h, ite_true]
  rw [Array.getElem?_append_right (by simp [hk] <;> omega)]
  have e : (tailILS nov base d as).size + 2 * (as.length - 8) + 1 -
      (((tailILS nov base d as).map I2.base ++ stkCode base (d + 8) (as.length - 8) ++
        #[I2.bl ((tgt f : Int) - ((a' : Int) + ((tailILS nov base d as).size + 2 * (as.length - 8) : Nat)))]).size) = 0 := by
    simp [hk]; omega
  rw [e]; rfl

theorem siteTailS_mz (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E)
    (h : as.any (mb nov) = true) :
    (siteTailS nov base tgt a' d f as)[(tailILS nov base d as).size + 2 * (as.length - 8) + 2]? = some (I2.base (I.movz 0)) := by
  unfold siteTailS
  have hk := stkCode_size base (d + 8) (as.length - 8)
  simp only [h, ite_true]
  rw [Array.getElem?_append_right (by simp [hk] <;> omega)]
  have e : (tailILS nov base d as).size + 2 * (as.length - 8) + 2 -
      (((tailILS nov base d as).map I2.base ++ stkCode base (d + 8) (as.length - 8) ++
        #[I2.bl ((tgt f : Int) - ((a' : Int) + ((tailILS nov base d as).size + 2 * (as.length - 8) : Nat)))]).size) = 1 := by
    simp [hk]; omega
  rw [e]; rfl


/-! ### 呼びの終わり `callEndS_okc`(段階 4c-3): 引数 9 個以上(スタック渡し)
`tail_okS` で `x0..x7` に読み、`stk_ok` で 9 個目以降を `s.out` に書き、`bl` で呼び先に入る。
呼び先の契約 `hcall` は、`x0..x7` の値に加えて **`s.out j = encode vs[8+j]`**(スタックに積んだ実引数)を受け取る。 -/

theorem callEndS_okc (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), k < 8 → s.r k = encode vs[k]) →
      (∀ j (h : 8 + j < vs.length), s.out j = encode vs[8 + j]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d f a' : Nat) (har : ar f = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTailS nov base tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (s : St) (hs : s.pc = a') (hslot : ∀ j (h : j < as.length), lateAtS as j = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a' + (siteTailS nov base tgt a' d f as).size ∧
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
  have hemb := embed_at h1 P a' hs hT
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a' } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  have hsz := siteTailS_size nov base tgt a' d f as
  by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
  · obtain ⟨hpc1, hr1⟩ := A hall
    have hu0pc : u0.pc = a' + (tailILS nov base d as).size := by rw [hu0]; simp [hpc1]; omega
    -- 9 個目以降をスタックに書く
    have hGstk : ∀ k x, (stkCode base (d + 8) (as.length - 8))[k]? = some x →
        P[(a' + (tailILS nov base d as).size) + k]? = some x := by
      intro k x hk
      have hlt : k < 2 * (as.length - 8) := by
        have := (Array.getElem?_eq_some_iff.mp hk).1
        rw [stkCode_size] at this; exact this
      have := hG ((tailILS nov base d as).size + k) x (by rw [siteTailS_stk nov base tgt a' d f as k hlt]; exact hk)
      simpa [Nat.add_assoc] using this
    have hmS : ∀ j < as.length - 8, u0.m (base + (d + 8) + j) = encode ((fun j => (as[8 + j]?.map (sem2 Φ ρ)).getD none) j) := by
      intro j hj
      have hj' : 8 + j < as.length := by omega
      have := hslot (8 + j) hj' (by simp [lateAtS]; intro h; omega)
      have e : base + (d + 8) + j = base + d + (8 + j) := by omega
      rw [e, hu0]; simp [m1, List.getElem?_eq_getElem hj']
      exact this
    obtain ⟨w, hw, wp, wo, wm, wl, wk, wr⟩ := stk_ok base (d + 8) (fun j => (as[8 + j]?.map (sem2 Φ ρ)).getD none) P
      (a' + (tailILS nov base d as).size) (as.length - 8) hGstk u0 hu0pc hmS
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.bl ((tgt f : Int) - ((a' : Int) + ((tailILS nov base d as).size + 2 * (as.length - 8) : Nat)))) w := ⟨_, rfl⟩
    have hwpc : w.pc = a' + ((tailILS nov base d as).size + 2 * (as.length - 8)) := by rw [wp]; omega
    have u1pc : u1.pc = tgt f := by
      simp [hu1, step2, wp]; omega
    have u1lr : u1.lr = a' + ((tailILS nov base d as).size + 2 * (as.length - 8)) + 1 := by
      simp [hu1, step2, wp]; omega
    have g1 : Steps2 P w u1 := by
      rw [hu1]; exact Steps2.go' _ (a' + ((tailILS nov base d as).size + 2 * (as.length - 8))) hwpc
        (hG _ _ (siteTailS_bl nov base tgt a' d f as)) (Steps2.refl _)
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hcall f (as.map (sem2 Φ ρ)) u1 u1pc (by simp [har]) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact hall a ha) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact sem2_inRc Φ hΦ ρ hρ a (hl a ha)) (by
      intro k hk hk8
      have hk' : k < as.length := by simpa using hk
      have hk9 : k ≠ 9 := by omega
      simp [hu1, step2, wr k hk9, hu0, List.getElem_map]; exact hr1 k hk' hk8) (by
      intro j hj
      have hj' : 8 + j < as.length := by simpa using hj
      have := wo j (by omega)
      simp [hu1, step2, this, List.getElem?_eq_getElem hj', List.getElem_map]) (hD hall)
    have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
    have hcs : callSem (Φ f) (as.map (sem2 Φ ρ)) = Φ f (as.map (sem2 Φ ρ)) := by simp [callSem, hvall]
    have u2pc : u2.pc = a' + ((tailILS nov base d as).size + 2 * (as.length - 8)) + 1 := by rw [p2, u1lr]
    have hmk : u2.m = s.m := by rw [m2]; simp [hu1, step2, wm, hu0, m1]
    have hstk2 : u2.stk = s.stk := by rw [k2]; simp [hu1, step2, wk, hu0, k1]
    by_cases hany : as.any (mb nov) = true
    · obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.b 2)) u2 := ⟨_, rfl⟩
      have g3 : Steps2 P u2 u3 := by
        rw [hu3]; exact Steps2.go' _ (a' + ((tailILS nov base d as).size + 2 * (as.length - 8) + 1)) (by rw [u2pc]; omega)
          (hG _ _ (siteTailS_b2 nov base tgt a' d f as hany)) (Steps2.refl _)
      refine ⟨u3, (hemb.trans hw).trans (g1.trans (g2.trans g3)), ?_, ?_, ?_, ?_⟩
      · simp [hu3, step2, step, u2pc, hsz, hany]; omega
      · rw [hcs]; simp [hu3, step2, step, r2]
      · simp [hu3, step2, step, hmk]
      · simp [hu3, step2, step, hstk2]
    · refine ⟨u2, (hemb.trans hw).trans (g1.trans g2), ?_, ?_, hmk, hstk2⟩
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
    have hu0pc : u0.pc = a' + ((tailILS nov base d as).size + 2 * (as.length - 8) + 2) := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.movz 0)) u0 := ⟨_, rfl⟩
    have g3 : Steps2 P u0 u3 := by
      rw [hu3]; exact Steps2.go' _ (a' + ((tailILS nov base d as).size + 2 * (as.length - 8) + 2)) hu0pc
        (hG _ _ (siteTailS_mz nov base tgt a' d f as hany)) (Steps2.refl _)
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

end SirZArgS
#print axioms SirZArgS.callEndS_okc
#print axioms SirZArgS.tail_okS
