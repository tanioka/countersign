import SirZArgS
open SirZAsm SirZArgS

/-!
# 引数 9 個以上の呼び(項目 3・段階 4d): 式全体の定理 `compileS2_ok_bothS`

`compileS2_ok_both`(引数 ≤ 8 の `callN`)の **複製** で、`callN` が 9 個以上の引数を持てる版。
呼び先の契約を 2 つに分ける: `hcall`(`ar f ≤ 8`、`x0..` の値だけ)と `hcallB`(`8 < ar f`、`x0..x7` の値と
`s.out j`(スタックに積んだ 9 個目以降))。既存の補助定理(`callEnd_okc` など)は無傷のまま、`ar f ≤ 8` の前提を足した複製
(`…_okf`)を使う。述語 `arOkS` は `arOkc` から「引数 ≤ 8」を外したもの。
-/

namespace SirZArgT

mutual
/-- `arOkc` から「`callN` の引数 ≤ 8」を外したもの -/
def _root_.SirZAsm.E.arOkS (ar : Nat → Nat) : E → Prop
  | .lit _ => True
  | .var _ => True
  | .op _ l r => l.arOkS ar ∧ r.arOkS ar
  | .neg e => e.arOkS ar
  | .cmp _ l r => l.arOkS ar ∧ r.arOkS ar
  | .call1 f a => ar f = 1 ∧ a.arOkS ar
  | .call2 f a b => ar f = 2 ∧ a.arOkS ar ∧ b.arOkS ar
  | .anil => False
  | .acons _ _ => False
  | .callN f args => ar f = args.argList.length ∧ args.arOkAS ar

def _root_.SirZAsm.E.arOkAS (ar : Nat → Nat) : E → Prop
  | .acons a r => a.arOkS ar ∧ r.arOkAS ar
  | .anil => True
  | _ => False
end

theorem callEnd_okf (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), ar f ≤ 8 → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d f a' : Nat) (har : ar f = as.length) (hle : as.length ≤ 8)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTail nov base tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (s : St) (hs : s.pc = a') (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a' + (siteTail nov base tgt a' d f as).size ∧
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
  have hemb := embed_at h1 P a' hs hT
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a' } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  have hsz := siteTail_size nov base tgt a' d f as
  by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
  · obtain ⟨hpc1, hr1⟩ := A hall
    have hu0pc : u0.pc = a' + (tailIL nov base d as).size := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.bl ((tgt f : Int) - ((a' : Int) + ((tailIL nov base d as).size : Nat)))) u0 := ⟨_, rfl⟩
    have u1pc : u1.pc = tgt f := by
      simp [hu1, step2, hu0pc]; omega
    have u1lr : u1.lr = a' + (tailIL nov base d as).size + 1 := by simp [hu1, step2, hu0pc]
    have g1 : Steps2 P u0 u1 := by
      rw [hu1]; exact Steps2.go' _ (a' + (tailIL nov base d as).size) hu0pc
        (hG _ _ (siteTail_bl nov base tgt a' d f as)) (Steps2.refl _)
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hcall f (as.map (sem2 Φ ρ)) u1 (by omega) u1pc (by simp [har]) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact hall a ha) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact sem2_inRc Φ hΦ ρ hρ a (hl a ha)) (by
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
      have g3 : Steps2 P u2 u3 := by
        rw [hu3]; exact Steps2.go' _ (a' + ((tailIL nov base d as).size + 1)) (by rw [u2pc]; omega)
          (hG _ _ (siteTail_b2 nov base tgt a' d f as hany)) (Steps2.refl _)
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
    have g3 : Steps2 P u0 u3 := by
      rw [hu3]; exact Steps2.go' _ (a' + ((tailIL nov base d as).size + 2)) hu0pc
        (hG _ _ (siteTail_mz nov base tgt a' d f as hany)) (Steps2.refl _)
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



theorem call1_okf (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), ar f ≤ 8 → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x : E) (a d : Nat) (har : ar f = 1) (hx : x.lits2c) (ih : CompOk nov Φ Dom ρ base tgt P x a d) :
    CompOk nov Φ Dom ρ base tgt P (.call1 f x) a d := by
  intro s hs hm hG hTm
  have hc : compileS2 nov base tgt a d (.call1 f x) = argCode nov base tgt a d x
      ++ siteTail nov base tgt (a + (argCode nov base tgt a d x).size) d f [x] := by simp [compileS2, argCode]
  rw [hc] at hG ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_ok nov Φ Dom ρ base tgt P x a d ih s hs hm (place_left hG) hTm.1
  obtain ⟨s3, h3, p3, r3, m3, k3⟩ := callEnd_okf nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall [x]
    (by intro a ha; simp at ha; subst ha; exact hx) d f _ (by simpa using har) (by simp)
    (by intro hh; apply hTm.2; intro v hv; simp at hv; subst hv; exact hh x (by simp))
    (by simpa [Nat.add_assoc] using place_right hG) s1 p1
    (by intro j hj hn; simp at hj; subst hj; simpa using hs1 hn)
  refine ⟨s3, h1.trans h3, ?_, ?_, ?_, ?_⟩
  · rw [p3]; simp only [Array.size_append]; omega
  · rw [r3]; rfl
  · intro j hj; rw [m3]; exact m1 j hj
  · rw [k3]; exact k1


theorem call2_okf (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), ar f ≤ 8 → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x y : E) (a d : Nat) (har : ar f = 2) (hx : x.lits2c) (hy : y.lits2c)
    (ihx : CompOk nov Φ Dom ρ base tgt P x a d) (ihy : ∀ a', CompOk nov Φ Dom ρ base tgt P y a' (d + 1)) :
    CompOk nov Φ Dom ρ base tgt P (.call2 f x y) a d := by
  intro s hs hm hG hTm
  have hc : compileS2 nov base tgt a d (.call2 f x y) = argCode nov base tgt a d x
      ++ argCode nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) y
      ++ siteTail nov base tgt (a + (argCode nov base tgt a d x).size
          + (argCode nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) y).size) d f [x, y] := by
    simp [compileS2, argCode]
  rw [hc] at hG ⊢
  have hG1 := place_left hG
  have hGx := place_left hG1
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_ok nov Φ Dom ρ base tgt P x a d ihx s hs hm hGx hTm.1
  obtain ⟨s2, h2, p2, hs2, m2, k2⟩ := argPh_ok nov Φ Dom ρ base tgt P y _ (d + 1) (ihy _) s1 p1
    (by intro k hk; rw [m1 k (by omega)]; exact hm k hk) (by simpa [Nat.add_assoc] using place_right hG1) hTm.2.1
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_okf nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall [x, y]
    (by intro a ha; simp at ha; cases ha with | inl h => subst h; exact hx | inr h => subst h; exact hy) d f _ (by simpa using har) (by simp)
    (by intro hh; apply hTm.2.2; intro v hv; simp at hv; cases hv with | inl h => subst h; exact hh x (by simp) | inr h => subst h; exact hh y (by simp))
    (by simpa [Nat.add_assoc] using place_right hG) s2 p2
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


theorem callN_okf (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), ar f ≤ 8 → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (args : E) (a d : Nat) (har : ar f = args.argList.length) (hle : args.argList.length ≤ 8) (hl : ∀ x ∈ args.argList, x.lits2c)
    (hc : ∀ x ∈ args.argList, ∀ a d, CompOk nov Φ Dom ρ base tgt P x a d) :
    ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (compileS2 nov base tgt a d (.callN f args))[k]? = some x → P[a + k]? = some x) →
      (∀ x ∈ args.argList, Term Φ Dom ρ x) →
      ((∀ v ∈ semArgs Φ ρ args, ∃ z, v = some z) → Dom f (semArgs Φ ρ args)) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + (compileS2 nov base tgt a d (.callN f args)).size ∧
        s'.r 0 = encode (sem2 Φ ρ (.callN f args)) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hm hG hT hD
  have hcode : compileS2 nov base tgt a d (.callN f args) = argsCodeL nov base tgt a d args.argList
      ++ siteTail nov base tgt (a + (argsCodeL nov base tgt a d args.argList).size) d f args.argList := by
    simp [compileS2, hle, compileArgs_eq]
  rw [hcode] at hG ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := args2L_ok nov Φ Dom ρ base tgt P args.argList hc hT a d s hs hm (place_left hG)
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_okf nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall args.argList hl d f _ har hle
    (by intro hh; rw [← semArgs_eq]; apply hD; intro v hv; rw [semArgs_eq] at hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact hh x hx)
    (place_right hG) s1 p1 hs1
  refine ⟨s5, h1.trans h5, ?_, ?_, ?_, ?_⟩
  · rw [p5]; simp only [Array.size_append]; omega
  · rw [r5]; simp [sem2, semArgs_eq]
  · intro j hj; rw [m5]; exact m1 j hj
  · rw [k5]; exact k1



theorem compileS2_ok_bothS (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), ar f ≤ 8 → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (hcallB : ∀ f (vs : List (Option Int)) (s : St), 8 < ar f → s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), k < 8 → s.r k = encode vs[k]) →
      (∀ j (h : 8 + j < vs.length), s.out j = encode vs[8 + j]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) :
    ∀ (e : E), (e.lits2c → e.arOkS ar → e.maxVar ≤ base → ∀ a d, CompOk nov Φ Dom ρ base tgt P e a d) ∧
      (e.litsAc → e.arOkAS ar → e.maxVar ≤ base → ∀ x ∈ e.argList, ∀ a d, CompOk nov Φ Dom ρ base tgt P x a d) := by
  intro e
  induction e with
  | lit n =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      intro hl _ _ a d s hs hm hG _
      have hl' : -M ≤ n ∧ n ≤ M := hl
      have hc : clamp n = some n := by simp [clamp, hl']
      have hg : P[a]? = some (I2.base (I.movi 0 n)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
      refine ⟨step (I.movi 0 n) s, Steps2.go' (I2.base (I.movi 0 n)) a hs hg (Steps2.refl _), ?_, ?_, ?_, ?_⟩
      · simp [step, St.set, hs, compileS2]
      · simp [step, St.set, sem2, hc, encode]
      · intro j _; simp [step, St.set]
      · simp [step, St.set]
  | var k =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      intro _ _ hv a d s hs hm hG _
      have hg : P[a]? = some (I2.base (I.ldr 0 k)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
      refine ⟨step (I.ldr 0 k) s, Steps2.go' (I2.base (I.ldr 0 k)) a hs hg (Steps2.refl _), ?_, ?_, ?_, ?_⟩
      · simp [step, St.set, hs, compileS2]
      · simp [step, St.set, sem2, hm k (by simp [E.maxVar] at hv; omega)]
      · intro j _; simp [step, St.set]
      · simp [step, St.set]
  | neg e ih =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ih := ih.1
      intro hl har hv a d
      by_cases hlit : ∃ n, e = .lit n
      · obtain ⟨n, rfl⟩ := hlit
        intro s hs hm hG hTm
        have hl' : -M ≤ n ∧ n ≤ M := hl
        have hc : clamp n = some n := by simp [clamp, hl']
        have hg : P[a]? = some (I2.base (I.movi 0 (-n))) := by
          simpa [compileS2] using hG 0 _ (by simp [compileS2])
        refine ⟨step (I.movi 0 (-n)) s, Steps2.go' (I2.base (I.movi 0 (-n))) a hs hg (Steps2.refl _), ?_, ?_, ?_, ?_⟩
        · simp [step, St.set, hs, compileS2]
        · simp [step, St.set, sem2, hc, encode]
        · intro j _; simp [step, St.set]
        · simp [step, St.set]
      · exact neg2_ok nov Φ Dom hΦ hnov ρ hρ hvs base tgt P e a d hl (fun n h => hlit ⟨n, h⟩)
          (ih hl har (by simpa [E.maxVar] using hv) a d)
  | cmp c l r ihl ihr =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ihl := ihl.1
      replace ihr := ihr.1
      intro hl har hv a d
      exact cmp2_ok nov Φ Dom hΦ hnov ρ hρ hvs base tgt P c l r a d hl.1 hl.2
        (by simp only [E.maxVar] at hv; omega) (by simp only [E.maxVar] at hv; omega)
        (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega)) (ihr hl.2 har.2 (by simp only [E.maxVar] at hv; omega))
  | op o l r ihl ihr =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ihl := ihl.1
      replace ihr := ihr.1
      intro hl har hv a d
      by_cases hsr : simpleR r = true
      · exact op2_simple_ok nov Φ Dom hΦ hnov ρ hρ hvs base tgt P o l r a d hl.1 hl.2
          (by simp only [E.maxVar] at hv; omega) hsr (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega) a d)
      · have hsr' : simpleR r = false := by simpa using hsr
        exact op2_gen_ok nov Φ Dom hΦ hnov ρ hρ hvs base tgt P o l r a d hl.1 hl.2 hsr'
          (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega) a d)
          (fun a' => ihr hl.2 har.2 (by simp only [E.maxVar] at hv; omega) a' (d + 1))
  | call1 f x ih =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ih := ih.1
      intro hl har hv a d
      exact call1_okf nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall f x a d har.1 hl (ih hl har.2 (by simpa [E.maxVar] using hv) a d)
  | call2 f x y ihx ihy =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ihx := ihx.1
      replace ihy := ihy.1
      intro hl har hv a d
      exact call2_okf nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall f x y a d har.1 hl.1 hl.2
        (ihx hl.1 har.2.1 (by simp only [E.maxVar] at hv; omega) a d)
        (fun a' => ihy hl.2 har.2.2 (by simp only [E.maxVar] at hv; omega) a' (d + 1))

  | anil =>
      exact ⟨fun h => by simp [E.lits2c] at h, fun _ _ _ x hx => by simp [E.argList] at hx⟩
  | acons x r ihx ihr =>
      refine ⟨fun h => by simp [E.lits2c] at h, fun hl har hv y hy => ?_⟩
      simp only [E.argList, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ihx.1 hl.1 har.1 (by simp only [E.maxVar] at hv; omega)
      · exact ihr.2 hl.2 har.2 (by simp only [E.maxVar] at hv; omega) y hy
  | callN f args ih =>
      refine ⟨fun hl har hv a d => ?_, fun h => by simp [E.litsAc] at h⟩
      have hA := ih.2 hl har.2 (by simpa [E.maxVar] using hv)
      intro s hs hm hG hTm
      obtain ⟨hTA, hD⟩ := hTm
      by_cases hle : args.argList.length ≤ 8
      · exact callN_okf nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall f args a d har.1 hle (litsA_list args hl)
          (fun x hx a d => hA x hx a d) s hs hm hG (termA_list Φ Dom ρ args hTA) hD
      · exact callNS_ok nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcallB f args a d har.1 hle (litsA_list args hl)
          (fun x hx a d => hA x hx a d) s hs hm hG (termA_list Φ Dom ρ args hTA) hD

/-- 9 引数の呼びは `arOkS` を満たす(`arOkc` は満たさない: `SirZArgN.call9_not_arOk`)。式の側の前提が空虚でないことの確認 -/
theorem call9_arOkS : (E.callN 7 SirZArgN.args9).arOkS (fun _ => 9) := by
  simp [E.arOkS, E.arOkAS, SirZArgN.args9, E.argList]

theorem call9_lits : (E.callN 7 SirZArgN.args9).lits2c := by
  simp [E.lits2c, E.litsAc, SirZArgN.args9, M]

#print axioms SirZArgT.compileS2_ok_bothS

end SirZArgT
