import SirZRowsG
open SirZT

/-!
# どの枝の値も最後の仕事として翻訳する関数の意味保存(SirZTailG)

2026-12-31 の設計者の決め(選んだ枝の値が答え)で、どの枝の値も関数の最後の仕事になった。今の処理系は、枝の値(と既定の行)が
呼びそのものなら、自分への呼びを先頭へ戻る飛び(ループ)に、ほかの関数への呼びを、フレームを戻してからの飛び(`b g`)にする。
その翻訳 `compileT` を定め、関数の表(自分・互いへの再帰を含む)について、燃料 `k` の内で止まる呼びの保存を示す。
意味は `SirZRowsG.lean` の `ΦRF` のままなので、`bl` で呼ぶ翻訳 `compileR2G` と同じ答えになる。
実際の `sign_asm.py` の出力との照合は `test_sirzt_lean.py` の「末尾の呼びのある関数」。
-/
namespace SirZBody

/-- 呼びそのもの(引数 1・2 個)なら、呼び先と実引数 -/
def tcall : SirZT.E → Option (Nat × List SirZT.E)
  | .call1 f a => some (f, [a])
  | .call2 f a b => some (f, [a, b])
  | _ => none

/-- 自分への末尾呼びの尾: `stI`(見張りと書き戻し)・`b entry`、実引数が `!_` になりうる時だけ `UNIT: movz x0` -/
def selfTail (nov : AOp → SirZT.E → SirZT.E → Bool) (base : Nat) (as : List SirZT.E) (a' entry : Nat) : Array I2 :=
  (stI nov base 0 as).map I2.base ++ #[I2.bk (a' + (stI nov base 0 as).size - entry)] ++ (if as.any (mb nov) then #[I2.base (I.movz 0)] else #[])

/-- 関数の最後の仕事になる値の翻訳: 自分への呼びは先頭 `entry` へ戻り、ほかの関数への呼びはフレームを戻して飛び、ほかは `compileS2` -/
def compileV (nov : AOp → SirZT.E → SirZT.E → Bool) (base : Nat) (tgt : Nat → Nat) (self entry a : Nat) (e : SirZT.E) : Array I2 :=
  match tcall e with
  | some (g, as) =>
      let A := argsCodeL nov base tgt a 0 as
      if g = self then A ++ selfTail nov base as (a + A.size) entry else A ++ tgTail nov base tgt 0 g as
  | none => compileS2 nov base tgt a 0 e

/-- 枝の並びの翻訳(どの枝の値も最後の仕事)。`compileR2G` と同じ文脈の渡し方 -/
def compileT (base : Nat) (tgt : Nat → Nat) (self entry : Nat) : Ctx → Nat → Rows → Array I2
  | _, _, .nil => #[I2.base (I.movz 0)]
  | Γ, a, .dflt e => compileV (novG Γ) base tgt self entry a e
  | Γ, a, .row c v rest =>
      let cs := (compileC (novG Γ) base 0 0 c).size
      let vs := (compileV (novG (condUpd Γ c true)) base tgt self entry (a + cs) v).size
      let rs := (compileT base tgt self entry (rowNext Γ c) (a + cs + vs + 1) rest).size
      (compileC (novG Γ) base 0 (cs + vs + 1) c).map I2.base ++ compileV (novG (condUpd Γ c true)) base tgt self entry (a + cs) v
        ++ #[I2.base (I.b (rs + 1))] ++ compileT base tgt self entry (rowNext Γ c) (a + cs + vs + 1) rest

/-- 関数の契約: 呼び出しの約束で入れば、`lr` へ戻り `x0` に答え、呼ぶ側の枠・`lr`・フレームは元のまま -/
def CallOk (P : Array I2) (tgt ar : Nat → Nat) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) : Prop :=
  ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
    (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk

/-- 関数の途中 `s` から走って、呼んだ所 `S` へ答え `v` を持って戻る -/
def Ret (P : Array I2) (s S : St) (v : Option Int) : Prop :=
  ∃ s', Steps2 P s s' ∧ s'.pc = S.lr ∧ s'.r 0 = encode v ∧ s'.m = S.m ∧ s'.lr = S.lr ∧ s'.stk = S.stk

theorem Ret.pre {P : Array I2} {s t S : St} {v : Option Int} (h : Steps2 P s t) (r : Ret P t S v) : Ret P s S v := by
  obtain ⟨u, hu, r⟩ := r; exact ⟨u, h.trans hu, r⟩

/-- 先頭(仮引数を枠に置いた直後の `entry`)から入る時の契約: 自分への末尾呼びの戻り先 -/
def LoopOk (P : Array I2) (n entry self : Nat) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) : Prop :=
  ∀ (vs : List (Option Int)) (s S : St), s.pc = entry → vs.length = n → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
    (∀ j (h : j < vs.length), s.m j = encode vs[j]) → s.stk = (S.m, S.lr) :: S.stk → Dom self vs → Ret P s S (Φ self vs)

theorem selfTail_size (nov : AOp → SirZT.E → SirZT.E → Bool) (base : Nat) (as : List SirZT.E) (a' entry : Nat) :
    (selfTail nov base as a' entry).size = (stI nov base 0 as).size + 1 + (if as.any (mb nov) then 1 else 0) := by
  unfold selfTail; split <;> simp

/-- 自分への末尾呼びの尾の保存 -/
theorem selfTail_ok (nov : AOp → SirZT.E → SirZT.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs)) (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n entry self : Nat) (P : Array I2) (hloop : LoopOk P n entry self Φ Dom)
    (as : List SirZT.E) (hn : as.length = n) (hl : ∀ x ∈ as, x.lits2)
    (hD : (∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) → Dom self (as.map (sem2 Φ ρ)))
    (a' : Nat) (he : entry ≤ a') (hG : ∀ k x, (selfTail nov n as a' entry)[k]? = some x → P[a' + k]? = some x)
    (s S : St) (hs : s.pc = a') (hstk : s.stk = (S.m, S.lr) :: S.stk)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (n + 0 + j) = encode (sem2 Φ ρ as[j]))
    (hq : (∃ x ∈ as, sem2 Φ ρ x = none) → ∀ u : St, u.pc = a' + (selfTail nov n as a' entry).size → u.stk = (S.m, S.lr) :: S.stk → u.r 0 = encode none → Ret P u S none) :
    Ret P s S (callSem (Φ self) (as.map (sem2 Φ ρ))) := by
  obtain ⟨s4, h4, k4, hall4, hnone4⟩ := stI_ok_at nov Φ hΦ ρ hnov hρ hvs n as hl 0 { s with pc := 0 } rfl (by intro j hj hn'; exact hslot j hj hn')
  have hG1 := place_left hG
  have hGI := place_left hG1
  have hGB := place_right hG1
  have hGM := place_right hG
  have h4e := embed_at h4 P a' hs hGI
  have k4' : s4.stk = (S.m, S.lr) :: S.stk := by rw [k4]; exact hstk
  by_cases hall : ∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z
  · obtain ⟨hp4, hm4⟩ := hall4 hall
    have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
    have hB : P[a' + (stI nov n 0 as).size]? = some (I2.bk (a' + (stI nov n 0 as).size - entry)) := by
      have := hGB 0 (I2.bk (a' + (stI nov n 0 as).size - entry)) (by simp); simpa using this
    have g5 : Steps2 P { s4 with pc := s4.pc + a' } (step2 (I2.bk (a' + (stI nov n 0 as).size - entry)) { s4 with pc := s4.pc + a' }) :=
      Steps2.go' _ _ (by show s4.pc + a' = _; omega) hB (Steps2.refl _)
    simp only [callSem, hvall, ite_true]
    refine Ret.pre (h4e.trans g5) (hloop (as.map (sem2 Φ ρ)) _ S ?_ (by simpa using hn) ?_ ?_ ?_ ?_ (hD hall))
    · simp only [step2]; omega
    · intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hall x hx
    · intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact sem2_inR Φ hΦ ρ hρ x (hl x hx)
    · intro j hj; simp only [step2]; have := hm4 j (by simpa using hj); simpa [List.getElem_map] using this
    · simp only [step2]; exact k4'
  · have hex : ∃ x ∈ as, sem2 Φ ρ x = none := Classical.byContradiction (fun hn => hall (fun x hx => by
      cases h : sem2 Φ ρ x with
      | none => exact absurd ⟨x, hx, h⟩ hn
      | some z => exact ⟨z, rfl⟩))
    have hp4 := hnone4 hex
    have hany : as.any (mb nov) = true := by
      obtain ⟨x, hx, hn'⟩ := hex
      cases h : mb nov x with
      | true => simp only [List.any_eq_true]; exact ⟨x, hx, h⟩
      | false =>
          obtain ⟨z, hz⟩ := mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs x (lits2_c x (hl x hx)) h
          rw [hn'] at hz; cases hz
    have hnall : ¬ (as.map (sem2 Φ ρ)).all Option.isSome = true := fun h => hall ((all_some_iff2 Φ ρ as).1 h)
    have hM : P[a' + ((stI nov n 0 as).size + 1)]? = some (I2.base (I.movz 0)) := by
      have := hGM 0 (I2.base (I.movz 0)) (by simp [hany]); simpa [Nat.add_assoc] using this
    have g5 : Steps2 P { s4 with pc := s4.pc + a' } (step2 (I2.base (I.movz 0)) { s4 with pc := s4.pc + a' }) :=
      Steps2.go' _ _ (by show s4.pc + a' = _; omega) hM (Steps2.refl _)
    simp only [callSem, hnall]
    refine Ret.pre (h4e.trans g5) (hq hex _ ?_ ?_ ?_)
    · rw [selfTail_size, hany]; simp only [step2, step, St.set, ite_true]; omega
    · simp only [step2, step, St.set]; exact k4'
    · simp [step2, step, St.set, encode]

/-- 呼びそのものの式の意味と前提を、実引数の並びで言い直す -/
theorem tcall_sem (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) (ar : Nat → Nat) (n : Nat)
    (e : SirZT.E) (g : Nat) (as : List SirZT.E) (h : tcall e = some (g, as)) (hl : e.lits2) (ha : e.arOk ar) (hv : e.maxVar ≤ n) (ht : Term Φ Dom ρ e) :
    sem2 Φ ρ e = callSem (Φ g) (as.map (sem2 Φ ρ)) ∧ ar g = as.length ∧ (∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ n ∧ Term Φ Dom ρ x) ∧
      ((∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) → Dom g (as.map (sem2 Φ ρ))) := by
  cases e with
  | call1 f a =>
      simp only [tcall, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, ha.1, ?_, fun q => ht.2 ?_⟩
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx
        exact ⟨hl, ha.2, hv, ht.1⟩
      · simpa using q
  | call2 f a b =>
      simp only [tcall, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [E.maxVar] at hv
      refine ⟨rfl, ha.1, ?_, fun q => ht.2.2 ?_⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hl.1, ha.2.1, by omega, ht.1⟩
        · exact ⟨hl.2, ha.2.2, by omega, ht.2.1⟩
      · simpa using q
  | _ => simp [tcall] at h

theorem callSem_none (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) (g : Nat) (as : List SirZT.E)
    (hex : ∃ x ∈ as, sem2 Φ ρ x = none) : callSem (Φ g) (as.map (sem2 Φ ρ)) = none := by
  have : ¬ (as.map (sem2 Φ ρ)).all Option.isSome = true := fun h => by
    obtain ⟨x, hx, hn⟩ := hex
    obtain ⟨z, hz⟩ := (all_some_iff2 Φ ρ as).1 h x hx
    rw [hn] at hz; cases hz
  simp [callSem, this]

/-- 最後の仕事になる値の翻訳の保存: 後ろ(`hq`)が答えを持って戻るなら、ここからも戻る -/
theorem compileV_ok (nov : AOp → SirZT.E → SirZT.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs)) (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (tgt ar : Nat → Nat) (n entry self : Nat) (hself : ar self = n) (P : Array I2)
    (hcall : CallOk P tgt ar Φ Dom) (hloop : LoopOk P n entry self Φ Dom)
    (e : SirZT.E) (hl : e.lits2) (ha : e.arOk ar) (hv : e.maxVar ≤ n) (ht : Term Φ Dom ρ e) (a : Nat) (he : entry ≤ a)
    (hG : ∀ k x, (compileV nov n tgt self entry a e)[k]? = some x → P[a + k]? = some x)
    (s S : St) (hs : s.pc = a) (hm : ∀ k < n, s.m k = encode (ρ k)) (hstk : s.stk = (S.m, S.lr) :: S.stk)
    (hq : ∀ u : St, u.pc = a + (compileV nov n tgt self entry a e).size → u.stk = (S.m, S.lr) :: S.stk → u.r 0 = encode (sem2 Φ ρ e) →
      Ret P u S (sem2 Φ ρ e)) :
    Ret P s S (sem2 Φ ρ e) := by
  cases hc : tcall e with
  | none =>
      have hd : compileV nov n tgt self entry a e = compileS2 nov n tgt a 0 e := by simp [compileV, hc]
      rw [hd] at hG hq
      obtain ⟨u, hu, pu, ru, _, ku⟩ := compileS2_ok_at nov Φ Dom hΦ ρ hnov hρ hvs n tgt ar P hcall e hl ha hv a 0 s hs hm hG ht
      exact Ret.pre hu (hq u pu (by rw [ku]; exact hstk) ru)
  | some p =>
      obtain ⟨g, as⟩ := p
      obtain ⟨hsem, har, has, hD⟩ := tcall_sem Φ Dom ρ ar n e g as hc hl ha hv ht
      have hcomp : ∀ x ∈ as, ∀ a d, CompOk nov Φ Dom ρ n tgt P x a d := fun x hx a d =>
        compileS2_ok_at nov Φ Dom hΦ ρ hnov hρ hvs n tgt ar P hcall x (has x hx).1 (has x hx).2.1 (has x hx).2.2.1 a d
      obtain ⟨A, hA⟩ : ∃ A, A = argsCodeL nov n tgt a 0 as := ⟨_, rfl⟩
      by_cases hg : g = self
      · subst hg
        have hd : compileV nov n tgt g entry a e = A ++ selfTail nov n as (a + A.size) entry := by simp [compileV, hc, hA]
        rw [hd] at hG hq
        obtain ⟨s3, h3, p3, n3, _, k3⟩ := args2L_ok nov Φ Dom ρ n tgt P as hcomp (fun x hx => (has x hx).2.2.2) a 0 s hs hm (by rw [← hA]; exact place_left hG)
        rw [← hA] at p3
        rw [hsem]
        refine Ret.pre h3 (selfTail_ok nov Φ Dom hΦ ρ hnov hρ hvs n entry g P hloop as (by omega) (fun x hx => (has x hx).1) hD (a + A.size) (by omega)
          (place_right hG) s3 S p3 (by rw [k3]; exact hstk) n3 ?_)
        intro hex u hu ku ru
        have h0 : sem2 Φ ρ e = none := by rw [hsem, callSem_none Φ ρ g as hex]
        rw [h0] at hq
        exact hq u (by rw [hu]; simp only [Array.size_append]; omega) ku ru
      · have hd : compileV nov n tgt self entry a e = A ++ tgTail nov n tgt 0 g as := by simp [compileV, hc, hA, hg]
        rw [hd] at hG hq
        obtain ⟨s3, h3, p3, n3, _, k3⟩ := args2L_ok nov Φ Dom ρ n tgt P as hcomp (fun x hx => (has x hx).2.2.2) a 0 s hs hm (by rw [← hA]; exact place_left hG)
        rw [← hA] at p3
        have k3' : s3.stk = (S.m, S.lr) :: S.stk := by rw [k3]; exact hstk
        obtain ⟨u, hu, hall4, hnone4⟩ := tgTail_ok_at nov Φ Dom hΦ ρ hnov hρ hvs n tgt ar P hcall as (fun x hx => (has x hx).1) 0 g (a + A.size) har hD
          (place_right hG) S s3 p3 k3' n3
        by_cases hall : ∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z
        · have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
          rw [hsem]; simp only [callSem, hvall, ite_true]
          exact ⟨u, h3.trans hu, hall4 hall⟩
        · have hex : ∃ x ∈ as, sem2 Φ ρ x = none := Classical.byContradiction (fun hn => hall (fun x hx => by
            cases h : sem2 Φ ρ x with
            | none => exact absurd ⟨x, hx, h⟩ hn
            | some z => exact ⟨z, rfl⟩))
          have h0 : sem2 Φ ρ e = none := by rw [hsem, callSem_none Φ ρ g as hex]
          obtain ⟨pu, ru, _, _, ku⟩ := hnone4 hex
          rw [h0] at hq ⊢
          exact Ret.pre (h3.trans hu) (hq u (by rw [pu]; simp only [Array.size_append]; omega) (by rw [ku]; exact k3') ru)

/-- 枝の並びの翻訳 `compileT` の保存。後ろ(関数の終わりの `leave; ret`)が答えを持って戻るなら、ここからも戻る -/
theorem compileT_ok (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs)) (ρ : Nat → Option Int)
    (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (tgt ar : Nat → Nat) (n entry self : Nat) (hself : ar self = n) (P : Array I2)
    (hcall : CallOk P tgt ar Φ Dom) (hloop : LoopOk P n entry self Φ Dom) (S : St) :
    ∀ (R : Rows) (Γ : Ctx) (a : Nat) (s : St), GSound ρ Γ → rowsLits2 R → rowsArOk ar R → R.maxVar ≤ n → TermR Φ Dom ρ R → entry ≤ a →
      (∀ k x, (compileT n tgt self entry Γ a R)[k]? = some x → P[a + k]? = some x) →
      s.pc = a → (∀ k < n, s.m k = encode (ρ k)) → s.stk = (S.m, S.lr) :: S.stk →
      (∀ u : St, u.pc = a + (compileT n tgt self entry Γ a R).size → u.stk = (S.m, S.lr) :: S.stk → u.r 0 = encode (rowsSem2 Φ ρ R) →
        Ret P u S (rowsSem2 Φ ρ R)) →
      Ret P s S (rowsSem2 Φ ρ R) := by
  intro R
  induction R with
  | nil =>
      intro Γ a s _ _ _ _ _ _ hG hs _ hstk hq
      have hg : P[a]? = some (I2.base (I.movz 0)) := by simpa [compileT] using hG 0 _ (by simp [compileT])
      refine Ret.pre (Steps2.go' _ a hs hg (Steps2.refl _)) (hq _ ?_ ?_ ?_)
      · simp [step2, step, St.set, hs, compileT]
      · simp only [step2, step, St.set]; exact hstk
      · simp [step2, step, St.set, rowsSem2, encode]
  | dflt e =>
      intro Γ a s hΓ hl har hv ht he hG hs hm hstk hq
      exact compileV_ok (novG Γ) Φ Dom hΦ ρ (novG_sound2 Φ ρ Γ hΓ) hρ hvs tgt ar n entry self hself P hcall hloop e hl har
        (by simpa [Rows.maxVar] using hv) ht a he hG s S hs hm hstk hq
  | row c v rest ih =>
      intro Γ a s hΓ hl har hv ht he hG hs hm hstk hq
      obtain ⟨hlc, hlv, hlr⟩ := hl
      obtain ⟨hav, har'⟩ := har
      have hvc : c.maxVar ≤ n := by simp only [Rows.maxVar] at hv; omega
      have hvv : v.maxVar ≤ n := by simp only [Rows.maxVar] at hv; omega
      have hvr : rest.maxVar ≤ n := by simp only [Rows.maxVar] at hv; omega
      obtain ⟨Γv, hΓv⟩ : ∃ Γv, Γv = condUpd Γ c true := ⟨_, rfl⟩
      obtain ⟨Γn, hΓn⟩ : ∃ Γn, Γn = rowNext Γ c := ⟨_, rfl⟩
      obtain ⟨cs, hcs⟩ : ∃ cs, cs = (compileC (novG Γ) n 0 0 c).size := ⟨_, rfl⟩
      obtain ⟨vsz, hvsz⟩ : ∃ vsz, vsz = (compileV (novG Γv) n tgt self entry (a + cs) v).size := ⟨_, rfl⟩
      obtain ⟨rsz, hrsz⟩ : ∃ rsz, rsz = (compileT n tgt self entry Γn (a + cs + vsz + 1) rest).size := ⟨_, rfl⟩
      have hdef : compileT n tgt self entry Γ a (.row c v rest) =
          (((compileC (novG Γ) n 0 (cs + vsz + 1) c).map I2.base ++ compileV (novG Γv) n tgt self entry (a + cs) v)
            ++ #[I2.base (I.b (rsz + 1))]) ++ compileT n tgt self entry Γn (a + cs + vsz + 1) rest := by
        subst hrsz hvsz hcs hΓv hΓn; rfl
      have hfo : (compileC (novG Γ) n 0 (cs + vsz + 1) c).size = cs := by rw [hcs]; exact compileC_size (novG Γ) n c 0 _ 0
      have hCm : ((compileC (novG Γ) n 0 (cs + vsz + 1) c).map I2.base).size = cs := by rw [Array.size_map, hfo]
      have htot : (compileT n tgt self entry Γ a (.row c v rest)).size = cs + vsz + 1 + rsz := by
        rw [hdef]; simp only [Array.size_append, Array.size_singleton, hCm]; rw [← hvsz, ← hrsz]
      obtain ⟨ht1, ht2⟩ := ht
      rw [htot] at hq
      rw [hdef] at hG
      have hGC := place_left (place_left (place_left hG))
      have hGV : ∀ k x, (compileV (novG Γv) n tgt self entry (a + cs) v)[k]? = some x → P[(a + cs) + k]? = some x := by
        have := place_right (place_left (place_left hG)); rw [hCm] at this; exact this
      have hGB : P[a + cs + vsz]? = some (I2.base (I.b (rsz + 1))) := by
        have := place_right (place_left hG) 0 (I2.base (I.b (rsz + 1))) (by simp [hCm])
        simp only [Array.size_append, hCm, ← hvsz, Nat.add_zero] at this
        simpa [Nat.add_assoc] using this
      have hGR : ∀ k x, (compileT n tgt self entry Γn (a + cs + vsz + 1) rest)[k]? = some x → P[(a + cs + vsz + 1) + k]? = some x := by
        have := place_right hG
        simp only [Array.size_append, Array.size_singleton, hCm, ← hvsz] at this
        intro k x hk; have := this k x hk; simpa [Nat.add_assoc] using this
      obtain ⟨sC, hC, tC, fC, mC⟩ := compileC_ok (novG Γ) ρ (novG_sound ρ Γ hΓ) hρ hvs n c 0 (cs + vsz + 1) { s with pc := 0 } hlc hvc rfl hm
        (by rw [hfo]; omega)
      have hE := embed_at hC P a hs hGC
      have hlsC := Steps.ls_eq hC
      have hmC : ∀ k < n, ({ sC with pc := sC.pc + a } : St).m k = encode (ρ k) := by
        intro k hk; show sC.m k = _; rw [mC k (by omega)]; exact hm k hk
      have hkC : ({ sC with pc := sC.pc + a } : St).stk = (S.m, S.lr) :: S.stk := by show sC.stk = _; rw [hlsC.2]; exact hstk
      by_cases hct : ctruth ρ c = true
      · have pC := tC hct
        rw [hfo] at pC
        have hGv : GSound ρ Γv := by rw [hΓv]; exact condUpd_sound ρ hρ hvs Γ hΓ c hlc true hct
        have h0 : rowsSem2 Φ ρ (.row c v rest) = sem2 Φ ρ v := by simp [rowsSem2, hct]
        rw [h0] at hq ⊢
        refine Ret.pre hE (compileV_ok (novG Γv) Φ Dom hΦ ρ (novG_sound2 Φ ρ Γv hGv) hρ hvs tgt ar n entry self hself P hcall hloop v hlv hav hvv (ht1 hct)
          (a + cs) (by omega) hGV _ S (by show sC.pc + a = _; omega) hmC hkC ?_)
        intro u hu ku ru
        rw [← hvsz] at hu
        refine Ret.pre (Steps2.go' _ (a + cs + vsz) hu hGB (Steps2.refl _)) (hq _ ?_ ?_ ?_)
        · simp only [step2, step]; omega
        · simp only [step2, step]; exact ku
        · simp only [step2, step]; exact ru
      · have hcf : ctruth ρ c = false := by simpa using hct
        have pC := fC hcf
        have hGn : GSound ρ Γn := by rw [hΓn]; exact condUpd_sound ρ hρ hvs Γ hΓ c hlc false hcf
        have h0 : rowsSem2 Φ ρ (.row c v rest) = rowsSem2 Φ ρ rest := by simp [rowsSem2, hcf]
        rw [h0] at hq ⊢
        refine Ret.pre hE (ih Γn (a + cs + vsz + 1) _ hGn hlr har' hvr (ht2 hcf) (by omega) hGR (by show sC.pc + a = _; omega) hmC hkC ?_)
        intro u hu ku ru
        rw [← hrsz] at hu
        exact hq u (by omega) ku ru

/-- 関数 1 つの全体の命令列(位置 `a`、番号 `f`、引数 `n` 個) -/
def fnT (tgt : Nat → Nat) (n f a : Nat) (R : Rows) : Array I2 :=
  fcodeG n (compileT n tgt f (a + 1 + n) (fun _ => none) (a + 1 + n) R)

/-- 関数の表が `P` の `tgt f` 番目から置かれていれば、燃料 `k` の内で止まる呼びはどれも正しく戻る。先頭へ戻って入り直す時も同じ -/
theorem fuelT (body : Nat → Rows) (ar tgt : Nat → Nat) (P : Array I2)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fnT tgt (ar f) f (tgt f) (body f))[k]? = some x → P[tgt f + k]? = some x) :
    ∀ k, CallOk P tgt ar (ΦRF body k) (DomRF body k) ∧ ∀ f, LoopOk P (ar f) (tgt f + 1 + ar f) f (ΦRF body k) (DomRF body k) := by
  intro k
  induction k with
  | zero => exact ⟨fun f vs s _ _ _ _ _ hD => hD.elim, fun f vs s S _ _ _ _ _ _ hD => hD.elim⟩
  | succ k ih =>
      obtain ⟨hcall, hloop⟩ := ih
      have hL : ∀ f, LoopOk P (ar f) (tgt f + 1 + ar f) f (ΦRF body (k + 1)) (DomRF body (k + 1)) := by
        intro f vs s S hs hlen hall hin hm hstk hD
        obtain ⟨B, hB⟩ : ∃ B, B = compileT (ar f) tgt f (tgt f + 1 + ar f) (fun _ => none) (tgt f + 1 + ar f) (body f) := ⟨_, rfl⟩
        have hP' : ∀ i x, (fcodeG (ar f) B)[i]? = some x → P[tgt f + i]? = some x := by rw [hB]; exact hP f
        refine compileT_ok (ΦRF body k) (DomRF body k) (ΦRF_inR body (fun g => (hb g).1) k) (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs)
          tgt ar (ar f) (tgt f + 1 + ar f) f rfl P hcall (hloop f) S (body f) (fun _ => none) (tgt f + 1 + ar f) s
          (by intro j lo hi h; cases h) (hb f).1 (hb f).2.1 (hb f).2.2 hD (Nat.le_refl _) ?_ hs
          (by intro j hj; rw [envOf_eq vs hall j (by omega)]; exact hm j (by omega)) hstk ?_
        · rw [← hB]; intro i x hi
          have hlt : i < B.size := by
            rcases Nat.lt_or_ge i B.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at hi; cases hi
          have h1 := hP' _ _ (fG_body (ar f) B i hlt)
          rw [Array.getElem?_eq_getElem hlt] at hi; cases hi
          simpa [Nat.add_assoc] using h1
        · rw [← hB]; intro u hu ku ru
          have g1 : Steps2 P u (step2 I2.leave u) :=
            Steps2.go' I2.leave (tgt f + ((1 + ar f) + B.size)) (by omega) (hP' _ _ (fG_leave (ar f) B)) (Steps2.refl _)
          have e1 : step2 I2.leave u = { u with pc := u.pc + 1, m := S.m, lr := S.lr, stk := S.stk } := by simp [step2, ku]
          have g2 : Steps2 P (step2 I2.leave u) (step2 I2.ret (step2 I2.leave u)) :=
            Steps2.go' I2.ret (tgt f + ((1 + ar f) + B.size + 1)) (by rw [e1]; simp only []; omega) (hP' _ _ (fG_ret (ar f) B)) (Steps2.refl _)
          refine ⟨_, g1.trans g2, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e1] <;> simp only [step2]
          exact ru
      refine ⟨?_, hL⟩
      intro f vs s hpc hlen hall hin hreg hD
      refine fcodeT_ok_at (ar f) _ P (tgt f) (hP f) (envOf vs) (ΦRF body (k + 1) f vs) s ?_ hpc ?_
      · intro t ht hm _ kt _
        obtain ⟨u, hu, r⟩ := hL f vs t s ht hlen hall hin (by intro j hj; rw [hm j (by omega), envOf_eq vs hall j hj]) kt hD
        exact ⟨u, hu, Or.inr r⟩
      · intro j hj; rw [envOf_eq vs hall j (by omega)]; exact hreg j (by omega)

/-- 呼ぶ側の式 `e` の保存(`compileS2_fuelR_ok` の、末尾の呼びを飛びにする版) -/
theorem compileS2_fuelT_ok (body : Nat → Rows) (ar tgt : Nat → Nat) (P : Array I2)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fnT tgt (ar f) f (tgt f) (body f))[k]? = some x → P[tgt f + k]? = some x)
    (k : Nat) (ρ : Nat → Option Int) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z) (Γ : Ctx) (hΓ : GSound ρ Γ) (base : Nat)
    (e : SirZT.E) (he : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base) (a d : Nat) :
    CompOk (novG Γ) (ΦRF body k) (DomRF body k) ρ base tgt P e a d :=
  compileS2_ok_at (novG Γ) _ _ (ΦRF_inR body (fun f => (hb f).1) k) ρ (novG_sound2 _ ρ Γ hΓ) hρ hvs base tgt ar P
    (fuelT body ar tgt P hb hP k).1 e he har hv a d

end SirZBody

#print axioms SirZBody.compileS2_fuelT_ok
