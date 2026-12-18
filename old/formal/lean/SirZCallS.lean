import SirZCallR
open SirZAsm SirZF SirZStkArg SirZBody

/-! ## ⚠ 空虚な形(使わない)
`body_bridge_rec`・`body_bridge_rec_closed`は、前提 `hP : ∀ f …`(全ての関数番号 `f` で本体が `tgt f` 番地にある)と `tgt` の単射性を併せると、有限の `P2` では同時に満たせず、**結論が空虚**になる(2026-12-08 に発見)。
修理済みの形は `SirZCallV`・`SirZCallY`(`f < nf` に限る)と、その実例 `SirZCallW5`〜`W10`(`fact_bridge_all`・`rec_real_chk`・`rec_real_chk2`)。
この定理を新しい橋の証明に使わないこと(個々の段の補題は正しく、使ってよい)。`DESIGN_OPT_PROOF.md` の「欠陥の発見(2026-12-08)」を参照。 -/

/-!
# 停止の番地 `n` を出口から切り離した `CompOkN`(再帰の呼びを通す)

`CompOkG` は走りの終点を出口 `a + |コード|` に最初に着くまでとしていたので、呼び先の走りが同じ番地を通る(自分を呼ぶ)と成り立たない。
`CompOkN` は「どこにも着かない番地 `n`(コードの範囲の外)」と親の範囲 `[a0, N)` を引数に取り、子へはそのまま渡す。
不変条件 `GN a0 N` を持つ `PathG P n` の道で、出口には `pc = a + |コード|` で着く(`n` と同じとは限らない)。
-/
namespace SirZBody

/-- 式の走りの結論(`n`・親の範囲 `[a0, N)` を引数に取る) -/
def CompOkN (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (e : SirZAsm.E) (a d : Nat) : Prop :=
  ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
    (∀ k x, (compileS2 nov base C.tgt a d e)[k]? = some x → P[a + k]? = some x) → Term Φ C.Dom ρ e →
    ∀ a0 N n : Nat, a0 ≤ a → a + (compileS2 nov base C.tgt a d e).size ≤ N →
      (n < a ∨ a + (compileS2 nov base C.tgt a d e).size ≤ n) → (∀ c, GN P C a0 N c → c.pc ≠ n) →
    ∃ s', PathG P n (GN P C a0 N) s s' ∧
      s'.pc = a + (compileS2 nov base C.tgt a d e).size ∧
      s'.r 0 = encode (sem2 Φ ρ e) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk

theorem lit_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (n : Int) (hl : (SirZAsm.E.lit n).lits2) (a d : Nat) :
    CompOkN nov Φ ρ base C P (.lit n) a d := by
  intro s hs hm hG _ a0 N nn ha0 hN hn hne
  have hl' : -M ≤ n ∧ n ≤ M := hl
  have hc : clamp n = some n := by simp [clamp, hl']
  have hg : P[a]? = some (I2.base (I.movi 0 n)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
  have hsz : (compileS2 nov base C.tgt a d (.lit n)).size = 1 := by simp [compileS2]
  rw [hsz] at hN hn
  refine ⟨step (I.movi 0 n) s, ?_, ?_, ?_, ?_, ?_⟩
  · refine PathG.go' (I2.base (I.movi 0 n)) a hs hg (by omega) ?_ (PathG.here _)
    left
    exact ⟨by omega, by omega, SFact_of_base (c := s) (by rw [hs]; exact hg)⟩
  · simp [step, St.set, hs, compileS2]
  · simp [step, St.set, sem2, hc, encode]
  · intro j _; simp [step, St.set]
  · simp [step, St.set]

theorem var_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (k : Nat) (hv : k < base) (a d : Nat) :
    CompOkN nov Φ ρ base C P (.var k) a d := by
  intro s hs hm hG _ a0 N nn ha0 hN hn hne
  have hg : P[a]? = some (I2.base (I.ldr 0 k)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
  have hsz : (compileS2 nov base C.tgt a d (.var k)).size = 1 := by simp [compileS2]
  rw [hsz] at hN hn
  refine ⟨step (I.ldr 0 k) s, ?_, ?_, ?_, ?_, ?_⟩
  · refine PathG.go' (I2.base (I.ldr 0 k)) a hs hg (by omega) ?_ (PathG.here _)
    left
    exact ⟨by omega, by omega, SFact_of_base (c := s) (by rw [hs]; exact hg)⟩
  · simp [step, St.set, hs, compileS2]
  · simp [step, St.set, sem2, hm k (by omega)]
  · intro j _; simp [step, St.set]
  · simp [step, St.set]

theorem neglit_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (n : Int) (hl : (SirZAsm.E.lit n).lits2) (a d : Nat) :
    CompOkN nov Φ ρ base C P (.neg (.lit n)) a d := by
  intro s hs hm hG _ a0 N nn ha0 hN hn hne
  have hl' : -M ≤ n ∧ n ≤ M := hl
  have hc : clamp n = some n := by simp [clamp, hl']
  have hg : P[a]? = some (I2.base (I.movi 0 (-n))) := by
    simpa [compileS2] using hG 0 _ (by simp [compileS2])
  have hsz : (compileS2 nov base C.tgt a d (.neg (.lit n))).size = 1 := by simp [compileS2]
  rw [hsz] at hN hn
  refine ⟨step (I.movi 0 (-n)) s, ?_, ?_, ?_, ?_, ?_⟩
  · refine PathG.go' (I2.base (I.movi 0 (-n))) a hs hg (by omega) ?_ (PathG.here _)
    left
    exact ⟨by omega, by omega, SFact_of_base (c := s) (by rw [hs]; exact hg)⟩
  · simp [step, St.set, hs, compileS2]
  · simp [step, St.set, sem2, hc, encode]
  · intro j _; simp [step, St.set]
  · simp [step, St.set]

theorem op2_simple_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (C : CCtx) (P : Array I2) (o : AOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hv : r.maxVar ≤ base) (hsr : simpleR r = true) (ih : CompOkN nov Φ ρ base C P l a d) :
    CompOkN nov Φ ρ base C P (.op o l r) a d := by
  intro s hs hm hG hTm a0 N n ha0 hN hn hne
  have hc : compileS2 nov base C.tgt a d (.op o l r) = compileS2 nov base C.tgt a d l ++
      (#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base := by
    simp [compileS2, hsr]
  rw [hc] at hG hN hn ⊢
  have hrl := simpleR_lits r hsr hr
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  have hsizeT : 0 < ((#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r))).size := by
    simp only [Array.size_append, Array.size_singleton]; omega
  generalize hTT : (#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)) = T at *
  simp only [Array.size_append, Array.size_map] at hN hn ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTm.1 a0 N n ha0 (by omega) (by omega) hne
  obtain ⟨s2, h2, q2, r2, m2⟩ := opTailS_ok ρ hρ base o (mb nov l) (mb nov r) r (sem2 Φ ρ l) hsr hrl hv
    { s1 with pc := 0 } rfl (by intro k hk; show s1.m k = _; rw [m1 k (by omega)]; exact hm k hk) r1 hin
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs l hl hf)
    (fun hf => by
      obtain ⟨z, hz⟩ := mb_sound2 nov Φ hΦ hnov ρ hρ hvs r hr hf
      exact ⟨z, by rw [← sem2_lits Φ ρ r hrl]; exact hz⟩)
  rw [hTT] at h2 q2
  have hls := Steps.ls_eq h2
  have h6 := embed_atG h2 P C (a + (compileS2 nov base C.tgt a d l).size) p1 (by simpa using place_right hG) a0 N n
    (by omega) (by omega) (by omega)
  refine ⟨_, h1.trans (by omega) h6, ?_, ?_, ?_, ?_⟩
  · have := q2; simp only [Array.size_append, Array.size_map] at this ⊢; omega
  · simp only []; rw [r2]; show _ = encode (arith o (sem2 Φ ρ l) (sem2 Φ ρ r)); rw [sem2_lits Φ ρ r hrl]
  · intro j hj; simp only []; rw [m2]; exact m1 j hj
  · simp only []; rw [hls.2]; exact k1

theorem neg2_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (C : CCtx) (P : Array I2) (e : SirZAsm.E) (a d : Nat) (he : e.lits2) (hne : ∀ n, e ≠ .lit n)
    (ih : CompOkN nov Φ ρ base C P e a d) : CompOkN nov Φ ρ base C P (.neg e) a d := by
  intro s hs hm hG hTm a0 N n ha0 hN hn hnn
  rw [compileS2_neg nov base C.tgt a d e hne] at hG hN hn ⊢
  have hsz : 0 < ((negTail (mb nov e)).map I2.base).size := by
    simp only [Array.size_map]; cases mb nov e <;> simp [negTail]
  simp only [Array.size_append] at hN hn ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTm a0 N n ha0 (by omega) (by omega) hnn
  have hin : InR (sem2 Φ ρ e) := sem2_inR Φ hΦ ρ hρ e he
  have hT := negTail_ok (mb nov e) { s1 with pc := 0 } rfl (sem2 Φ ρ e) hin r1
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs e he hf)
  have h5 : Steps (negTail (mb nov e)) { s1 with pc := 0 } (run (negTail (mb nov e)) 10 { s1 with pc := 0 }) :=
    run_steps _ _ _
  have hb := place_right hG
  have hls := Steps.ls_eq h5
  have hTpc := hT.2.1
  have hm0 : (Array.map I2.base (negTail (mb nov e))).size = (negTail (mb nov e)).size := Array.size_map ..
  have h6 := embed_atG h5 P C (a + (compileS2 nov base C.tgt a d e).size) p1 (by simpa using hb) a0 N n
    (by omega) (by omega) (by omega)
  refine ⟨_, h1.trans (by omega) h6, ?_, ?_, ?_, ?_⟩
  · show _ + _ = _; omega
  · simp only []; rw [hT.1]; simp [sem2]
  · intro j hj; simp only []; rw [hT.2.2]; exact m1 j hj
  · simp only []; rw [hls.2]; exact k1

theorem op2_gen_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (C : CCtx) (P : Array I2) (o : AOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hsr : simpleR r = false)
    (ihl : CompOkN nov Φ ρ base C P l a d)
    (ihr : ∀ a', CompOkN nov Φ ρ base C P r a' (d + 1)) :
    CompOkN nov Φ ρ base C P (.op o l r) a d := by
  intro s hs hm hG hTm a0 N n ha0 hN hn hne
  have hc : compileS2 nov base C.tgt a d (.op o l r) = compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))]
      ++ compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r
      ++ (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base := by
    simp [compileS2, hsr]
  rw [hc] at hG hN hn ⊢
  have hG1 := place_left hG
  have hG2 := place_left hG1
  have hGl := place_left hG2
  have hTsz : 0 < (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).size := by
    have h2 : (#[I.mov 10 0, I.ldr 9 (base + d)] : Array I).size = 2 := rfl
    simp only [Array.size_append]; omega
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  have hin' : InR (sem2 Φ ρ r) := sem2_inR Φ hΦ ρ hρ r hr
  generalize hTT : (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)) = T at *
  simp only [Array.size_append, Array.size_map, Array.size_singleton] at hN hn ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ihl s hs hm hGl hTm.1 a0 N n ha0 (by omega) (by omega) hne
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + d)) s1 := ⟨_, rfl⟩
  have e2pc : s2.pc = a + (compileS2 nov base C.tgt a d l).size + 1 := by simp [hs2, step, p1]
  have hgs : P[a + (compileS2 nov base C.tgt a d l).size]? = some (I2.base (I.str 0 (base + d))) := by
    simpa using place_right hG2 0 _ (by simp)
  have s2m : ∀ j, s2.m j = if j = base + d then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
  have s2ls := step_ls (I.str 0 (base + d)) s1
  obtain ⟨s3, h3, p3, r3, m3, k3⟩ := ihr (a + (compileS2 nov base C.tgt a d l).size + 1) s2 e2pc (by
    intro k hk
    have : k ≠ base + d := by omega
    rw [s2m, if_neg this, m1 k (by omega)]; exact hm k hk) (by simpa [Nat.add_assoc] using place_right hG1) hTm.2
    a0 N n (by omega) (by omega) (by omega) hne
  obtain ⟨s4, h4, q4, r4, m4⟩ := opTailN_ok ρ o (mb nov l) (mb nov r) r (base + d) (sem2 Φ ρ l) (sem2 Φ ρ r)
    { s3 with pc := 0 } rfl r3 (by
      have a1 : s3.m (base + d) = s2.m (base + d) := m3 (base + d) (by omega)
      show s3.m (base + d) = _
      rw [a1, s2m, if_pos rfl, r1]) hin hin'
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs l hl hf)
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs r hr hf)
    (fun hf => by have := nzlit_simple r hf; rw [hsr] at this; cases this)
  rw [hTT] at h4 q4
  have hls := Steps.ls_eq h4
  have h6 := embed_atG h4 P C (a + (compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size)
    p3 (by simpa [Nat.add_assoc] using place_right hG) a0 N n
    (by omega) (by omega) (by omega)
  have hstr : PathG P n (GN P C a0 N) s1 s2 := by
    rw [hs2]
    exact PathG.go' (I2.base (I.str 0 (base + d))) (a + (compileS2 nov base C.tgt a d l).size) p1 hgs (by omega)
      (Or.inl ⟨by omega, by omega, SFact_of_base (c := s1) (by rw [p1]; exact hgs)⟩) (PathG.here _)
  refine ⟨_, h1.trans (by omega) (hstr.trans (by omega) (h3.trans (by omega) h6)), ?_, ?_, ?_, ?_⟩
  · have := q4; show s4.pc + _ = _; omega
  · simp only []; rw [r4]; rfl
  · intro j hj; simp only []; rw [m4]
    show s3.m j = _
    rw [m3 j (by omega), s2m, if_neg (by omega)]; exact m1 j hj
  · simp only []; rw [hls.2]; show s3.stk = _; rw [k3]; rw [hs2, s2ls.2]; exact k1

theorem prep2_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (ρ : Nat → Option Int) (base : Nat) (C : CCtx) (P : Array I2) (e : SirZAsm.E) (a' dd : Nat)
    (ih : CompOkN nov Φ ρ base C P e a' dd)
    (PE : Array I2) (hPE : PE = if simpleR e = true then #[] else compileS2 nov base C.tgt a' dd e ++ #[I2.base (I.str 0 (base + dd))])
    (a0 N n : Nat) (ha0 : a0 ≤ a') (hN : a' + PE.size ≤ N) (hn : n < a' ∨ a' + PE.size ≤ n)
    (hne : ∀ c, GN P C a0 N c → c.pc ≠ n)
    (s : St) (hs : s.pc = a') (hm : ∀ k < base, s.m k = encode (ρ k))
    (hG : ∀ k x, PE[k]? = some x → P[a' + k]? = some x) (hTe : Term Φ C.Dom ρ e) :
    ∃ s', PathG P n (GN P C a0 N) s s' ∧ s'.pc = a' + PE.size ∧ (∀ j < base + dd, s'.m j = s.m j) ∧
      (simpleR e = false → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧ s'.stk = s.stk := by
  by_cases hsim : simpleR e = true
  · rw [hPE, if_pos hsim]
    refine ⟨s, PathG.here _, ?_, ?_, ?_, rfl⟩
    · simp [hs]
    · intro _ _; rfl
    · intro hf; rw [hsim] at hf; cases hf
  · have hsim' : simpleR e = false := by simpa using hsim
    rw [hPE, if_neg hsim] at hG hN hn ⊢
    simp only [Array.size_append, Array.size_singleton] at hN hn ⊢
    obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTe a0 N n ha0 (by omega) (by omega) hne
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + dd)) s1 := ⟨_, rfl⟩
    have hget : P[a' + (compileS2 nov base C.tgt a' dd e).size]? = some (I2.base (I.str 0 (base + dd))) := by
      simpa using place_right hG 0 _ (by simp)
    have hstr : PathG P n (GN P C a0 N) s1 s2 := by
      rw [hs2]
      refine PathG.go' (I2.base (I.str 0 (base + dd))) (a' + (compileS2 nov base C.tgt a' dd e).size) p1 hget
        (by omega) (Or.inl ⟨by omega, by omega, SFact_of_base (by rw [p1]; exact hget)⟩) ?_
      exact PathG.here _
    have s2m : ∀ j, s2.m j = if j = base + dd then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
    refine ⟨s2, h1.trans (by omega) hstr, ?_, ?_, ?_, ?_⟩
    · simp [hs2, step, p1]; omega
    · intro j hj; rw [s2m, if_neg (by omega)]; exact m1 j hj
    · intro _; rw [s2m, if_pos rfl, r1]
    · rw [hs2, (step_ls _ _).2]; exact k1

theorem cmp2_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (C : CCtx) (P : Array I2) (c : CmpOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hvl : l.maxVar ≤ base) (hvr : r.maxVar ≤ base)
    (ihl : ∀ a d, CompOkN nov Φ ρ base C P l a d) (ihr : ∀ a d, CompOkN nov Φ ρ base C P r a d) :
    CompOkN nov Φ ρ base C P (.cmp c l r) a d := by
  intro s hs hm hG hTm a0 N n ha0 hN hn hne
  let d1 := if simpleR l = true then d else d + 1
  have hc : compileS2 nov base C.tgt a d (.cmp c l r) =
      (if simpleR l = true then #[] else compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))])
      ++ (if simpleR r = true then #[] else compileS2 nov base C.tgt
          (a + (if simpleR l = true then #[] else compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))]).size) d1 r
          ++ #[I2.base (I.str 0 (base + d1))])
      ++ (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)]
        ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d))).map I2.base := by
    simp [compileS2, d1]
  rw [hc] at hG hN hn ⊢
  obtain ⟨PL, hPL⟩ : ∃ PL, PL = (if simpleR l = true then #[] else compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))]) := ⟨_, rfl⟩
  rw [← hPL] at hG hN hn ⊢
  obtain ⟨PR, hPR⟩ : ∃ PR, PR = (if simpleR r = true then #[] else compileS2 nov base C.tgt (a + PL.size) d1 r ++ #[I2.base (I.str 0 (base + d1))]) := ⟨_, rfl⟩
  rw [← hPR] at hG hN hn ⊢
  have hG1 := place_left hG
  have hGL := place_left hG1
  have hGR := place_right hG1
  have hGT := place_right hG
  simp only [Array.size_append] at hN hn ⊢
  generalize hTT : (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)]
        ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d))) = T at *
  have hTsz : 0 < T.size := by
    have h2 : (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)] : Array I).size = 2 := rfl
    rw [← hTT]; simp only [Array.size_append]; omega
  simp only [Array.size_map] at hN hn ⊢
  obtain ⟨sA, hA, pA, mA, eA, kA⟩ := prep2_N nov Φ ρ base C P l a d (ihl a d) PL hPL a0 N n ha0 (by omega) (by omega) hne s hs hm hGL hTm.1
  obtain ⟨sB, hB, pB, mB, eB, kB⟩ := prep2_N nov Φ ρ base C P r (a + PL.size) d1 (ihr _ d1) PR hPR a0 N n (by omega) (by omega) (by omega) hne sA
    pA (by intro k hk; rw [mA k (by omega)]; exact hm k hk) hGR hTm.2
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  have hin' : InR (sem2 Φ ρ r) := sem2_inR Φ hΦ ρ hρ r hr
  have hd1 : base + d ≤ base + d1 := by simp only [d1]; split <;> omega
  obtain ⟨sC, hC, qC, rC, mC⟩ := cmpRest_ok ρ base d d1 c (mb nov l) (mb nov r) l r (sem2 Φ ρ l) (sem2 Φ ρ r)
    (fun h => ⟨simpleR_lits l h hl, hvl, (sem2_lits Φ ρ l (simpleR_lits l h hl))⟩)
    (fun h => ⟨simpleR_lits r h hr, hvr, (sem2_lits Φ ρ r (simpleR_lits r h hr))⟩)
    hin hin'
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs l hl hf)
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs r hr hf)
    { sB with pc := 0 } rfl (by intro k hk; show sB.m k = _; rw [mB k (by (show k < base + d1; omega)), mA k (by omega)]; exact hm k hk)
    (fun hf => by
      have h1 : d1 = d + 1 := by simp [d1, hf]
      show sB.m (base + d) = _
      rw [mB (base + d) (by omega), eA hf])
    (fun hf => by exact eB hf)
  rw [hTT] at hC qC
  have h6 := embed_atG hC P C (a + (PL.size + PR.size)) (by rw [pB]; omega) (by simpa [Nat.add_assoc] using hGT) a0 N n
    (by omega) (by omega) (by omega)
  refine ⟨_, ((hA.trans (by omega) hB).trans (by omega) h6), ?_, ?_, ?_, ?_⟩
  · show sC.pc + _ = _; omega
  · simp only []; rw [rC]; rfl
  · intro j hj; simp only []; rw [mC]
    show sB.m j = _
    rw [mB j (by (show j < base + d1; omega)), mA j hj]
  · have hls := Steps.ls_eq hC
    simp only []; rw [hls.2]; show sB.stk = _; rw [kB, kA]

/-- 呼び先の走りの前提(`n` を引数にする): `n` が呼び先の範囲 `CR` に無ければ、`n` に着かずに戻る -/
def HCallN (Φ : Nat → List (Option Int) → Option Int) (C : CCtx) (P : Array I2) : Prop :=
  ∀ f (vs : List (Option Int)) (s : St), s.pc = C.tgt f → vs.length = C.ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
    (∀ k (h : k < vs.length), s.r k = encode vs[k]) → C.Dom f vs → ∀ n, (∀ c : St, C.CR c.pc → c.pc ≠ n) →
    ∃ s', PathG P n (fun c => C.CR c.pc) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk

theorem callEnd_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallN Φ C P)
    (as : List SirZAsm.E) (hl : ∀ a ∈ as, a.lits2) (d f a' : Nat) (har : C.ar f = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → C.Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTail nov base C.tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (a0 N n : Nat) (ha0 : a0 ≤ a') (hN : a' + (siteTail nov base C.tgt a' d f as).size ≤ N)
    (hn : n < a' ∨ a' + (siteTail nov base C.tgt a' d f as).size ≤ n)
    (hne : ∀ c, GN P C a0 N c → c.pc ≠ n)
    (s : St) (hs : s.pc = a') (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', PathG P n (GN P C a0 N) s s' ∧ s'.pc = a' + (siteTail nov base C.tgt a' d f as).size ∧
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
    have hpre := siteTail_pre nov base C.tgt a' d f as k hlt
    rw [hpre]
    simp [Array.getElem?_eq_getElem hlt] at hk
    rw [hk]
  have hsz := siteTail_size nov base C.tgt a' d f as
  have hemb := embed_atG h1 P C a' hs hT a0 N n ha0 (by rw [hsz] at hN; omega)
    (by rw [hsz] at hn; omega)
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a' } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
  · obtain ⟨hpc1, hr1⟩ := A hall
    have hu0pc : u0.pc = a' + (tailIL nov base d as).size := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.bl ((C.tgt f : Int) - ((a' : Int) + ((tailIL nov base d as).size : Nat)))) u0 := ⟨_, rfl⟩
    have u1pc : u1.pc = C.tgt f := by
      simp [hu1, step2, hu0pc]; omega
    have u1lr : u1.lr = a' + (tailIL nov base d as).size + 1 := by simp [hu1, step2, hu0pc]
    have hbl := hG _ _ (siteTail_bl nov base C.tgt a' d f as)
    have hargs : ∀ k (h : k < (as.map (sem2 Φ ρ)).length), u1.r k = encode (as.map (sem2 Φ ρ))[k] := by
      intro k hk
      have hk' : k < as.length := by simpa using hk
      simp [hu1, step2, hu0, List.getElem_map]; exact hr1 k hk'
    have hallsome : ∀ v ∈ as.map (sem2 Φ ρ), ∃ z, v = some z := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact hall a ha
    have hSF : GN P C a0 N u0 := by
      refine Or.inl ⟨by omega, by omega, ?_⟩
      intro t ht
      rw [hu0pc, hbl] at ht
      cases ht
      refine ⟨f, as.map (sem2 Φ ρ), ?_, by simp [har], hallsome, ?_, ?_, hD hall⟩
      · rw [hu0pc]; simp only [Int.ofNat_eq_natCast]; omega
      · intro v hv
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
        exact sem2_inR Φ hΦ ρ hρ a (hl a ha)
      · intro k hk
        have hk' : k < as.length := by simpa using hk
        simp [hu0, List.getElem_map]; exact hr1 k hk'
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hcall f (as.map (sem2 Φ ρ)) u1 u1pc (by simp [har]) hallsome (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact sem2_inR Φ hΦ ρ hρ a (hl a ha)) hargs (hD hall) n (fun c hc => hne c (Or.inr hc))
    have g2' : PathG P n (GN P C a0 N) u1 u2 :=
      g2.mono (fun c hc => Or.inr hc)
    have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
    have hcs : callSem (Φ f) (as.map (sem2 Φ ρ)) = Φ f (as.map (sem2 Φ ρ)) := by simp [callSem, hvall]
    have u2pc : u2.pc = a' + (tailIL nov base d as).size + 1 := by rw [p2, u1lr]
    have hmk : u2.m = s.m := by rw [m2]; simp [hu1, step2, hu0, m1]
    have hstk2 : u2.stk = s.stk := by rw [k2]; simp [hu1, step2, hu0, k1]
    have g1 : PathG P n (GN P C a0 N) u0 u2 := by
      refine PathG.go' _ (a' + (tailIL nov base d as).size) hu0pc hbl (by rw [hsz] at hn; omega) hSF ?_
      rw [← hu1]; exact g2'
    by_cases hany : as.any (mb nov) = true
    · obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.b 2)) u2 := ⟨_, rfl⟩
      have hb2 := hG _ _ (siteTail_b2 nov base C.tgt a' d f as hany)
      have g3 : PathG P n (GN P C a0 N) u2 u3 := by
        refine PathG.go' _ (a' + ((tailIL nov base d as).size + 1)) (by rw [u2pc]; omega) hb2
          (by rw [hsz] at hn; simp [hany] at hn; omega)
          (Or.inl ⟨by omega, by rw [hsz] at hN; simp [hany] at hN; omega, SFact_of_base (by rw [u2pc]; rw [show a' + (tailIL nov base d as).size + 1 = a' + ((tailIL nov base d as).size + 1) by omega]; exact hb2)⟩) ?_
        rw [← hu3]; exact PathG.here _
      refine ⟨u3, ((hemb.trans (by omega) g1).trans (by rw [u2pc]; rw [hsz] at hn; simp [hany] at hn; omega) g3), ?_, ?_, ?_, ?_⟩
      · simp [hu3, step2, step, u2pc, hsz, hany]; omega
      · rw [hcs]; simp [hu3, step2, step, r2]
      · simp [hu3, step2, step, hmk]
      · simp [hu3, step2, step, hstk2]
    · refine ⟨u2, (hemb.trans (by omega) g1), ?_, ?_, hmk, hstk2⟩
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
    have hmz := hG _ _ (siteTail_mz nov base C.tgt a' d f as hany)
    have g3 : PathG P n (GN P C a0 N) u0 u3 := by
      refine PathG.go' _ (a' + ((tailIL nov base d as).size + 2)) hu0pc hmz
        (by rw [hsz] at hn; simp [hany] at hn; omega)
        (Or.inl ⟨by omega, by rw [hsz] at hN; simp [hany] at hN; omega, SFact_of_base (by rw [hu0pc]; exact hmz)⟩) ?_
      rw [← hu3]; exact PathG.here _
    have hcs : callSem (Φ f) (as.map (sem2 Φ ρ)) = none := by
      have : (as.map (sem2 Φ ρ)).all Option.isSome = false := by
        cases h : (as.map (sem2 Φ ρ)).all Option.isSome with
        | false => rfl
        | true => exact absurd ((all_some_iff2 Φ ρ as).1 h) hall
      simp [callSem, this]
    refine ⟨u3, hemb.trans (by rw [hu0pc]; rw [hsz] at hn; simp [hany] at hn; omega) g3, ?_, ?_, ?_, ?_⟩
    · simp [hu3, step2, step, hu0pc, hsz, hany]; omega
    · rw [hcs]; simp [hu3, step2, step, St.set, hu0]; rfl
    · simp [hu3, step2, step, St.set, hu0, m1]
    · simp [hu3, step2, step, St.set, hu0, k1]


theorem argPh_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (ρ : Nat → Option Int) (base : Nat) (C : CCtx) (P : Array I2) (e : SirZAsm.E) (a dd : Nat)
    (ih : CompOkN nov Φ ρ base C P e a dd) (a0 N n : Nat) (ha0 : a0 ≤ a)
    (hN : a + (argCode nov base C.tgt a dd e).size ≤ N) (hn : n < a ∨ a + (argCode nov base C.tgt a dd e).size ≤ n)
    (hne : ∀ c, GN P C a0 N c → c.pc ≠ n) :
    ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argCode nov base C.tgt a dd e)[k]? = some x → P[a + k]? = some x) → Term Φ C.Dom ρ e →
      ∃ s', PathG P n (GN P C a0 N) s s' ∧ s'.pc = a + (argCode nov base C.tgt a dd e).size ∧
        (lateN e = none → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧
        (∀ j < base + dd, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hm hG hT
  by_cases hl : (lateN e).isSome = true
  · refine ⟨s, PathG.here _, by simp [argCode, hl, hs], ?_, fun _ _ => rfl, rfl⟩
    intro hn; simp [hn] at hl
  · have hn' : lateN e = none := by simpa using hl
    have hc : argCode nov base C.tgt a dd e = compileS2 nov base C.tgt a dd e ++ #[I2.base (I.str 0 (base + dd))] := by
      simp [argCode, hl]
    rw [hc] at hG hN hn ⊢
    simp only [Array.size_append, Array.size_singleton] at hN hn ⊢
    have hG1 := place_left hG
    obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm hG1 hT a0 N n ha0 (by omega) (by omega) hne
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + dd)) s1 := ⟨_, rfl⟩
    have hget : P[a + (compileS2 nov base C.tgt a dd e).size]? = some (I2.base (I.str 0 (base + dd))) := by
      simpa using place_right hG 0 _ (by simp)
    have hstr : PathG P n (GN P C a0 N) s1 s2 := by
      rw [hs2]
      refine PathG.go' (I2.base (I.str 0 (base + dd))) (a + (compileS2 nov base C.tgt a dd e).size) p1 hget
        (by omega) (Or.inl ⟨by omega, by omega, SFact_of_base (by rw [p1]; exact hget)⟩) ?_
      exact PathG.here _
    have s2m : ∀ j, s2.m j = if j = base + dd then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
    refine ⟨s2, h1.trans (by omega) hstr, by simp [hs2, step, p1]; omega, ?_, ?_, ?_⟩
    · intro _; rw [s2m, if_pos rfl, r1]
    · intro j hj; rw [s2m, if_neg (by omega)]; exact m1 j hj
    · rw [hs2, (step_ls _ _).2]; exact k1

theorem call1_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallN Φ C P)
    (f : Nat) (x : SirZAsm.E) (a d : Nat) (har : C.ar f = 1) (hx : x.lits2) (ih : CompOkN nov Φ ρ base C P x a d) :
    CompOkN nov Φ ρ base C P (.call1 f x) a d := by
  intro s hs hm hG hTm a0 N n ha0 hN hn hne
  have hc : compileS2 nov base C.tgt a d (.call1 f x) = argCode nov base C.tgt a d x
      ++ siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size) d f [x] := by simp [compileS2, argCode]
  rw [hc] at hG hN hn ⊢
  simp only [Array.size_append] at hN hn ⊢
  have hsz0 : 0 < (siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size) d f [x]).size := by
    rw [siteTail_size]; omega
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_N nov Φ ρ base C P x a d ih a0 N n ha0 (by omega) (by omega) hne
    s hs hm (place_left hG) hTm.1
  obtain ⟨s3, h3, p3, r3, m3, k3⟩ := callEnd_N nov Φ hΦ hnov ρ hρ hvs base C P hcall [x]
    (by intro a ha; simp at ha; subst ha; exact hx) d f _ (by simpa using har)
    (by intro hh; apply hTm.2; intro v hv; simp at hv; subst hv; exact hh x (by simp))
    (by simpa [Nat.add_assoc] using place_right hG)
    a0 N n (by omega) (by omega) (by omega) hne
    s1 p1
    (by intro j hj hn; simp at hj; subst hj; simpa using hs1 hn)
  refine ⟨s3, h1.trans (by omega) h3, ?_, ?_, ?_, ?_⟩
  · rw [p3]; omega
  · rw [r3]; rfl
  · intro j hj; rw [m3]; exact m1 j hj
  · rw [k3]; exact k1

theorem call2_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallN Φ C P)
    (f : Nat) (x y : SirZAsm.E) (a d : Nat) (har : C.ar f = 2) (hx : x.lits2) (hy : y.lits2)
    (ihx : CompOkN nov Φ ρ base C P x a d) (ihy : ∀ a', CompOkN nov Φ ρ base C P y a' (d + 1)) :
    CompOkN nov Φ ρ base C P (.call2 f x y) a d := by
  intro s hs hm hG hTm a0 N n ha0 hN hn hne
  have hc : compileS2 nov base C.tgt a d (.call2 f x y) = argCode nov base C.tgt a d x
      ++ argCode nov base C.tgt (a + (argCode nov base C.tgt a d x).size) (d + 1) y
      ++ siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size
          + (argCode nov base C.tgt (a + (argCode nov base C.tgt a d x).size) (d + 1) y).size) d f [x, y] := by
    simp [compileS2, argCode]
  rw [hc] at hG hN hn ⊢
  have hG1 := place_left hG
  have hGx := place_left hG1
  obtain ⟨AX, hX⟩ : ∃ AX, AX = argCode nov base C.tgt a d x := ⟨_, rfl⟩
  rw [← hX] at hG hG1 hGx hN hn ⊢
  obtain ⟨AY, hY⟩ : ∃ AY, AY = argCode nov base C.tgt (a + AX.size) (d + 1) y := ⟨_, rfl⟩
  rw [← hY] at hG hG1 hN hn ⊢
  obtain ⟨ST, hS⟩ : ∃ ST, ST = siteTail nov base C.tgt (a + AX.size + AY.size) d f [x, y] := ⟨_, rfl⟩
  rw [← hS] at hG hN hn ⊢
  have hsz0 : 0 < ST.size := by
    rw [hS, siteTail_size]; omega
  simp only [Array.size_append] at hN hn ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_N nov Φ ρ base C P x a d ihx a0 N n ha0 (by rw [← hX]; omega) (by rw [← hX]; omega) hne
    s hs hm (by rw [← hX]; exact hGx) hTm.1
  rw [← hX] at p1
  obtain ⟨s2, h2, p2, hs2, m2, k2⟩ := argPh_N nov Φ ρ base C P y (a + AX.size) (d + 1) (ihy _) a0 N n (by omega) (by rw [← hY]; omega) (by rw [← hY]; omega) hne s1 p1
    (by intro k hk; rw [m1 k (by omega)]; exact hm k hk) (by rw [← hY]; simpa [Nat.add_assoc] using place_right hG1)
    hTm.2.1
  rw [← hY] at p2
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_N nov Φ hΦ hnov ρ hρ hvs base C P hcall [x, y]
    (by intro a ha; simp at ha; cases ha with | inl h => subst h; exact hx | inr h => subst h; exact hy) d f (a + AX.size + AY.size) (by simpa using har)
    (by intro hh; apply hTm.2.2; intro v hv; simp at hv; cases hv with | inl h => subst h; exact hh x (by simp) | inr h => subst h; exact hh y (by simp))
    (by rw [← hS]; simpa [Array.size_append, Nat.add_assoc] using place_right hG)
    a0 N n (by omega) (by rw [← hS]; omega) (by rw [← hS]; omega) hne s2 p2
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
  refine ⟨s5, h1.trans (by omega) (h2.trans (by omega) h5), ?_, ?_, ?_, ?_⟩
  · rw [p5]; rw [hS] at *; omega
  · rw [r5]; rfl
  · intro j hj; rw [m5, m2 j (by omega)]; exact m1 j hj
  · rw [k5, k2]; exact k1

theorem compileS2_okN (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallN Φ C P) :
    ∀ (e : SirZAsm.E), e.lits2 → e.arOk C.ar → e.maxVar ≤ base → ∀ a d, CompOkN nov Φ ρ base C P e a d := by
  intro e
  induction e with
  | anil => intro hl; exact hl.elim
  | acons a r _ _ => intro hl; exact hl.elim
  | callN f a _ => intro hl; exact hl.elim
  | lit n => intro hl _ _ a d; exact lit_N nov Φ ρ base C P n hl a d
  | var k =>
      intro _ _ hv a d
      exact var_N nov Φ ρ base C P k (by simp only [SirZAsm.E.maxVar] at hv; omega) a d
  | neg e ih =>
      intro hl har hv a d
      by_cases hlit : ∃ n, e = .lit n
      · obtain ⟨n, rfl⟩ := hlit
        exact neglit_N nov Φ ρ base C P n hl a d
      · exact neg2_N nov Φ hΦ hnov ρ hρ hvs base C P e a d hl (fun n h => hlit ⟨n, h⟩)
          (ih hl har (by simpa [SirZAsm.E.maxVar] using hv) a d)
  | cmp c l r ihl ihr =>
      intro hl har hv a d
      exact cmp2_N nov Φ hΦ hnov ρ hρ hvs base C P c l r a d hl.1 hl.2
        (by simp only [SirZAsm.E.maxVar] at hv; omega) (by simp only [SirZAsm.E.maxVar] at hv; omega)
        (ihl hl.1 har.1 (by simp only [SirZAsm.E.maxVar] at hv; omega)) (ihr hl.2 har.2 (by simp only [SirZAsm.E.maxVar] at hv; omega))
  | op o l r ihl ihr =>
      intro hl har hv a d
      by_cases hsr : simpleR r = true
      · exact op2_simple_N nov Φ hΦ hnov ρ hρ hvs base C P o l r a d hl.1 hl.2
          (by simp only [SirZAsm.E.maxVar] at hv; omega) hsr (ihl hl.1 har.1 (by simp only [SirZAsm.E.maxVar] at hv; omega) a d)
      · have hsr' : simpleR r = false := by simpa using hsr
        exact op2_gen_N nov Φ hΦ hnov ρ hρ hvs base C P o l r a d hl.1 hl.2 hsr'
          (ihl hl.1 har.1 (by simp only [SirZAsm.E.maxVar] at hv; omega) a d)
          (fun a' => ihr hl.2 har.2 (by simp only [SirZAsm.E.maxVar] at hv; omega) a' (d + 1))
  | call1 f x ih =>
      intro hl har hv a d
      exact call1_N nov Φ hΦ hnov ρ hρ hvs base C P hcall f x a d har.1 hl (ih hl har.2 (by simpa [SirZAsm.E.maxVar] using hv) a d)
  | call2 f x y ihx ihy =>
      intro hl har hv a d
      exact call2_N nov Φ hΦ hnov ρ hρ hvs base C P hcall f x y a d har.1 hl.1 hl.2
        (ihx hl.1 har.2.1 (by simp only [SirZAsm.E.maxVar] at hv; omega) a d)
        (fun a' => ihy hl.2 har.2.2 (by simp only [SirZAsm.E.maxVar] at hv; omega) a' (d + 1))

theorem fcodeN_pathG (n : Nat) (B : Array I2) (P : Array I2) (a : Nat) (G : St → Prop)
    (hG : ∀ k x, (fcodeG n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int) (nx : Nat)
    (hnx : nx < a ∨ a + (fcodeG n B).size ≤ nx)
    (hGr : ∀ c : St, a ≤ c.pc → c.pc < a + (fcodeG n B).size → G c)
    (hne : ∀ c, G c → c.pc ≠ nx)
    (hbody : ∀ s : St, s.pc = a + 1 + n → (∀ k < n, s.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 1 + n + k]? = some x) →
      ∃ s', PathG P nx G s s' ∧ s'.pc = a + 1 + n + B.size ∧ s'.r 0 = encode res ∧ s'.stk = s.stk)
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (R k)) :
    ∃ s', PathG P nx G s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  have hsz := fG_size n B
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have e1l : s1.lr = s.lr := by simp [hs1, step2]
  have g1 : RunIn P a (a + (fcodeG n B).size) s s1 := by
    rw [hs1]; exact RunIn.go' I2.enter a hs (by simpa using hG 0 _ (fG_enter n B)) (Nat.le_refl _) (by omega) (RunIn.refl _)
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1⟩ := pstore_nostr_m n { s1 with pc := 0 } rfl
  have hst := RunIn.embed ht P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fG_stores n B i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : RunIn P a (a + (fcodeG n B).size) s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢
    exact this.mono (by omega) (by rw [pstore_size]; omega)
  have htpc : ({ t with pc := t.pc + (a + 1) } : St).pc = a + 1 + n := by simp [pt]; omega
  obtain ⟨u, hu, pu, ru, ku⟩ := hbody { t with pc := t.pc + (a + 1) } htpc (by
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
  have g3 : RunIn P a (a + (fcodeG n B).size) u u2 :=
    RunIn.go' I2.leave _ hu1pc (hG _ _ (fG_leave n B)) (by omega) (by omega) (RunIn.refl _)
  have hu2pc : u2.pc = a + ((1 + n) + B.size + 1) := by simp [hu2, hu1pc]; omega
  have g4 : RunIn P a (a + (fcodeG n B).size) u2 (step2 I2.ret u2) :=
    RunIn.go' I2.ret _ hu2pc (hG _ _ (fG_ret n B)) (by omega) (by omega) (RunIn.refl _)
  have p1 : PathG P nx G s { t with pc := t.pc + (a + 1) } :=
    ((g1.trans hst').toPathG hnx hGr)
  have p2 : PathG P nx G { t with pc := t.pc + (a + 1) } u := hu
  have p3 : PathG P nx G u (step2 I2.ret u2) := (g3.trans g4).toPathG hnx hGr
  refine ⟨step2 I2.ret u2, p1.trans (by omega) (p2.trans (by omega) p3), ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]


/-- 引数の尺度 `μ` で止まりを言う文脈: `Dom` は「尺度 `< k`」、`CR` は全関数の範囲 -/
def CtxM (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (body : Nat → SirZAsm.E) (ar tgt : Nat → Nat)
    (μ : Nat → List (Option Int) → Nat) (k : Nat) : CCtx where
  tgt := tgt
  ar := ar
  Dom := fun f vs => μ f vs < k
  CR := fun x => ∃ g, tgt g ≤ x ∧ x < tgt g + fLen nov body ar tgt g

/-- **自分を呼んでもよい呼び先の走り**: 呼び先の本体は、引数が値のとき、自分の尺度より小さい尺度でしか呼ばない(`hterm`)。
`k` についての強い帰納法で、尺度 `< k` の呼びがすべて `HCallN` を満たす。 -/
theorem hcallN_meas (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → SirZAsm.E) (ar tgt : Nat → Nat) (μ : Nat → List (Option Int) → Nat) (P2 : Array I2)
    (hΦeq : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      Φ f vs = sem2 Φ (envOf vs) (body f))
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f)
    (hterm : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      Term Φ (fun g ws => μ g ws < μ f vs) (envOf vs) (body f))
    (hP : ∀ f k x, (fcodeG (ar f) (fBody nov body ar tgt f))[k]? = some x → P2[tgt f + k]? = some x) :
    ∀ k, HCallN Φ (CtxM nov body ar tgt μ k) P2 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro f vs s hpc hlen hall hin hreg hDom n hn
    have hlt : μ f vs < k := hDom
    have hlen' : vs.length = ar f := hlen
    have hvs' : ∀ j, ∃ z, envOf vs j = some z := by
      intro j; unfold envOf
      cases h : vs[j]? with
      | none => exact ⟨0, rfl⟩
      | some v => cases v with
        | none => exact ⟨0, rfl⟩
        | some z => exact ⟨z, rfl⟩
    have hsz := fG_size (ar f) (fBody nov body ar tgt f)
    have hlenF : fLen nov body ar tgt f = 1 + ar f + (fBody nov body ar tgt f).size + 2 := hsz
    have hCtx := ih (μ f vs) hlt
    obtain ⟨hl, har, hv⟩ := hb f
    have hnr : n < tgt f ∨ tgt f + (fcodeG (ar f) (fBody nov body ar tgt f)).size ≤ n := by
      rcases Nat.lt_or_ge n (tgt f) with h1 | h1
      · exact Or.inl h1
      · rcases Nat.lt_or_ge n (tgt f + (fcodeG (ar f) (fBody nov body ar tgt f)).size) with h2 | h2
        · exact absurd rfl (hn { s with pc := n } ⟨f, h1, h2⟩)
        · exact Or.inr h2
    refine fcodeN_pathG (ar f) (fBody nov body ar tgt f) P2 (tgt f) (fun c => (CtxM nov body ar tgt μ k).CR c.pc)
      (hP f) (envOf vs) (Φ f vs) n hnr ?_ (fun c hc => hn c hc) ?_ s hpc ?_
    · intro c h1 h2
      exact ⟨f, h1, by simpa [fLen] using h2⟩
    · intro t ht hm hGB
      have hok := compileS2_okN nov Φ hΦ hnov (envOf vs) (envOf_inR_gen vs hin) hvs' (ar f) (CtxM nov body ar tgt μ (μ f vs)) P2
        hCtx (body f) hl har hv (tgt f + 1 + ar f) 0
      have hsB : (compileS2 nov (ar f) (CtxM nov body ar tgt μ (μ f vs)).tgt (tgt f + 1 + ar f) 0 (body f)).size = (fBody nov body ar tgt f).size := rfl
      obtain ⟨u, hpg, hupc, hur, hum, huk⟩ := hok t ht hm hGB (hterm f vs hlen' hall hin)
        (tgt f + 1 + ar f) (tgt f + 1 + ar f + (fBody nov body ar tgt f).size) n (Nat.le_refl _)
        (by rw [hsB]; omega) (by rw [hsB]; omega)
        (by
          intro c hc
          rcases hc with ⟨h1, h2, _⟩ | ⟨g, hg1, hg2⟩
          · exact hn c ⟨f, by have : (CtxM nov body ar tgt μ (μ f vs)).tgt f = tgt f := rfl; omega, by
              show c.pc < tgt f + fLen nov body ar tgt f
              omega⟩
          · exact hn c ⟨g, hg1, hg2⟩)
      refine ⟨u, ?_, hupc, ?_, huk⟩
      · refine hpg.mono ?_
        intro c hc
        rcases hc with ⟨h1, h2, _⟩ | ⟨g, hg1, hg2⟩
        · exact ⟨f, by have : (CtxM nov body ar tgt μ (μ f vs)).tgt f = tgt f := rfl; omega, by
            show c.pc < tgt f + fLen nov body ar tgt f
            omega⟩
        · exact ⟨g, hg1, hg2⟩
      · rw [hur, hΦeq f vs hlen' hall hin]
    · intro j hj
      have hj' : j < vs.length := by omega
      obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
      have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
      rw [this]; exact hreg j hj'

/-- `HCallN` から `callContract_sfact` の `hcal` を作る(停止の番地は `p.size`) -/
theorem hcal_of_hcallN (Φ : Nat → List (Option Int) → Option Int) (C : CCtx) (P2 : Array I2) (p : Array IC)
    (hcall : HCallN Φ C P2) (hCR : ∀ x, C.CR x → p.size < x) :
    ∀ (c : St) t f (vs : List (Option Int)), c.pc < p.size → P2[c.pc]? = some (.bl t) →
      (Int.ofNat c.pc + t).toNat = C.tgt f → vs.length = C.ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), c.r k = encode vs[k]) → C.Dom f vs →
      ∃ s'', Path P2 p.size (step2 (.bl t) c) s'' ∧ s''.pc = c.pc + 1 ∧ s''.r 0 = encode (Φ f vs) ∧ s''.m = c.m := by
  intro c t f vs hlt hbl hjt hlen hall hin hreg hD
  obtain ⟨s'', hpg, hpc, hr0, hm, _, _⟩ := hcall f vs (step2 (.bl t) c) (by show (Int.ofNat c.pc + t).toNat = _; exact hjt)
    hlen hall hin (by intro k hk; simpa [step2] using hreg k hk) hD p.size
    (by intro x hx; have := hCR _ hx; omega)
  refine ⟨s'', hpg.toPath, by rw [hpc]; rfl, hr0, by rw [hm]; simp [step2]⟩

/-- **本体の橋(自分を呼んでもよい呼び先)**: 呼び先の本体は尺度の下がる呼びしかしない(`hterm`)。 -/
theorem body_bridge_rec (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → SirZAsm.E) (ar tgt : Nat → Nat) (μ : Nat → List (Option Int) → Nat) (K : Nat)
    (h8 : ∀ id, ar id ≤ 8) (P2 : Array I2)
    (hΦeq : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      Φ f vs = sem2 Φ (envOf vs) (body f))
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f)
    (hterm : ∀ f (vs : List (Option Int)), vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      Term Φ (fun g ws => μ g ws < μ f vs) (envOf vs) (body f))
    (hP : ∀ f k x, (fcodeG (ar f) (fBody nov body ar tgt f))[k]? = some x → P2[tgt f + k]? = some x)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat)
    (e : SirZAsm.E) (hl : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base)
    (het : Term Φ (fun g ws => μ g ws < K) ρ e)
    (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hG : ∀ k x, (compileS2 nov base tgt 0 d e)[k]? = some x → P2[0 + k]? = some x)
    (hpsz : (compileS2 nov base tgt 0 d e).size = p.size)
    (hCR : ∀ f, p.size < tgt f)
    (hinj : ∀ f g, tgt f = tgt g → f = g)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id)
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < base, s0.m k = encode (ρ k))
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK (kapPhi Φ ar) P f g ∧ g.r 0 = encode (sem2 Φ ρ e) := by
  have hCRK : ∀ x, (CtxM nov body ar tgt μ K).CR x → p.size < x := by
    intro x ⟨g, h1, _⟩
    have := hCR g
    have h2 : (CtxM nov body ar tgt μ K).tgt g = tgt g := rfl
    omega
  have hcall := hcallN_meas nov Φ hΦ hnov body ar tgt μ P2 hΦeq hb hterm hP K
  have hok := compileS2_okN nov Φ hΦ hnov ρ hρ hvs base (CtxM nov body ar tgt μ K) P2 hcall e hl har hv 0 d
  have hG' : ∀ k x, (compileS2 nov base (CtxM nov body ar tgt μ K).tgt 0 d e)[k]? = some x → P2[0 + k]? = some x := hG
  have hpsz' : (compileS2 nov base (CtxM nov body ar tgt μ K).tgt 0 d e).size = p.size := hpsz
  obtain ⟨s', hpg, hpc, hr0, _, _⟩ := hok s0 (by rw [hs0]) hm hG' het 0 p.size p.size (Nat.le_refl _)
    (by rw [hpsz']; omega) (Or.inr (by rw [hpsz']; omega))
    (by
      intro c hc
      rcases hc with ⟨_, h2, _⟩ | h
      · omega
      · have := hCRK _ h; omega)
  rw [hpsz'] at hpc
  simp only [Nat.zero_add] at hpg hpc
  have hSF := sfact_of_pathG P2 (CtxM nov body ar tgt μ K) p.size s0 s' hpg hpc hCRK
  have hC := callContract_sfact Φ ar (CtxM nov body ar tgt μ K) (fun _ => rfl) P2 p s0 hSF
    (by
      intro j h id t hx ht
      exact hmap j id t (by rw [Array.getElem?_eq_getElem h]; rw [hx]) ht)
    hinj
    (hcal_of_hcallN Φ (CtxM nov body ar tgt μ K) P2 p hcall hCRK)
  exact real_call_body_returns_path (kapPhi Φ ar) ar h8 (kapPhi_argDepA _ _) P2 p hE hF s0 hC P hlab D hD hD0 hs0
    (encode (sem2 Φ ρ e)) s' ⟨hpg.toPath, hpc, hr0⟩ f hrel hf0

/-- 燃料つきの関数の表: `k` 段まで展開(燃料が尽きたら `none`) -/
def PhiF (body : Nat → SirZAsm.E) : Nat → Nat → List (Option Int) → Option Int
  | 0 => fun _ _ => none
  | k + 1 => fun f vs => sem2 (PhiF body k) (envOf vs) (body f)

/-- 尺度 `μ` で燃料を決めた関数の表 -/
def PhiM (body : Nat → SirZAsm.E) (μ : Nat → List (Option Int) → Nat) : Nat → List (Option Int) → Option Int :=
  fun f vs => PhiF body (μ f vs + 1) f vs

/-- 燃料 `j` の表が、尺度 `< j` の呼びで `PhiM` と一致するなら、止まる式の `sem2` も一致する -/
theorem sem2_phiF_congr_both (body : Nat → SirZAsm.E) (μ : Nat → List (Option Int) → Nat) (j m : Nat)
    (hA : ∀ g ws, μ g ws < j → PhiF body j g ws = PhiM body μ g ws) (hmj : m ≤ j) (ρ : Nat → Option Int) (e : SirZAsm.E) :
    (Term (PhiM body μ) (fun g ws => μ g ws < m) ρ e → sem2 (PhiF body j) ρ e = sem2 (PhiM body μ) ρ e) ∧
    (TermA (PhiM body μ) (fun g ws => μ g ws < m) ρ e → semArgs (PhiF body j) ρ e = semArgs (PhiM body μ) ρ e) := by
  induction e with
  | lit _ =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    intro _; rfl
  | var _ =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    intro _; rfl
  | op o l r ihl ihr =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ihl := ihl.1
    replace ihr := ihr.1
    intro h; simp only [sem2]; rw [ihl h.1, ihr h.2]
  | neg e ih =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ih := ih.1
    intro h; simp only [sem2]; rw [ih h]
  | cmp c l r ihl ihr =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ihl := ihl.1
    replace ihr := ihr.1
    intro h; simp only [sem2]; rw [ihl h.1, ihr h.2]
  | call1 f a ih =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ih := ih.1
    intro h
    simp only [sem2]
    rw [ih h.1]
    unfold callSem
    split
    · rename_i hall
      have hd := h.2 (by
        intro v hv; simp only [List.mem_singleton] at hv; subst hv
        have := List.all_eq_true.mp hall (sem2 (PhiM body μ) ρ a) (by simp)
        cases hx : sem2 (PhiM body μ) ρ a with
        | none => rw [hx] at this; simp at this
        | some z => exact ⟨z, rfl⟩)
      exact hA f _ (by have : μ f [sem2 (PhiM body μ) ρ a] < m := hd; omega)
    · rfl
  | call2 f a b iha ihb =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro h
    simp only [sem2]
    rw [iha h.1, ihb h.2.1]
    unfold callSem
    split
    · rename_i hall
      have hd := h.2.2 (by
        intro v hv
        have := List.all_eq_true.mp hall v hv
        cases hx : v with
        | none => rw [hx] at this; simp at this
        | some z => exact ⟨z, rfl⟩)
      exact hA f _ (by have : μ f [sem2 (PhiM body μ) ρ a, sem2 (PhiM body μ) ρ b] < m := hd; omega)
    · rfl
  | anil => exact ⟨fun h => by simp [Term] at h, fun _ => by simp [semArgs]⟩
  | acons x r ihx ihr =>
    refine ⟨fun h => by simp [Term] at h, fun h => ?_⟩
    simp only [semArgs]
    rw [ihx.1 h.1, ihr.2 h.2]
  | callN f args ih =>
    refine ⟨fun h => ?_, fun h => by simp [TermA] at h⟩
    obtain ⟨hAr, hD⟩ := h
    simp only [sem2]
    rw [ih.2 hAr]
    unfold callSem
    split
    · rename_i hall
      have hd := hD (by
        intro v hv
        have := List.all_eq_true.mp hall v hv
        cases hx : v with
        | none => rw [hx] at this; simp at this
        | some z => exact ⟨z, rfl⟩)
      exact hA f _ (by have : μ f (semArgs (PhiM body μ) ρ args) < m := hd; omega)
    · rfl

theorem sem2_phiF_congr (body : Nat → SirZAsm.E) (μ : Nat → List (Option Int) → Nat) (j m : Nat)
    (hA : ∀ g ws, μ g ws < j → PhiF body j g ws = PhiM body μ g ws) (hmj : m ≤ j) (ρ : Nat → Option Int) :
    ∀ e : SirZAsm.E, Term (PhiM body μ) (fun g ws => μ g ws < m) ρ e →
      sem2 (PhiF body j) ρ e = sem2 (PhiM body μ) ρ e :=
  fun e => (sem2_phiF_congr_both body μ j m hA hmj ρ e).1

/-- **関数の表の実在(再帰あり)**: 各関数の本体が尺度の下がる呼びしかしない(`hterm`)なら、
燃料でつくった `PhiM` は本体の意味の方程式を満たす。 -/
theorem phiM_eq (body : Nat → SirZAsm.E) (μ : Nat → List (Option Int) → Nat)
    (hterm : ∀ f vs, Term (PhiM body μ) (fun g ws => μ g ws < μ f vs) (envOf vs) (body f)) :
    ∀ f vs, PhiM body μ f vs = sem2 (PhiM body μ) (envOf vs) (body f) := by
  have hA : ∀ k, ∀ g ws, μ g ws < k → PhiF body k g ws = PhiM body μ g ws := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro g ws hg
      cases k with
      | zero => omega
      | succ k =>
        have h1 : PhiM body μ g ws = sem2 (PhiF body (μ g ws)) (envOf ws) (body g) := rfl
        have h2 : PhiF body (k + 1) g ws = sem2 (PhiF body k) (envOf ws) (body g) := rfl
        rw [h2, h1]
        have e1 := sem2_phiF_congr body μ k (μ g ws) (ih k (by omega)) (by omega) (envOf ws) (body g) (hterm g ws)
        have e2 := sem2_phiF_congr body μ (μ g ws) (μ g ws) (ih (μ g ws) (by omega)) (Nat.le_refl _) (envOf ws) (body g) (hterm g ws)
        rw [e1, e2]
  intro f vs
  have h1 : PhiM body μ f vs = sem2 (PhiF body (μ f vs)) (envOf vs) (body f) := rfl
  rw [h1]
  exact sem2_phiF_congr body μ (μ f vs) (μ f vs) (hA _) (Nat.le_refl _) (envOf vs) (body f) (hterm f vs)

theorem PhiF_inR (body : Nat → SirZAsm.E) (hl : ∀ f, (body f).lits2) :
    ∀ k f vs, (∀ v ∈ vs, InR v) → InR (PhiF body k f vs) := by
  intro k
  induction k with
  | zero => intro f vs _; intro z hz; simp [PhiF] at hz
  | succ k ih =>
    intro f vs hvs
    exact sem2_inR _ ih _ (envOf_inR_gen vs hvs) _ (hl f)

theorem PhiM_inR (body : Nat → SirZAsm.E) (μ : Nat → List (Option Int) → Nat) (hl : ∀ f, (body f).lits2) :
    ∀ f vs, (∀ v ∈ vs, InR v) → InR (PhiM body μ f vs) :=
  fun f vs h => PhiF_inR body hl _ f vs h

/-- **閉じた形(再帰あり)**: 関数の表は `PhiM body μ`。`hΦ`・`hΦeq` は要らない。 -/
theorem body_bridge_rec_closed (nov : AOp → SirZAsm.E → SirZAsm.E → Bool)     (body : Nat → SirZAsm.E) (ar tgt : Nat → Nat) (μ : Nat → List (Option Int) → Nat) (K : Nat)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 (PhiM body μ) ρ l = some a → sem2 (PhiM body μ) ρ r = some b → ∃ z, arithInt o a b = some z)
    (h8 : ∀ id, ar id ≤ 8) (P2 : Array I2)
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f)
    (hterm : ∀ f vs, Term (PhiM body μ) (fun g ws => μ g ws < μ f vs) (envOf vs) (body f))
    (hP : ∀ f k x, (fcodeG (ar f) (fBody nov body ar tgt f))[k]? = some x → P2[tgt f + k]? = some x)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat)
    (e : SirZAsm.E) (hl : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base)
    (het : Term (PhiM body μ) (fun g ws => μ g ws < K) ρ e)
    (p : Array IC) (hE : Embed P2 p) (hF : Fwd p)
    (hG : ∀ k x, (compileS2 nov base tgt 0 d e)[k]? = some x → P2[0 + k]? = some x)
    (hpsz : (compileS2 nov base tgt 0 d e).size = p.size)
    (hCR : ∀ f, p.size < tgt f)
    (hinj : ∀ f g, tgt f = tgt g → f = g)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id)
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < base, s0.m k = encode (ρ k))
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK (kapPhi (PhiM body μ) ar) P f g ∧ g.r 0 = encode (sem2 (PhiM body μ) ρ e) := by
  refine body_bridge_rec nov (PhiM body μ) (fun f vs h => PhiM_inR body μ (fun f => (hb f).1) f vs h) hnov body ar tgt μ K h8 P2
    (fun f vs _ _ _ => phiM_eq body μ hterm f vs) hb (fun f vs _ _ _ => hterm f vs) hP ρ hρ hvs base d e hl har hv het p hE hF hG hpsz hCR hinj hmap s0 hs0 hm P hlab D hD hD0 f hrel hf0

end SirZBody
