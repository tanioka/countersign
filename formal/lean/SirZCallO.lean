import SirZCallN
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 不変条件つきの最初に着く道 `PathG`(呼びの位置の引数を走りの途中の状態すべてに持たせる)

`PathG P n G s t`: `s` から `t` への、`n` 番地を踏まない道で、`t` の手前の状態はすべて `G` を満たす。
`G` に「呼び(`bl`)の位置なら、引数レジスタは符号化された値」を入れて `compileS2_ok` の帰納法を通すと、
到達可能な呼びの位置の状態すべてで引数が正しいことが、後戻りしないことの議論なしに出る。
-/
namespace SirZBody

inductive PathG (P : Array I2) (n : Nat) (G : St → Prop) : St → St → Prop
  | here (s) : PathG P n G s s
  | go (s t) (hn : s.pc ≠ n) (hlt : s.pc < P.size) (hg : G s) :
      PathG P n G (step2 P[s.pc] s) t → PathG P n G s t

theorem PathG.trans {P : Array I2} {n : Nat} {G : St → Prop} {s u t : St} (h1 : PathG P n G s u) (hu : u.pc ≠ n)
    (h2 : PathG P n G u t) : PathG P n G s t := by
  induction h1 with
  | here _ => exact h2
  | go s v hn hlt hg _ ih => exact PathG.go s t hn hlt hg (ih hu h2)

theorem PathG.mono {P : Array I2} {n : Nat} {G G' : St → Prop} (hGG : ∀ c, G c → G' c) {s t : St}
    (h : PathG P n G s t) : PathG P n G' s t := by
  induction h with
  | here s => exact PathG.here s
  | go s t hn hlt hg _ ih => exact PathG.go s t hn hlt (hGG s hg) ih

theorem PathG.toPath {P : Array I2} {n : Nat} {G : St → Prop} {s t : St} (h : PathG P n G s t) : Path P n s t := by
  induction h with
  | here s => exact Path.here s
  | go s t hn hlt _ _ ih => exact Path.go s t hn hlt ih

/-- 1 つの命令の 1 歩 -/
theorem PathG.go' {P : Array I2} {n : Nat} {G : St → Prop} {s t : St} (i : I2) (k : Nat) (hk : s.pc = k)
    (h : P[k]? = some i) (hn : k ≠ n) (hg : G s) (h2 : PathG P n G (step2 i s) t) : PathG P n G s t := by
  have hlt : k < P.size := by
    cases Nat.lt_or_ge k P.size with
    | inl h => exact h
    | inr h' => simp [Array.getElem?_eq_none h'] at h
  subst hk
  have hi : P[s.pc] = i := by simpa [Array.getElem?_eq_getElem hlt] using h
  exact PathG.go s t hn hlt hg (by rw [hi]; exact h2)

/-- 範囲 `[lo, hi)` の走り(`RunIn`)は、その範囲の外の `n` と、範囲の状態で成り立つ `G` について `PathG` -/
theorem RunIn.toPathG {P : Array I2} {lo hi n : Nat} {G : St → Prop} (hn : n < lo ∨ hi ≤ n)
    (hG : ∀ c : St, lo ≤ c.pc → c.pc < hi → G c) {s t : St} (h : RunIn P lo hi s t) : PathG P n G s t := by
  induction h with
  | refl s => exact PathG.here s
  | step s t h1 h2 hlt _ ih => exact PathG.go s t (by omega) hlt (hG s h1 h2) ih

/-- `PathG` の道の上の状態(`Path` の接頭辞)は、終点か `G` を満たす(終点は `n` に着く) -/
theorem PathG.mem_prefix {P : Array I2} {n : Nat} {G : St → Prop} {s t : St} (h : PathG P n G s t) (ht : t.pc = n) :
    ∀ c, Path P n s c → c = t ∨ G c := by
  induction h with
  | here s =>
    intro c hc
    cases hc with
    | here => exact Or.inl rfl
    | go _ _ hn _ _ => exact absurd ht hn
  | go s t hn hlt hg _ ih =>
    intro c hc
    cases hc with
    | here => exact Or.inr hg
    | go _ _ _ _ hc' => exact ih ht c hc'


/-- 呼びの文脈: 関数の位置 `tgt`、引数の数 `ar`、定義域 `Dom`、呼び先の走りの番地の範囲 `CR` -/
structure CCtx where
  tgt : Nat → Nat
  ar : Nat → Nat
  Dom : Nat → List (Option Int) → Prop
  CR : Nat → Prop

/-- 呼び(`bl`)の位置の状態では、引数レジスタが引数の値(すべて整数)の符号化で、定義域に入っている -/
def SFact (P : Array I2) (C : CCtx) (c : St) : Prop :=
  ∀ t, P[c.pc]? = some (I2.bl t) → ∃ f vs, (Int.ofNat c.pc + t).toNat = C.tgt f ∧ vs.length = C.ar f ∧
    (∀ v ∈ vs, ∃ z, v = some z) ∧ (∀ v ∈ vs, InR v) ∧ (∀ k (h : k < vs.length), c.r k = encode vs[k]) ∧ C.Dom f vs

/-- 式のコードの範囲 `[a, e)` の状態(呼びの位置なら `SFact`)、または呼び先の走りの範囲の状態 -/
def GN (P : Array I2) (C : CCtx) (a e : Nat) (c : St) : Prop :=
  (a ≤ c.pc ∧ c.pc < e ∧ SFact P C c) ∨ C.CR c.pc

theorem SFact_of_base {P : Array I2} {C : CCtx} {c : St} {i : I} (h : P[c.pc]? = some (I2.base i)) : SFact P C c := by
  intro t ht; rw [h] at ht; cases ht

/-- 呼びのない命令列 `q` の走りは、`[b, b+|q|)` の範囲の `PathG`(`GN a e`、`a ≤ b`、`b + |q| ≤ e`)。`n` は範囲の外 -/
theorem embed_atG {q : Array I} {s c : St} (h : Steps q { s with pc := 0 } c) (P : Array I2) (C : CCtx) (b : Nat)
    (hs : s.pc = b) (hP : ∀ k x, (q.map I2.base)[k]? = some x → P[b + k]? = some x)
    (a e n : Nat) (hab : a ≤ b) (hbe : b + q.size ≤ e) (hn : n < b ∨ b + q.size ≤ n) :
    PathG P n (GN P C a e) s { c with pc := c.pc + b } := by
  have hP' : ∀ i (hi : i < q.size), ∃ h : b + i < P.size, P[b + i] = I2.base q[i] := by
    apply emb_hP
    intro i hi
    exact hP i _ (by simp [hi])
  have := RunIn.embed h P b hP'
  have e0 : ({ { s with pc := 0 } with pc := ({ s with pc := 0 } : St).pc + b } : St) = s := by
    cases s; simp_all
  rw [e0] at this
  refine this.toPathG hn ?_
  intro c hc1 hc2
  left
  refine ⟨by omega, by omega, SFact_of_base (i := q[c.pc - b]'(by omega)) ?_⟩
  obtain ⟨hlt, hget⟩ := hP' (c.pc - b) (by omega)
  have hk : b + (c.pc - b) = c.pc := by omega
  have h2 : P[b + (c.pc - b)]? = some (I2.base q[c.pc - b]) := by
    rw [Array.getElem?_eq_getElem hlt, hget]
  rw [hk] at h2
  exact h2


theorem GN_mono {P : Array I2} {C : CCtx} {a a' e e' : Nat} (ha : a' ≤ a) (he : e ≤ e') {c : St} (h : GN P C a e c) :
    GN P C a' e' c := by
  rcases h with ⟨h1, h2, h3⟩ | h
  · exact Or.inl ⟨by omega, by omega, h3⟩
  · exact Or.inr h

theorem GN_ne {P : Array I2} {C : CCtx} {a e : Nat} (hcr : ∀ x, C.CR x → x ≠ e) {c : St} (h : GN P C a e c) : c.pc ≠ e := by
  rcases h with ⟨h1, h2, h3⟩ | h
  · omega
  · exact hcr _ h

/-- `n` を替える: 道の上の状態がどれも `n'` にいないなら、`n'` を踏まない道 -/
theorem PathG.lift {P : Array I2} {n n' : Nat} {G : St → Prop} (hne : ∀ c, G c → c.pc ≠ n') {s t : St}
    (h : PathG P n G s t) : PathG P n' G s t := by
  induction h with
  | here s => exact PathG.here s
  | go s t hn hlt hg _ ih => exact PathG.go s t (hne s hg) hlt hg ih

/-- 式の走りの結論(`CompOk` の結論に `PathG` を足したもの)。出口 `a + |code|` に最初に着く -/
def CompOkG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (e : SirZAsm.E) (a d : Nat) : Prop :=
  ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
    (∀ k x, (compileS2 nov base C.tgt a d e)[k]? = some x → P[a + k]? = some x) → Term Φ C.Dom ρ e →
    (∀ x, C.CR x → ¬ (a ≤ x ∧ x ≤ a + (compileS2 nov base C.tgt a d e).size)) →
    ∃ s', PathG P (a + (compileS2 nov base C.tgt a d e).size) (GN P C a (a + (compileS2 nov base C.tgt a d e).size)) s s' ∧
      s'.pc = a + (compileS2 nov base C.tgt a d e).size ∧
      s'.r 0 = encode (sem2 Φ ρ e) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk

theorem lit_G (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (n : Int) (hl : (SirZAsm.E.lit n).lits2) (a d : Nat) :
    CompOkG nov Φ ρ base C P (.lit n) a d := by
  intro s hs hm hG _ _
  have hl' : -M ≤ n ∧ n ≤ M := hl
  have hc : clamp n = some n := by simp [clamp, hl']
  have hg : P[a]? = some (I2.base (I.movi 0 n)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
  refine ⟨step (I.movi 0 n) s, ?_, ?_, ?_, ?_, ?_⟩
  · refine PathG.go' (I2.base (I.movi 0 n)) a hs hg (by simp [compileS2]) ?_ (PathG.here _)
    left
    exact ⟨by omega, by simp [compileS2, hs], SFact_of_base (c := s) (by rw [hs]; exact hg)⟩
  · simp [step, St.set, hs, compileS2]
  · simp [step, St.set, sem2, hc, encode]
  · intro j _; simp [step, St.set]
  · simp [step, St.set]


theorem op2_simple_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (C : CCtx) (P : Array I2) (o : AOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hv : r.maxVar ≤ base) (hsr : simpleR r = true) (ih : CompOkG nov Φ ρ base C P l a d) :
    CompOkG nov Φ ρ base C P (.op o l r) a d := by
  intro s hs hm hG hTm hcr
  have hc : compileS2 nov base C.tgt a d (.op o l r) = compileS2 nov base C.tgt a d l ++
      (#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base := by
    simp [compileS2, hsr]
  rw [hc] at hG hcr ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTm.1
    (fun x hx => by have := hcr x hx; simp only [Array.size_append] at this; omega)
  have hrl := simpleR_lits r hsr hr
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  obtain ⟨s2, h2, q2, r2, m2⟩ := opTailS_ok ρ hρ base o (mb nov l) (mb nov r) r (sem2 Φ ρ l) hsr hrl hv
    { s1 with pc := 0 } rfl (by intro k hk; show s1.m k = _; rw [m1 k (by omega)]; exact hm k hk) r1 hin
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs l hl hf)
    (fun hf => by
      obtain ⟨z, hz⟩ := mb_sound2 nov Φ hΦ hnov ρ hρ hvs r hr hf
      exact ⟨z, by rw [← sem2_lits Φ ρ r hrl]; exact hz⟩)
  have hsizeT : 0 < ((#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r))).size := by
    simp only [Array.size_append, Array.size_singleton]; omega
  have hcr' : ∀ x, C.CR x → x ≠ a + (compileS2 nov base C.tgt a d l ++
      (#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base).size :=
    fun x hx => by have := hcr x hx; omega
  have hls := Steps.ls_eq h2
  have hq2 := q2
  generalize (#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)) = T at *
  simp only [Array.size_append, Array.size_map] at hcr' hcr ⊢
  have h6 := embed_atG h2 P C (a + (compileS2 nov base C.tgt a d l).size) p1 (by simpa using place_right hG) a
    (a + ((compileS2 nov base C.tgt a d l).size + T.size))
    (a + ((compileS2 nov base C.tgt a d l).size + T.size))
    (by omega) (by omega) (Or.inr (by omega))
  have h1' : PathG P (a + ((compileS2 nov base C.tgt a d l).size + T.size))
      (GN P C a (a + ((compileS2 nov base C.tgt a d l).size + T.size))) s s1 :=
    (h1.mono (fun c hc => GN_mono (Nat.le_refl _) (by omega) hc)).lift
      (fun c hc => GN_ne (fun x hx => hcr' x hx) hc)
  refine ⟨_, h1'.trans (by omega) h6, ?_, ?_, ?_, ?_⟩
  · have := hq2; simp only [Array.size_append, Array.size_map] at this ⊢; omega
  · simp only []; rw [r2]; show _ = encode (arith o (sem2 Φ ρ l) (sem2 Φ ρ r)); rw [sem2_lits Φ ρ r hrl]
  · intro j hj; simp only []; rw [m2]; exact m1 j hj
  · simp only []; rw [hls.2]; exact k1


theorem op2_gen_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (C : CCtx) (P : Array I2) (o : AOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hsr : simpleR r = false)
    (ihl : CompOkG nov Φ ρ base C P l a d)
    (ihr : ∀ a', CompOkG nov Φ ρ base C P r a' (d + 1)) :
    CompOkG nov Φ ρ base C P (.op o l r) a d := by
  intro s hs hm hG hTm hcr
  have hc : compileS2 nov base C.tgt a d (.op o l r) = compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))]
      ++ compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r
      ++ (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base := by
    simp [compileS2, hsr]
  rw [hc] at hG hcr ⊢
  have hG1 := place_left hG
  have hG2 := place_left hG1
  have hGl := place_left hG2
  have hTsz : 0 < (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).size := by
    have h2 : (#[I.mov 10 0, I.ldr 9 (base + d)] : Array I).size = 2 := rfl
    simp only [Array.size_append]; omega
  have hNsz : (compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))]
      ++ compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r
      ++ (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base).size
      = (compileS2 nov base C.tgt a d l).size + 1 + (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size
        + (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).size := by
    simp only [Array.size_append, Array.size_map, Array.size_singleton]
  rw [hNsz] at hcr ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ihl s hs hm hGl hTm.1
    (fun x hx => by have := hcr x hx; omega)
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  have hin' : InR (sem2 Φ ρ r) := sem2_inR Φ hΦ ρ hρ r hr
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
    (fun x hx => by have := hcr x hx; omega)
  obtain ⟨s4, h4, q4, r4, m4⟩ := opTailN_ok ρ o (mb nov l) (mb nov r) r (base + d) (sem2 Φ ρ l) (sem2 Φ ρ r)
    { s3 with pc := 0 } rfl r3 (by
      have a1 : s3.m (base + d) = s2.m (base + d) := m3 (base + d) (by omega)
      show s3.m (base + d) = _
      rw [a1, s2m, if_pos rfl, r1]) hin hin'
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs l hl hf)
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs r hr hf)
    (fun hf => by have := nzlit_simple r hf; rw [hsr] at this; cases this)
  have hls := Steps.ls_eq h4
  have hq4 := q4
  generalize (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)) = T at *
  have h6 := embed_atG h4 P C (a + (compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size)
    p3 (by simpa [Nat.add_assoc] using place_right hG) a
    (a + ((compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size + T.size))
    (a + ((compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size + T.size))
    (by omega) (by omega) (Or.inr (by omega))
  have hcrN : ∀ x, C.CR x → x ≠ a + ((compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size + T.size) :=
    fun x hx => by have := hcr x hx; omega
  have hlift : ∀ {a' e' : Nat} {s0 t0 : St}, a ≤ a' → e' ≤ a + ((compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size + T.size) →
      PathG P e' (GN P C a' e') s0 t0 → PathG P (a + ((compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size + T.size))
      (GN P C a (a + ((compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size + T.size))) s0 t0 := by
    intro a' e' s0 t0 ha he h
    exact (h.mono (fun c hc => GN_mono ha he hc)).lift (fun c hc => GN_ne (fun x hx => hcrN x hx) hc)
  have h1' := hlift (a' := a) (e' := a + (compileS2 nov base C.tgt a d l).size) (Nat.le_refl _) (by omega) h1
  have h3' := hlift (a' := a + (compileS2 nov base C.tgt a d l).size + 1)
    (e' := a + (compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size) (by omega) (by omega) h3
  have hstr : PathG P (a + ((compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size + T.size))
      (GN P C a (a + ((compileS2 nov base C.tgt a d l).size + 1 +
      (compileS2 nov base C.tgt (a + (compileS2 nov base C.tgt a d l).size + 1) (d + 1) r).size + T.size))) s1 s2 := by
    rw [hs2]
    exact PathG.go' (I2.base (I.str 0 (base + d))) (a + (compileS2 nov base C.tgt a d l).size) p1 hgs (by omega)
      (Or.inl ⟨by omega, by omega, SFact_of_base (c := s1) (by rw [p1]; exact hgs)⟩) (PathG.here _)
  refine ⟨_, h1'.trans (by omega) (hstr.trans (by omega) (h3'.trans (by omega) h6)), ?_, ?_, ?_, ?_⟩
  · dsimp only; have := hq4; omega
  · simp only []; rw [r4]; rfl
  · intro j hj; simp only []; rw [m4]
    show s3.m j = _
    rw [m3 j (by omega), s2m, if_neg (by omega)]; exact m1 j hj
  · simp only []; rw [hls.2]; show s3.stk = _; rw [k3]; rw [hs2, s2ls.2]; exact k1


theorem neg2_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (C : CCtx) (P : Array I2) (e : SirZAsm.E) (a d : Nat) (he : e.lits2) (hne : ∀ n, e ≠ .lit n)
    (ih : CompOkG nov Φ ρ base C P e a d) : CompOkG nov Φ ρ base C P (.neg e) a d := by
  intro s hs hm hG hTm hcr
  rw [compileS2_neg nov base C.tgt a d e hne] at hG hcr ⊢
  have hsz : 0 < ((negTail (mb nov e)).map I2.base).size := by
    simp only [Array.size_map]; cases mb nov e <;> simp [negTail]
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTm
    (fun x hx => by have := hcr x hx; simp only [Array.size_append] at this; omega)
  have hin : InR (sem2 Φ ρ e) := sem2_inR Φ hΦ ρ hρ e he
  have hT := negTail_ok (mb nov e) { s1 with pc := 0 } rfl (sem2 Φ ρ e) hin r1
    (fun hf => mb_sound2 nov Φ hΦ hnov ρ hρ hvs e he hf)
  have h5 : Steps (negTail (mb nov e)) { s1 with pc := 0 } (run (negTail (mb nov e)) 10 { s1 with pc := 0 }) :=
    run_steps _ _ _
  have hb := place_right hG
  have hls := Steps.ls_eq h5
  have hTpc := hT.2.1
  simp only [Array.size_append] at hcr ⊢
  have h6 := embed_atG h5 P C (a + (compileS2 nov base C.tgt a d e).size) p1 (by simpa using hb) a
    (a + ((compileS2 nov base C.tgt a d e).size + ((negTail (mb nov e)).map I2.base).size))
    (a + ((compileS2 nov base C.tgt a d e).size + ((negTail (mb nov e)).map I2.base).size))
    (by omega) (by simp only [Array.size_map]; omega) (Or.inr (by simp only [Array.size_map]; omega))
  have h1' : PathG P (a + ((compileS2 nov base C.tgt a d e).size + ((negTail (mb nov e)).map I2.base).size))
      (GN P C a (a + ((compileS2 nov base C.tgt a d e).size + ((negTail (mb nov e)).map I2.base).size))) s s1 :=
    (h1.mono (fun c hc => GN_mono (Nat.le_refl _) (by omega) hc)).lift
      (fun c hc => GN_ne (fun x hx => by have := hcr x hx; omega) hc)
  refine ⟨_, h1'.trans (by omega) h6, ?_, ?_, ?_, ?_⟩
  · simp only [Array.size_map] at hTpc ⊢; omega
  · simp only []; rw [hT.1]; simp [sem2]
  · intro j hj; simp only []; rw [hT.2.2]; exact m1 j hj
  · simp only []; rw [hls.2]; exact k1

/-- 項の用意の `PathG` 版。`GN a0 N` は親の範囲、`n` は出口(範囲の外) -/
theorem prep2_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (ρ : Nat → Option Int) (base : Nat) (C : CCtx) (P : Array I2) (e : SirZAsm.E) (a' dd : Nat)
    (ih : CompOkG nov Φ ρ base C P e a' dd)
    (PE : Array I2) (hPE : PE = if simpleR e = true then #[] else compileS2 nov base C.tgt a' dd e ++ #[I2.base (I.str 0 (base + dd))])
    (a0 N n : Nat) (ha0 : a0 ≤ a') (hN : a' + PE.size ≤ N) (hn : n < a' ∨ a' + PE.size ≤ n)
    (hne : ∀ c, GN P C a0 N c → c.pc ≠ n)
    (s : St) (hs : s.pc = a') (hm : ∀ k < base, s.m k = encode (ρ k))
    (hG : ∀ k x, PE[k]? = some x → P[a' + k]? = some x) (hTe : Term Φ C.Dom ρ e)
    (hcr : ∀ x, C.CR x → ¬ (a' ≤ x ∧ x ≤ a' + PE.size)) :
    ∃ s', PathG P n (GN P C a0 N) s s' ∧ s'.pc = a' + PE.size ∧ (∀ j < base + dd, s'.m j = s.m j) ∧
      (simpleR e = false → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧ s'.stk = s.stk := by
  by_cases hsim : simpleR e = true
  · rw [hPE, if_pos hsim]
    refine ⟨s, PathG.here _, ?_, ?_, ?_, rfl⟩
    · simp [hs]
    · intro _ _; rfl
    · intro hf; rw [hsim] at hf; cases hf
  · have hsim' : simpleR e = false := by simpa using hsim
    rw [hPE, if_neg hsim] at hG hcr hN hn ⊢
    simp only [Array.size_append, Array.size_singleton] at hcr hN hn ⊢
    obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTe
      (fun x hx => by have := hcr x hx; omega)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + dd)) s1 := ⟨_, rfl⟩
    have hget : P[a' + (compileS2 nov base C.tgt a' dd e).size]? = some (I2.base (I.str 0 (base + dd))) := by
      simpa using place_right hG 0 _ (by simp)
    have h1' : PathG P n (GN P C a0 N) s s1 :=
      (h1.mono (fun c hc => GN_mono (by omega) (by omega) hc)).lift (fun c hc => hne c hc)
    have hstr : PathG P n (GN P C a0 N) s1 s2 := by
      rw [hs2]
      refine PathG.go' (I2.base (I.str 0 (base + dd))) (a' + (compileS2 nov base C.tgt a' dd e).size) p1 hget
        (by omega) (Or.inl ⟨by omega, by omega, SFact_of_base (by rw [p1]; exact hget)⟩) ?_
      exact PathG.here _
    have s2m : ∀ j, s2.m j = if j = base + dd then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
    refine ⟨s2, h1'.trans (by omega) hstr, ?_, ?_, ?_, ?_⟩
    · simp [hs2, step, p1]; omega
    · intro j hj; rw [s2m, if_neg (by omega)]; exact m1 j hj
    · intro _; rw [s2m, if_pos rfl, r1]
    · rw [hs2, (step_ls _ _).2]; exact k1

theorem cmp2_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (C : CCtx) (P : Array I2) (c : CmpOp) (l r : SirZAsm.E) (a d : Nat) (hl : l.lits2) (hr : r.lits2)
    (hvl : l.maxVar ≤ base) (hvr : r.maxVar ≤ base)
    (ihl : ∀ a d, CompOkG nov Φ ρ base C P l a d) (ihr : ∀ a d, CompOkG nov Φ ρ base C P r a d) :
    CompOkG nov Φ ρ base C P (.cmp c l r) a d := by
  intro s hs hm hG hTm hcr
  let d1 := if simpleR l = true then d else d + 1
  have hc : compileS2 nov base C.tgt a d (.cmp c l r) =
      (if simpleR l = true then #[] else compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))])
      ++ (if simpleR r = true then #[] else compileS2 nov base C.tgt
          (a + (if simpleR l = true then #[] else compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))]).size) d1 r
          ++ #[I2.base (I.str 0 (base + d1))])
      ++ (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)]
        ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d))).map I2.base := by
    simp [compileS2, d1]
  rw [hc] at hG hcr ⊢
  have hPLd : ∃ PL, PL = (if simpleR l = true then #[] else compileS2 nov base C.tgt a d l ++ #[I2.base (I.str 0 (base + d))]) := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ := hPLd
  rw [← hPL] at hG hcr ⊢
  have hPRd : ∃ PR, PR = (if simpleR r = true then #[] else compileS2 nov base C.tgt (a + PL.size) d1 r ++ #[I2.base (I.str 0 (base + d1))]) := ⟨_, rfl⟩
  obtain ⟨PR, hPR⟩ := hPRd
  rw [← hPR] at hG hcr ⊢
  have hG1 := place_left hG
  have hGL := place_left hG1
  have hGR := place_right hG1
  have hGT := place_right hG
  simp only [Array.size_append] at hcr ⊢
  generalize hTT : (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)]
        ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d))) = T at *
  have hTsz : 0 < T.size := by
    have h2 : (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)] : Array I).size = 2 := rfl
    rw [← hTT]; simp only [Array.size_append]; omega
  simp only [Array.size_map] at hcr ⊢
  have hcrN : ∀ x, C.CR x → x ≠ a + (PL.size + PR.size + T.size) := fun x hx => by
    have := hcr x hx; omega
  obtain ⟨sA, hA, pA, mA, eA, kA⟩ := prep2_okG nov Φ ρ base C P l a d (ihl a d) PL hPL a (a + (PL.size + PR.size + T.size))
    (a + (PL.size + PR.size + T.size)) (Nat.le_refl _) (by omega) (Or.inr (by omega))
    (fun c hc => GN_ne hcrN hc) s hs hm hGL hTm.1
    (fun x hx => by have := hcr x hx; omega)
  obtain ⟨sB, hB, pB, mB, eB, kB⟩ := prep2_okG nov Φ ρ base C P r (a + PL.size) d1 (ihr _ d1) PR hPR a (a + (PL.size + PR.size + T.size))
    (a + (PL.size + PR.size + T.size)) (by omega) (by omega) (Or.inr (by omega))
    (fun c hc => GN_ne hcrN hc) sA
    pA (by intro k hk; rw [mA k (by omega)]; exact hm k hk) hGR hTm.2
    (fun x hx => by have := hcr x hx; omega)
  have hin : InR (sem2 Φ ρ l) := sem2_inR Φ hΦ ρ hρ l hl
  have hin' : InR (sem2 Φ ρ r) := sem2_inR Φ hΦ ρ hρ r hr
  have hdd : ∀ j < base + d, True := fun _ _ => trivial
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
  rw [hTT] at hC
  have hC' := hC
  have hqC := qC
  rw [hTT] at hqC
  have h6 := embed_atG hC P C (a + (PL.size + PR.size)) (by rw [pB]; omega) (by simpa [Nat.add_assoc] using hGT) a
    (a + (PL.size + PR.size + T.size)) (a + (PL.size + PR.size + T.size))
    (by omega) (by omega) (Or.inr (by omega))
  have hA' := hA
  have hB' := hB
  refine ⟨_, ((hA'.trans (by omega) hB').trans (by omega) h6), ?_, ?_, ?_, ?_⟩
  · show sC.pc + _ = _; omega
  · simp only []; rw [rC]; rfl
  · intro j hj; simp only []; rw [mC]
    show sB.m j = _
    rw [mB j (by (show j < base + d1; omega)), mA j hj]
  · have hls := Steps.ls_eq hC
    simp only []; rw [hls.2]; show sB.stk = _; rw [kB, kA]

/-- 呼びの先の走りの前提(`PathG` 版): 走りの途中の状態はすべて `CR` の番地にいる -/
def HCallG (Φ : Nat → List (Option Int) → Option Int) (C : CCtx) (P : Array I2) : Prop :=
  ∀ f (vs : List (Option Int)) (s : St), s.pc = C.tgt f → ¬ C.CR s.lr → vs.length = C.ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
    (∀ k (h : k < vs.length), s.r k = encode vs[k]) → C.Dom f vs →
    ∃ s', PathG P s.lr (fun c => C.CR c.pc) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk

theorem callEnd_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallG Φ C P)
    (as : List SirZAsm.E) (hl : ∀ a ∈ as, a.lits2) (d f a' : Nat) (har : C.ar f = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → C.Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTail nov base C.tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (a0 N n : Nat) (ha0 : a0 ≤ a') (hN : a' + (siteTail nov base C.tgt a' d f as).size ≤ N)
    (hn : n < a' ∨ a' + (siteTail nov base C.tgt a' d f as).size ≤ n)
    (hne : ∀ c, GN P C a0 N c → c.pc ≠ n)
    (hcrS : ∀ x, C.CR x → ¬ (a' ≤ x ∧ x ≤ a' + (siteTail nov base C.tgt a' d f as).size))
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
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hcall f (as.map (sem2 Φ ρ)) u1 u1pc (by rw [u1lr]; intro hx; have := hcrS _ hx; rw [hsz] at this; omega) (by simp [har]) hallsome (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact sem2_inR Φ hΦ ρ hρ a (hl a ha)) hargs (hD hall)
    have g2' : PathG P n (GN P C a0 N) u1 u2 :=
      (g2.mono (fun c hc => Or.inr hc)).lift (fun c hc => hne c hc)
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

theorem argPh_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (ρ : Nat → Option Int) (base : Nat) (C : CCtx) (P : Array I2) (e : SirZAsm.E) (a dd : Nat)
    (ih : CompOkG nov Φ ρ base C P e a dd) (a0 N n : Nat) (ha0 : a0 ≤ a)
    (hN : a + (argCode nov base C.tgt a dd e).size ≤ N) (hn : n < a ∨ a + (argCode nov base C.tgt a dd e).size ≤ n)
    (hne : ∀ c, GN P C a0 N c → c.pc ≠ n) :
    ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argCode nov base C.tgt a dd e)[k]? = some x → P[a + k]? = some x) → Term Φ C.Dom ρ e →
      (∀ x, C.CR x → ¬ (a ≤ x ∧ x ≤ a + (argCode nov base C.tgt a dd e).size)) →
      ∃ s', PathG P n (GN P C a0 N) s s' ∧ s'.pc = a + (argCode nov base C.tgt a dd e).size ∧
        (lateN e = none → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧
        (∀ j < base + dd, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hm hG hT hcr
  by_cases hl : (lateN e).isSome = true
  · refine ⟨s, PathG.here _, by simp [argCode, hl, hs], ?_, fun _ _ => rfl, rfl⟩
    intro hn; simp [hn] at hl
  · have hn' : lateN e = none := by simpa using hl
    have hc : argCode nov base C.tgt a dd e = compileS2 nov base C.tgt a dd e ++ #[I2.base (I.str 0 (base + dd))] := by
      simp [argCode, hl]
    rw [hc] at hG hcr hN hn ⊢
    simp only [Array.size_append, Array.size_singleton] at hcr hN hn ⊢
    have hG1 := place_left hG
    obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm hG1 hT (fun x hx => by have := hcr x hx; omega)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + dd)) s1 := ⟨_, rfl⟩
    have hget : P[a + (compileS2 nov base C.tgt a dd e).size]? = some (I2.base (I.str 0 (base + dd))) := by
      simpa using place_right hG 0 _ (by simp)
    have h1' : PathG P n (GN P C a0 N) s s1 :=
      (h1.mono (fun c hc => GN_mono (by omega) (by omega) hc)).lift (fun c hc => hne c hc)
    have hstr : PathG P n (GN P C a0 N) s1 s2 := by
      rw [hs2]
      refine PathG.go' (I2.base (I.str 0 (base + dd))) (a + (compileS2 nov base C.tgt a dd e).size) p1 hget
        (by omega) (Or.inl ⟨by omega, by omega, SFact_of_base (by rw [p1]; exact hget)⟩) ?_
      exact PathG.here _
    have s2m : ∀ j, s2.m j = if j = base + dd then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
    refine ⟨s2, h1'.trans (by omega) hstr, by simp [hs2, step, p1]; omega, ?_, ?_, ?_⟩
    · intro _; rw [s2m, if_pos rfl, r1]
    · intro j hj; rw [s2m, if_neg (by omega)]; exact m1 j hj
    · rw [hs2, (step_ls _ _).2]; exact k1

theorem call1_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallG Φ C P)
    (f : Nat) (x : SirZAsm.E) (a d : Nat) (har : C.ar f = 1) (hx : x.lits2) (ih : CompOkG nov Φ ρ base C P x a d) :
    CompOkG nov Φ ρ base C P (.call1 f x) a d := by
  intro s hs hm hG hTm hcr
  have hc : compileS2 nov base C.tgt a d (.call1 f x) = argCode nov base C.tgt a d x
      ++ siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size) d f [x] := by simp [compileS2, argCode]
  rw [hc] at hG hcr ⊢
  simp only [Array.size_append] at hcr ⊢
  have hsz0 : 0 < (siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size) d f [x]).size := by
    rw [siteTail_size]; omega
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_okG nov Φ ρ base C P x a d ih a
    (a + ((argCode nov base C.tgt a d x).size + (siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size) d f [x]).size))
    (a + ((argCode nov base C.tgt a d x).size + (siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size) d f [x]).size))
    (Nat.le_refl _) (by omega) (Or.inr (by omega)) (fun c hc => GN_ne (fun y hy => by have := hcr y hy; omega) hc)
    s hs hm (place_left hG) hTm.1 (fun y hy => by have := hcr y hy; omega)
  obtain ⟨s3, h3, p3, r3, m3, k3⟩ := callEnd_okG nov Φ hΦ hnov ρ hρ hvs base C P hcall [x]
    (by intro a ha; simp at ha; subst ha; exact hx) d f _ (by simpa using har)
    (by intro hh; apply hTm.2; intro v hv; simp at hv; subst hv; exact hh x (by simp))
    (by simpa [Nat.add_assoc] using place_right hG)
    a (a + ((argCode nov base C.tgt a d x).size + (siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size) d f [x]).size))
    (a + ((argCode nov base C.tgt a d x).size + (siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size) d f [x]).size))
    (by omega) (by omega) (Or.inr (by omega)) (fun c hc => GN_ne (fun y hy => by have := hcr y hy; omega) hc)
    (fun y hy => by have := hcr y hy; omega)
    s1 p1
    (by intro j hj hn; simp at hj; subst hj; simpa using hs1 hn)
  refine ⟨s3, h1.trans (by omega) h3, ?_, ?_, ?_, ?_⟩
  · rw [p3]; omega
  · rw [r3]; rfl
  · intro j hj; rw [m3]; exact m1 j hj
  · rw [k3]; exact k1

theorem call2_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallG Φ C P)
    (f : Nat) (x y : SirZAsm.E) (a d : Nat) (har : C.ar f = 2) (hx : x.lits2) (hy : y.lits2)
    (ihx : CompOkG nov Φ ρ base C P x a d) (ihy : ∀ a', CompOkG nov Φ ρ base C P y a' (d + 1)) :
    CompOkG nov Φ ρ base C P (.call2 f x y) a d := by
  intro s hs hm hG hTm hcr
  have hc : compileS2 nov base C.tgt a d (.call2 f x y) = argCode nov base C.tgt a d x
      ++ argCode nov base C.tgt (a + (argCode nov base C.tgt a d x).size) (d + 1) y
      ++ siteTail nov base C.tgt (a + (argCode nov base C.tgt a d x).size
          + (argCode nov base C.tgt (a + (argCode nov base C.tgt a d x).size) (d + 1) y).size) d f [x, y] := by
    simp [compileS2, argCode]
  rw [hc] at hG hcr ⊢
  have hG1 := place_left hG
  have hGx := place_left hG1
  obtain ⟨AX, hX⟩ : ∃ AX, AX = argCode nov base C.tgt a d x := ⟨_, rfl⟩
  rw [← hX] at hG hG1 hGx hcr ⊢
  obtain ⟨AY, hY⟩ : ∃ AY, AY = argCode nov base C.tgt (a + AX.size) (d + 1) y := ⟨_, rfl⟩
  rw [← hY] at hG hG1 hcr ⊢
  obtain ⟨ST, hS⟩ : ∃ ST, ST = siteTail nov base C.tgt (a + AX.size + AY.size) d f [x, y] := ⟨_, rfl⟩
  rw [← hS] at hG hcr ⊢
  have hsz0 : 0 < ST.size := by
    rw [hS, siteTail_size]; omega
  simp only [Array.size_append] at hcr ⊢
  have hcrN : ∀ z, C.CR z → z ≠ a + (AX.size + AY.size + ST.size) := fun z hz => by
    have := hcr z hz; omega
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_okG nov Φ ρ base C P x a d ihx a (a + (AX.size + AY.size + ST.size))
    (a + (AX.size + AY.size + ST.size)) (Nat.le_refl _) (by rw [← hX]; omega) (Or.inr (by rw [← hX]; omega))
    (fun c hc => GN_ne hcrN hc) s hs hm (by rw [← hX]; exact hGx) hTm.1 (by rw [← hX]; intro z hz; have := hcr z hz; omega)
  rw [← hX] at p1
  obtain ⟨s2, h2, p2, hs2, m2, k2⟩ := argPh_okG nov Φ ρ base C P y (a + AX.size) (d + 1) (ihy _) a (a + (AX.size + AY.size + ST.size))
    (a + (AX.size + AY.size + ST.size)) (by omega) (by rw [← hY]; omega) (Or.inr (by rw [← hY]; omega))
    (fun c hc => GN_ne hcrN hc) s1 p1
    (by intro k hk; rw [m1 k (by omega)]; exact hm k hk) (by rw [← hY]; simpa [Nat.add_assoc] using place_right hG1)
    hTm.2.1 (by rw [← hY]; intro z hz; have := hcr z hz; omega)
  rw [← hY] at p2
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_okG nov Φ hΦ hnov ρ hρ hvs base C P hcall [x, y]
    (by intro a ha; simp at ha; cases ha with | inl h => subst h; exact hx | inr h => subst h; exact hy) d f (a + AX.size + AY.size) (by simpa using har)
    (by intro hh; apply hTm.2.2; intro v hv; simp at hv; cases hv with | inl h => subst h; exact hh x (by simp) | inr h => subst h; exact hh y (by simp))
    (by rw [← hS]; simpa [Array.size_append, Nat.add_assoc] using place_right hG)
    a (a + (AX.size + AY.size + ST.size)) (a + (AX.size + AY.size + ST.size))
    (by omega) (by rw [← hS]; omega) (Or.inr (by rw [← hS]; omega)) (fun c hc => GN_ne hcrN hc)
    (fun y hy => by rw [← hS]; have := hcr y hy; omega) s2 p2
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

theorem var_G (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (k : Nat) (hv : k < base) (a d : Nat) :
    CompOkG nov Φ ρ base C P (.var k) a d := by
  intro s hs hm hG _ _
  have hg : P[a]? = some (I2.base (I.ldr 0 k)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
  refine ⟨step (I.ldr 0 k) s, ?_, ?_, ?_, ?_, ?_⟩
  · refine PathG.go' (I2.base (I.ldr 0 k)) a hs hg (by simp [compileS2]) ?_ (PathG.here _)
    left
    exact ⟨by omega, by simp [compileS2, hs], SFact_of_base (c := s) (by rw [hs]; exact hg)⟩
  · simp [step, St.set, hs, compileS2]
  · simp [step, St.set, sem2, hm k (by omega)]
  · intro j _; simp [step, St.set]
  · simp [step, St.set]

theorem neglit_G (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (n : Int) (hl : (SirZAsm.E.lit n).lits2) (a d : Nat) :
    CompOkG nov Φ ρ base C P (.neg (.lit n)) a d := by
  intro s hs hm hG _ _
  have hl' : -M ≤ n ∧ n ≤ M := hl
  have hc : clamp n = some n := by simp [clamp, hl']
  have hg : P[a]? = some (I2.base (I.movi 0 (-n))) := by
    simpa [compileS2] using hG 0 _ (by simp [compileS2])
  refine ⟨step (I.movi 0 (-n)) s, ?_, ?_, ?_, ?_, ?_⟩
  · refine PathG.go' (I2.base (I.movi 0 (-n))) a hs hg (by simp [compileS2]) ?_ (PathG.here _)
    left
    exact ⟨by omega, by simp [compileS2, hs], SFact_of_base (c := s) (by rw [hs]; exact hg)⟩
  · simp [step, St.set, hs, compileS2]
  · simp [step, St.set, sem2, hc, encode]
  · intro j _; simp [step, St.set]
  · simp [step, St.set]

theorem compileS2_okG (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallG Φ C P) :
    ∀ (e : SirZAsm.E), e.lits2 → e.arOk C.ar → e.maxVar ≤ base → ∀ a d, CompOkG nov Φ ρ base C P e a d := by
  intro e
  induction e with
  | anil => first | (intro hh; exact hh.elim) | (intro hl; exact hl.elim)
  | acons a r _ _ => intro hl; exact hl.elim
  | callN f a _ => intro hl; exact hl.elim
  | lit n => intro hl _ _ a d; exact lit_G nov Φ ρ base C P n hl a d
  | var k =>
      intro _ _ hv a d
      exact var_G nov Φ ρ base C P k (by simp only [SirZAsm.E.maxVar] at hv; omega) a d
  | neg e ih =>
      intro hl har hv a d
      by_cases hlit : ∃ n, e = .lit n
      · obtain ⟨n, rfl⟩ := hlit
        exact neglit_G nov Φ ρ base C P n hl a d
      · exact neg2_okG nov Φ hΦ hnov ρ hρ hvs base C P e a d hl (fun n h => hlit ⟨n, h⟩)
          (ih hl har (by simpa [SirZAsm.E.maxVar] using hv) a d)
  | cmp c l r ihl ihr =>
      intro hl har hv a d
      exact cmp2_okG nov Φ hΦ hnov ρ hρ hvs base C P c l r a d hl.1 hl.2
        (by simp only [SirZAsm.E.maxVar] at hv; omega) (by simp only [SirZAsm.E.maxVar] at hv; omega)
        (ihl hl.1 har.1 (by simp only [SirZAsm.E.maxVar] at hv; omega)) (ihr hl.2 har.2 (by simp only [SirZAsm.E.maxVar] at hv; omega))
  | op o l r ihl ihr =>
      intro hl har hv a d
      by_cases hsr : simpleR r = true
      · exact op2_simple_okG nov Φ hΦ hnov ρ hρ hvs base C P o l r a d hl.1 hl.2
          (by simp only [SirZAsm.E.maxVar] at hv; omega) hsr (ihl hl.1 har.1 (by simp only [SirZAsm.E.maxVar] at hv; omega) a d)
      · have hsr' : simpleR r = false := by simpa using hsr
        exact op2_gen_okG nov Φ hΦ hnov ρ hρ hvs base C P o l r a d hl.1 hl.2 hsr'
          (ihl hl.1 har.1 (by simp only [SirZAsm.E.maxVar] at hv; omega) a d)
          (fun a' => ihr hl.2 har.2 (by simp only [SirZAsm.E.maxVar] at hv; omega) a' (d + 1))
  | call1 f x ih =>
      intro hl har hv a d
      exact call1_okG nov Φ hΦ hnov ρ hρ hvs base C P hcall f x a d har.1 hl (ih hl har.2 (by simpa [SirZAsm.E.maxVar] using hv) a d)
  | call2 f x y ihx ihy =>
      intro hl har hv a d
      exact call2_okG nov Φ hΦ hnov ρ hρ hvs base C P hcall f x y a d har.1 hl.1 hl.2
        (ihx hl.1 har.2.1 (by simp only [SirZAsm.E.maxVar] at hv; omega) a d)
        (fun a' => ihy hl.2 har.2.2 (by simp only [SirZAsm.E.maxVar] at hv; omega) a' (d + 1))

end SirZBody
