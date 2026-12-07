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
    (∀ v ∈ vs, ∃ z, v = some z) ∧ (∀ k (h : k < vs.length), c.r k = encode vs[k]) ∧ C.Dom f vs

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

end SirZBody
