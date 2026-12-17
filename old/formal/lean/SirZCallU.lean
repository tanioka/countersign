import SirZCallS
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 条件つきの本体(行 `Rows`)の呼びを含むコンパイル `compileR2` と、その走り(再帰を実際に書けるようにする土台)

`Rows`(条件 `Cn` と値 `E` の並び + 既定値)の値 `E` は呼びを含んでよい。条件は呼びを含まない(`Cn.lits`)。
`compileR2` は `compileR` の値を `compileS2` に替えたもの。走りは `CompOkN` の行版 `CompOkR`。
停止性の条件 `TermR` は、実際に選ばれる行の値の呼びだけに `Dom`(尺度の減少)を求める。
-/
namespace SirZBody

/-- 行の意味(値は呼びを含んでよい `sem2`、条件は呼びを含まない) -/
def rowsSem2 (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) : Rows → Option Int
  | .nil => none
  | .dflt e => sem2 Φ ρ e
  | .row c v rest => if ctruth ρ c then sem2 Φ ρ v else rowsSem2 Φ ρ rest

/-- 行の停止の条件: 選ばれる行の値だけが `Term` -/
def TermR (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) :
    Rows → Prop
  | .nil => True
  | .dflt e => Term Φ Dom ρ e
  | .row c v rest => (ctruth ρ c = true → Term Φ Dom ρ v) ∧ (ctruth ρ c = false → TermR Φ Dom ρ rest)

def rowsLits2 : Rows → Prop
  | .nil => True
  | .dflt e => e.lits2
  | .row c v rest => c.lits ∧ v.lits2 ∧ rowsLits2 rest

def rowsArOk (ar : Nat → Nat) : Rows → Prop
  | .nil => True
  | .dflt e => e.arOk ar
  | .row _ v rest => v.arOk ar ∧ rowsArOk ar rest

/-- 値を呼びを含んでよい `compileS2` に替えた行のコンパイル。位置 `a`(`I2` の列の中の番地)・深さ `d` -/
def compileR2 (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (base : Nat) (tgt : Nat → Nat) (d : Nat) : Nat → Rows → Array I2
  | _, .nil => #[I2.base (I.movz 0)]
  | a, .dflt e => compileS2 nov base tgt a d e
  | a, .row c v rest =>
      let cs := (compileC nov base d 0 c).size
      let vs := (compileS2 nov base tgt (a + cs) d v).size
      let rs := (compileR2 nov base tgt d (a + cs + vs + 1) rest).size
      (compileC nov base d (cs + vs + 1) c).map I2.base ++ compileS2 nov base tgt (a + cs) d v
        ++ #[I2.base (I.b (rs + 1))] ++ compileR2 nov base tgt d (a + cs + vs + 1) rest

/-- 行の走りの結論(`CompOkN` の行版) -/
def CompOkR (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (R : Rows) (a d : Nat) : Prop :=
  ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
    (∀ k x, (compileR2 nov base C.tgt d a R)[k]? = some x → P[a + k]? = some x) → TermR Φ C.Dom ρ R →
    ∀ a0 N n : Nat, a0 ≤ a → a + (compileR2 nov base C.tgt d a R).size ≤ N →
      (n < a ∨ a + (compileR2 nov base C.tgt d a R).size ≤ n) → (∀ c, GN P C a0 N c → c.pc ≠ n) →
    ∃ s', PathG P n (GN P C a0 N) s s' ∧
      s'.pc = a + (compileR2 nov base C.tgt d a R).size ∧
      s'.r 0 = encode (rowsSem2 Φ ρ R) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk

theorem nilR_N (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int)
    (base : Nat) (C : CCtx) (P : Array I2) (a d : Nat) :
    CompOkR nov Φ ρ base C P .nil a d := by
  intro s hs hm hG _ a0 N nn ha0 hN hn hne
  have hg : P[a]? = some (I2.base (I.movz 0)) := by simpa [compileR2] using hG 0 _ (by simp [compileR2])
  have hsz : (compileR2 nov base C.tgt d a .nil).size = 1 := by simp [compileR2]
  rw [hsz] at hN hn
  refine ⟨step (I.movz 0) s, ?_, ?_, ?_, ?_, ?_⟩
  · refine PathG.go' (I2.base (I.movz 0)) a hs hg (by omega) ?_ (PathG.here _)
    left
    exact ⟨by omega, by omega, SFact_of_base (c := s) (by rw [hs]; exact hg)⟩
  · simp [step, St.set, hs, compileR2]
  · simp [step, St.set, rowsSem2, encode]
  · intro j _; simp [step, St.set]
  · simp [step, St.set]


/-- 式のコードは空でない -/
theorem compileS2_size_pos (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (base : Nat) (tgt : Nat → Nat) :
    ∀ (e : SirZAsm.E) (a d : Nat), 0 < (compileS2 nov base tgt a d e).size := by
  intro e
  induction e with
  | anil => intro a d; simp [compileS2]
  | acons a r _ _ => intro a d; simp [compileS2]
  | callN f args _ =>
    intro a d
    by_cases h : args.argList.length ≤ 8 <;> simp [compileS2, h, siteTail, siteTailS] <;> omega
  | lit n => intro a d; simp [compileS2]
  | var k => intro a d; simp [compileS2]
  | neg e ih =>
    intro a d
    have h0 := ih a d
    cases e with
    | lit n => simp [compileS2]
    | _ =>
      all_goals
        rw [compileS2_neg nov base tgt a d _ (by intro n h; cases h)]
        simp only [Array.size_append]; omega
  | cmp c l r _ _ =>
    intro a d
    simp [compileS2, Array.size_append]
    omega
  | op o l r ihl ihr =>
    intro a d
    simp only [compileS2]
    split
    · have := ihl a d; simp only [Array.size_append, Array.size_map]; omega
    · have := ihl a d; simp only [Array.size_append, Array.size_map]; omega
  | call1 f x _ =>
    intro a d
    simp [compileS2, siteTail, Array.size_append]
    omega
  | call2 f x y _ _ =>
    intro a d
    simp [compileS2, siteTail, Array.size_append]
    omega

theorem compileR2_size_pos (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (base : Nat) (tgt : Nat → Nat) (d : Nat) :
    ∀ (R : Rows) (a : Nat), 0 < (compileR2 nov base tgt d a R).size := by
  intro R
  cases R with
  | nil => intro a; simp [compileR2]
  | dflt e => intro a; exact compileS2_size_pos nov base tgt e a d
  | row c v rest =>
    intro a
    simp only [compileR2, Array.size_append, Array.size_singleton]; omega

theorem compileR2_okN (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (C : CCtx) (P : Array I2) (hcall : HCallN Φ C P) :
    ∀ (R : Rows), rowsLits2 R → rowsArOk C.ar R → R.maxVar ≤ base → ∀ a d, CompOkR nov Φ ρ base C P R a d := by
  intro R
  induction R with
  | nil => intro _ _ _ a d; exact nilR_N nov Φ ρ base C P a d
  | dflt e =>
    intro hl har hv a d
    have := compileS2_okN nov Φ hΦ hnov ρ hρ hvs base C P hcall e hl har (by simpa [Rows.maxVar] using hv) a d
    intro s hs hm hG ht a0 N n ha0 hN hn hne
    exact this s hs hm hG ht a0 N n ha0 hN hn hne
  | row c v rest ih =>
    intro hl har hv a d
    obtain ⟨hlc, hlv, hlr⟩ := hl
    obtain ⟨hav, har'⟩ := har
    have hvc : c.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
    have hvv : v.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
    have hvr : rest.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
    obtain ⟨cs, hcs⟩ : ∃ cs, cs = (compileC nov base d 0 c).size := ⟨_, rfl⟩
    obtain ⟨vsz, hvsz⟩ : ∃ vsz, vsz = (compileS2 nov base C.tgt (a + cs) d v).size := ⟨_, rfl⟩
    obtain ⟨rsz, hrsz⟩ : ∃ rsz, rsz = (compileR2 nov base C.tgt d (a + cs + vsz + 1) rest).size := ⟨_, rfl⟩
    have hrpos : 0 < rsz := by rw [hrsz]; exact compileR2_size_pos nov base C.tgt d rest _
    have hdef : compileR2 nov base C.tgt d a (.row c v rest) =
        (((compileC nov base d (cs + vsz + 1) c).map I2.base ++ compileS2 nov base C.tgt (a + cs) d v)
          ++ #[I2.base (I.b (rsz + 1))]) ++ compileR2 nov base C.tgt d (a + cs + vsz + 1) rest := by
      subst hrsz hvsz hcs; rfl
    have hCm : ((compileC nov base d (cs + vsz + 1) c).map I2.base).size = cs := by
      rw [Array.size_map, hcs]; exact compileC_size nov base c d _ 0
    have htot : (compileR2 nov base C.tgt d a (.row c v rest)).size = cs + vsz + 1 + rsz := by
      rw [hdef]; simp only [Array.size_append, Array.size_singleton, hCm]; rw [← hvsz, ← hrsz]
    intro s hs hm hG ht a0 N n ha0 hN hn hne
    obtain ⟨ht1, ht2⟩ := ht
    rw [htot] at hN hn
    rw [hdef] at hG
    have hGC := place_left (place_left (place_left hG))
    have hGV : ∀ k x, (compileS2 nov base C.tgt (a + cs) d v)[k]? = some x → P[(a + cs) + k]? = some x := by
      have := place_right (place_left (place_left hG)); rw [hCm] at this; exact this
    have hGB : P[a + cs + vsz]? = some (I2.base (I.b (rsz + 1))) := by
      have := place_right (place_left hG) 0 (I2.base (I.b (rsz + 1))) (by simp [hCm])
      simp only [Array.size_append, hCm, ← hvsz, Nat.add_zero] at this
      simpa [Nat.add_assoc] using this
    have hGR : ∀ k x, (compileR2 nov base C.tgt d (a + cs + vsz + 1) rest)[k]? = some x → P[(a + cs + vsz + 1) + k]? = some x := by
      have := place_right hG
      simp only [Array.size_append, Array.size_singleton, hCm, ← hvsz] at this
      intro k x hk; have := this k x hk; simpa [Nat.add_assoc] using this
    have hfo : (compileC nov base d (cs + vsz + 1) c).size = cs := by
      rw [hcs]; exact compileC_size nov base c d _ 0
    obtain ⟨sC, hC, tC, fC, mC⟩ := compileC_ok nov hnov1 ρ hρ hvs base c d (cs + vsz + 1) { s with pc := 0 } hlc hvc rfl hm
      (by rw [hfo]; omega)
    have hE := embed_atG hC P C a hs hGC a0 N n ha0 (by rw [hfo]; omega) (by rw [hfo]; omega)
    have hlsC := Steps.ls_eq hC
    by_cases hct : ctruth ρ c = true
    · have pC := tC hct
      rw [hfo] at pC
      have hs1 : ({ sC with pc := sC.pc + a } : St).pc = a + cs := by simp only []; omega
      have hokV := compileS2_okN nov Φ hΦ hnov ρ hρ hvs base C P hcall v hlv hav hvv (a + cs) d
      obtain ⟨s2, h2, p2, r2, m2, k2⟩ := hokV { sC with pc := sC.pc + a } hs1
        (by intro k hk; show sC.m k = _; rw [mC k (by omega)]; exact hm k hk) hGV (ht1 hct)
        a0 N n (by omega) (by omega) (by omega) hne
      have hu : (step2 (I2.base (I.b (rsz + 1))) s2).pc = a + (compileR2 nov base C.tgt d a (.row c v rest)).size := by
        rw [htot]; simp only [step2, step]; omega
      refine ⟨step2 (I2.base (I.b (rsz + 1))) s2, ?_, hu, ?_, ?_, ?_⟩
      · refine (hE.trans (by simp only []; omega) h2).trans (by omega) ?_
        refine PathG.go' (I2.base (I.b (rsz + 1))) (a + cs + vsz) (by omega) hGB (by omega) ?_ (PathG.here _)
        left
        exact ⟨by omega, by omega, SFact_of_base (c := s2) (by rw [show s2.pc = a + cs + vsz by omega]; exact hGB)⟩
      · simp only [step2, step, rowsSem2, hct, if_true]; exact r2
      · intro j hj; simp only [step2, step]; rw [m2 j hj]; show sC.m j = _; exact mC j hj
      · simp only [step2, step]; rw [k2]; exact hlsC.2
    · have hcf : ctruth ρ c = false := by simpa using hct
      have pC := fC hcf
      have hs1 : ({ sC with pc := sC.pc + a } : St).pc = a + cs + vsz + 1 := by simp only []; omega
      obtain ⟨s2, h2, p2, r2, m2, k2⟩ := ih hlr har' hvr (a + cs + vsz + 1) d { sC with pc := sC.pc + a } hs1
        (by intro k hk; show sC.m k = _; rw [mC k (by omega)]; exact hm k hk) hGR (ht2 hcf)
        a0 N n (by omega) (by omega) (by omega) hne
      refine ⟨s2, hE.trans (by simp only []; omega) h2, by rw [p2, htot]; omega, ?_, ?_, ?_⟩
      · rw [r2]; simp [rowsSem2, hcf]
      · intro j hj; rw [m2 j hj]; show sC.m j = _; exact mC j hj
      · rw [k2]; exact hlsC.2

end SirZBody
