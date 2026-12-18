import SirZCallZ3
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 尺度が下がる再帰の判定器(SirZCallW2)

行つきの本体 `Rows` が「引数 `x_i` が正のとき、`x_i - k`(`1 ≤ k ≤ 1000`)で自分を呼ぶ」形かを
構文だけで判定する(`RDA`)。判定が通れば、尺度 `μG i`(引数 `i` の値)について `hterm`
(`body_bridge_recR_closed` の前提 `TermR`)が成り立つ。`fact_hterm` の一般化。
-/
namespace SirZBody

/-- 尺度: 引数 `i` の値(非負の整数。値でない・無いときは 0) -/
def μG (i : Nat) (_ : Nat) (ws : List (Option Int)) : Nat :=
  match ws.getD i none with
  | some z => z.toNat
  | none => 0

/-- 死んだ関数(番号 `≥ nf`)の尺度には `K0` を足す(`hLive` のため)。生きた関数の尺度は `μG i` のまま -/
def μN (nf K0 i : Nat) (g : Nat) (ws : List (Option Int)) : Nat :=
  μG i g ws + (if g < nf then 0 else K0)

/-- 条件 `x_i > 0` -/
def gcmp (i : Nat) : SirZAsm.E → Bool
  | .cmp .gt (.var j) (.lit 0) => decide (j = i)
  | _ => false

/-- 条件が真なら `x_i > 0` が言える(構文) -/
def gcn (i : Nat) : Cn → Bool
  | .val e => gcmp i e
  | .and a b => gcn i a || gcn i b
  | .or a b => gcn i a && gcn i b

/-- `x_i - k`(`1 ≤ k ≤ 1000`) -/
def subk (i : Nat) : SirZAsm.E → Bool
  | .op .sub (.var j) (.lit k) => decide (j = i) && decide (1 ≤ k) && decide (k ≤ 1000)
  | _ => false

/-- 呼びは `g = true`(`x_i > 0` が分かっている所)だけ、尺度の位置の引数が `x_i - k` -/
def DAb (i nf : Nat) (g : Bool) : SirZAsm.E → Bool
  | .lit _ => true
  | .var _ => true
  | .op _ l r => DAb i nf g l && DAb i nf g r
  | .neg e => DAb i nf g e
  | .cmp _ l r => DAb i nf g l && DAb i nf g r
  | .call1 f a => g && decide (f < nf) && decide (i = 0) && subk i a
  | .call2 f a b => g && decide (f < nf) && ((decide (i = 0) && subk i a && DAb i nf g b) || (decide (i = 1) && DAb i nf g a && subk i b))
  | .anil => false
  | .acons _ _ => false
  | .callN _ _ => false

def RDA (i nf : Nat) : Rows → Bool
  | .nil => true
  | .dflt e => DAb i nf false e
  | .row c v rest => DAb i nf (gcn i c) v && RDA i nf rest

theorem gcn_sound (i : Nat) (ρ : Nat → Option Int) :
    ∀ c : Cn, gcn i c = true → ctruth ρ c = true → ∃ z, ρ i = some z ∧ 0 < z := by
  intro c
  induction c with
  | val e =>
    intro hg ht
    cases e with
    | cmp c l r =>
      cases c <;> cases l <;> cases r <;> try (simp [gcn, gcmp] at hg; done)
      rename_i j n
      by_cases hn : n = 0
      · subst hn
        simp only [gcn, gcmp, decide_eq_true_eq] at hg
        subst hg
        have h0 : clamp 0 = some 0 := by simp [clamp, M]
        simp only [ctruth, sem, h0, Option.isSome_iff_exists] at ht
        obtain ⟨w, hw⟩ := ht
        revert hw
        cases hρ : ρ j with
        | none => simp [cmpSem]
        | some a =>
          simp only [cmpSem]
          split
          · rename_i h; intro _; exact ⟨a, rfl, by simpa [CmpOp.holds] using h⟩
          · simp
      · simp [gcn, gcmp, hn] at hg
    | _ => simp [gcn, gcmp] at hg
  | and a b iha ihb =>
    intro hg ht
    simp only [gcn, Bool.or_eq_true] at hg
    simp only [ctruth, Bool.and_eq_true] at ht
    rcases hg with h | h
    · exact iha h ht.1
    · exact ihb h ht.2
  | or a b iha ihb =>
    intro hg ht
    simp only [gcn, Bool.and_eq_true] at hg
    simp only [ctruth, Bool.or_eq_true] at ht
    rcases ht with h | h
    · exact iha hg.1 h
    · exact ihb hg.2 h

/-- `x_i - k` の値: `x_i = z`、`z > 0`、`1 ≤ k ≤ 1000` なら、`sem2` が値 `w` を返すとき `w.toNat < z.toNat` -/
theorem subk_dec (Φ : Nat → List (Option Int) → Option Int) (i : Nat) (ρ : Nat → Option Int) (z : Int)
    (hz : ρ i = some z) (hpos : 0 < z) (a : SirZAsm.E) (ha : subk i a = true) (w : Int)
    (hw : sem2 Φ ρ a = some w) : w.toNat < z.toNat := by
  cases a with
  | op o l r =>
    cases o <;> cases l <;> cases r <;> simp [subk] at ha
    rename_i j k
    obtain ⟨⟨hj, hk1⟩, hk2⟩ := ha
    subst hj
    have h1 : clamp k = some k := by
      unfold clamp; rw [if_pos (by unfold M; omega)]
    simp only [sem2, hz, h1, arith, arithInt] at hw
    have hw' : clamp (z - k) = some w := hw
    unfold clamp at hw'
    split at hw' <;> simp_all <;> omega
  | _ => simp [subk] at ha

theorem term_DAb (Φ : Nat → List (Option Int) → Option Int) (i nf K0 B : Nat) (ρ : Nat → Option Int) (z : Int)
    (hz : ρ i = some z) (hzb : z.toNat ≤ B) (g : Bool) (hg : g = true → 0 < z) :
    ∀ e : SirZAsm.E, DAb i nf g e = true → Term Φ (fun g' ws => μN nf K0 i g' ws < B) ρ e := by
  intro e
  induction e with
  | anil => intro h; exact absurd h (by simp [DAb])
  | acons a r _ _ => intro h; exact absurd h (by simp [DAb])
  | callN f a _ => intro h; exact absurd h (by simp [DAb])
  | lit n => intro _; trivial
  | var k => intro _; trivial
  | op o l r ihl ihr =>
    intro h; simp only [DAb, Bool.and_eq_true] at h; exact ⟨ihl h.1, ihr h.2⟩
  | neg e ih => intro h; exact ih h
  | cmp c l r ihl ihr =>
    intro h; simp only [DAb, Bool.and_eq_true] at h; exact ⟨ihl h.1, ihr h.2⟩
  | call1 f a ih =>
    intro h
    simp only [DAb, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hg', hf⟩, hi⟩, ha⟩ := h
    subst hi
    have hp := hg hg'
    refine ⟨?_, ?_⟩
    · cases a with
      | op o l r =>
        cases o <;> cases l <;> cases r <;> simp [subk] at ha <;> exact ⟨trivial, trivial⟩
      | _ => simp [subk] at ha
    · intro hv
      obtain ⟨w, hw⟩ := hv _ (List.mem_singleton_self _)
      have := subk_dec Φ 0 ρ z hz hp a ha w hw
      show μN nf K0 0 f [sem2 Φ ρ a] < B
      rw [hw]; unfold μN; rw [if_pos hf]; simp [μG]; omega
  | call2 f a b iha ihb =>
    intro h
    simp only [DAb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg', hf⟩, h⟩ := h
    have hp := hg hg'
    rcases h with ⟨⟨hi, ha⟩, hb⟩ | ⟨⟨hi, ha⟩, hb⟩
    · subst hi
      have hTa : Term Φ (fun g' ws => μN nf K0 0 g' ws < B) ρ a := by
        cases a with
        | op o l r => cases o <;> cases l <;> cases r <;> simp [subk] at ha <;> exact ⟨trivial, trivial⟩
        | _ => simp [subk] at ha
      refine ⟨hTa, ihb hb, ?_⟩
      intro hv
      obtain ⟨w, hw⟩ := hv (sem2 Φ ρ a) (by simp)
      have := subk_dec Φ 0 ρ z hz hp a ha w hw
      show μN nf K0 0 f [sem2 Φ ρ a, sem2 Φ ρ b] < B
      rw [hw]; unfold μN; rw [if_pos hf]; simp [μG]; omega
    · subst hi
      have hTb : Term Φ (fun g' ws => μN nf K0 1 g' ws < B) ρ b := by
        cases b with
        | op o l r => cases o <;> cases l <;> cases r <;> simp [subk] at hb <;> exact ⟨trivial, trivial⟩
        | _ => simp [subk] at hb
      refine ⟨iha ha, hTb, ?_⟩
      intro hv
      obtain ⟨w, hw⟩ := hv (sem2 Φ ρ b) (by simp)
      have := subk_dec Φ 1 ρ z hz hp b hb w hw
      show μN nf K0 1 f [sem2 Φ ρ a, sem2 Φ ρ b] < B
      rw [hw]; unfold μN; rw [if_pos hf]; simp [μG]; omega

theorem termR_RDA (Φ : Nat → List (Option Int) → Option Int) (i nf K0 B : Nat) (ρ : Nat → Option Int) (z : Int)
    (hz : ρ i = some z) (hzb : z.toNat ≤ B) :
    ∀ r : Rows, RDA i nf r = true → TermR Φ (fun g' ws => μN nf K0 i g' ws < B) ρ r := by
  intro r
  induction r with
  | nil => intro _; trivial
  | dflt e =>
    intro h
    exact term_DAb Φ i nf K0 B ρ z hz hzb false (by intro h; cases h) e h
  | row c v rest ih =>
    intro h
    simp only [RDA, Bool.and_eq_true] at h
    refine ⟨fun hc => ?_, fun _ => ih h.2⟩
    refine term_DAb Φ i nf K0 B ρ z hz hzb (gcn i c) (fun hg => ?_) v h.1
    obtain ⟨z', hz', hp⟩ := gcn_sound i ρ c hg hc
    rw [hz] at hz'; cases hz'; exact hp

theorem μG_envOf (i : Nat) (f : Nat) (vs : List (Option Int)) (z : Int) (hz : envOf vs i = some z) :
    μG i f vs = z.toNat := by
  unfold envOf at hz
  unfold μG
  cases h : vs[i]? with
  | none => simp [h] at hz; subst hz; simp [List.getD, h]
  | some v =>
    cases v with
    | none => simp [h] at hz; subst hz; simp [List.getD, h]
    | some w => simp [h] at hz; subst hz; simp [List.getD, h]

/-- **尺度の判定器から `hterm`**: すべての関数の本体が `RDA i nf` を通れば、`body_bridge_recR_closed` の `hterm` が
尺度 `μN nf K0 i`(生きた関数 `< nf` は引数 `i` の値、死んだ関数は `K0` を足す)で成り立つ -/
theorem hterm_of_RDA (rbody : Nat → Rows) (i nf K0 : Nat) (h : ∀ f, RDA i nf (rbody f) = true)
    (Φ : Nat → List (Option Int) → Option Int) :
    ∀ f vs, TermR Φ (fun g ws => μN nf K0 i g ws < μN nf K0 i f vs) (envOf vs) (rbody f) := by
  intro f vs
  obtain ⟨z, hz⟩ := envOf_some vs i
  have hb : z.toNat ≤ μN nf K0 i f vs := by
    unfold μN; rw [μG_envOf i f vs z hz]; omega
  exact termR_RDA Φ i nf K0 _ (envOf vs) z hz hb _ (h f)

/-- `hLive`: 尺度が `K0` 未満なら生きた関数 -/
theorem μN_live (nf K0 i f : Nat) (vs : List (Option Int)) (h : μN nf K0 i f vs < K0) : f < nf := by
  by_cases hc : f < nf
  · exact hc
  · exfalso
    unfold μN at h
    rw [if_neg hc] at h
    omega

/-- 階乗型は判定器を通る(`fact_hterm` の一般化の例) -/
example : RDA 0 1 (.row (.val (.cmp .gt (.var 0) (.lit 0)))
    (.op .mul (.var 0) (.call1 0 (.op .sub (.var 0) (.lit 1)))) (.dflt (.lit 1))) = true := by decide +kernel
/-- Python の `RCFUNS` の 3 本も通る(尺度は引数 0。3 本目は引数 0 と 1 の両方が減る) -/
example : RDA 0 1 (.row (.val (.cmp .gt (.var 0) (.lit 0)))
    (.op .mul (.var 0) (.call2 0 (.op .sub (.var 0) (.lit 1)) (.var 1))) (.dflt (.lit 1))) = true := by decide +kernel
example : RDA 0 1 (.row (.val (.cmp .gt (.var 0) (.lit 0)))
    (.op .add (.call2 0 (.op .sub (.var 0) (.lit 1)) (.var 1)) (.var 1)) (.dflt (.lit 0))) = true := by decide +kernel
example : RDA 0 1 (.row (.and (.val (.cmp .gt (.var 0) (.lit 0))) (.val (.cmp .gt (.var 1) (.lit 0))))
    (.op .add (.call2 0 (.op .sub (.var 0) (.lit 1)) (.op .sub (.var 1) (.lit 1))) (.lit 1)) (.dflt (.var 0))) = true := by decide +kernel
/-- ガードの無い再帰(止まらない)は通らない -/
example : RDA 0 1 (.dflt (.call1 0 (.var 0))) = false := by decide +kernel

end SirZBody
