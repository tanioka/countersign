/-
  設計者の Lean(johnny-shaman/Sign formal/lean の SignMath.Scope.Core)と、こちらの Lean(SirZT)をつなぐ橋。版と組み立て方は README.md。
  どちらの元のファイルも変えない。Mathlib は使わない。

  範囲: 呼びの無い整数式 `E`、条件 `Cn`、行 `Rows`。仮引数はすべて値(裸の口が埋まった枠)。
-/
import SignMath.Scope.Core
import SirZT

namespace SignLink
open SignMath SignMath.Scope SirZT

/-! ## 1. 値と演算の写し -/

/-- こちらの値(`none` = `!_`)を設計者の値へ -/
def up (v : Option Int) : Option (Val Int) := v.map Val.atom

/-- 設計者の値を整数へ。並びと番地は整数の値ではないので `none` -/
def low : Option (Val Int) → Option Int
  | some (.atom a) => some a
  | _ => none

theorem low_up (v : Option Int) : low (up v) = v := by cases v <;> rfl
theorem up_inj {a b : Option Int} (h : up a = up b) : a = b := by
  rw [← low_up a, ← low_up b, h]

/-- 設計者の `prim` は演算の中身を決めない。ここへ、こちらの 64 ビットの演算を入れる -/
def liftOp (f : Option Int → Option Int → Option Int) (a b : Option (Val Int)) : Option (Val Int) :=
  up (f (low a) (low b))

/-! ## 2. 木の写し -/

/-- 式。呼びの節は、この橋の範囲の外(`E.lits` が偽)なので仮の字面に写す -/
def trE (n : Nat) : E → Expr Int n
  | .lit z => .lit z
  | .var k => if h : k < n then .var ⟨k, h⟩ else .lit 0
  | .op o l r => .prim (liftOp (arith o)) (trE n l) (trE n r)
  | .neg e => .prim (liftOp fun a _ => a.map fun x => -x) (trE n e) (.lit 0)
  | .cmp c l r => .prim (liftOp (cmpSem c)) (trE n l) (trE n r)
  | _ => .lit 0

def trC (n : Nat) : Cn → Expr Int n
  | .val e => trE n e
  | .and a b => .and (trC n a) (trC n b)
  | .or a b => .or (trC n a) (trC n b)

def trArms (n : Nat) : Rows → List (Expr Int n × Body Int n)
  | .row c v rest => (trC n c, .expr (trE n v)) :: trArms n rest
  | _ => []

def trDflt (n : Nat) : Rows → Option (Expr Int n)
  | .nil => none
  | .dflt e => some (trE n e)
  | .row _ _ rest => trDflt n rest

def trR (n : Nat) (R : Rows) : Body Int n := .cases (trArms n R) (trDflt n R)

/-- 枠と環境の対応: 枠の席の値は、環境の同じ番号の整数 -/
def FrOk {n : Nat} (fr : Frame Int n) (ρ : Nat → Option Int) : Prop :=
  ∀ i : Fin n, ρ i.val = low (some (fr.get i)) ∧ ∃ z, fr.get i = .atom z

/-! ## 3. 式と条件の答えの一致 -/

theorem trE_eval {P : Prog Int} {n : Nat} {fr : Frame Int n} {ρ : Nat → Option Int} (hf : FrOk fr ρ) :
    ∀ e : E, e.lits → e.maxVar ≤ n → Eval P fr (trE n e) (up (sem ρ e)) := by
  intro e
  induction e with
  | lit z =>
      intro hl _
      have h : sem ρ (.lit z) = some z := by
        have h' : -M ≤ z ∧ z ≤ M := hl
        simp [sem, clamp, h']
      rw [h]; exact Eval.lit z
  | var k =>
      intro _ hv
      have hk : k < n := hv
      obtain ⟨h1, z, hz⟩ := hf ⟨k, hk⟩
      have h : up (sem ρ (.var k)) = some (fr.get ⟨k, hk⟩) := by
        show up (ρ k) = _
        rw [h1, hz]; rfl
      rw [h]; simp only [trE, hk, dite_true]; exact Eval.var _
  | op o l r ihl ihr =>
      intro hl hv
      simp only [E.maxVar] at hv
      exact Eval.prim (ihl hl.1 (by omega)) (ihr hl.2 (by omega)) (by simp only [liftOp, low_up, sem])
  | neg e ih =>
      intro hl hv
      exact Eval.prim (ih hl hv) (Eval.lit 0) (by simp only [liftOp, low_up, sem])
  | cmp c l r ihl ihr =>
      intro hl hv
      simp only [E.maxVar] at hv
      exact Eval.prim (ihl hl.1 (by omega)) (ihr hl.2 (by omega)) (by simp only [liftOp, low_up, sem])
  | call1 _ _ _ => intro hl; exact hl.elim
  | call2 _ _ _ _ _ => intro hl; exact hl.elim
  | anil => intro hl; exact hl.elim
  | acons _ _ _ _ => intro hl; exact hl.elim
  | callN _ _ _ => intro hl; exact hl.elim

/-- 条件は、値があるかどうかだけが一致すればよい(設計者の N.4(b)) -/
theorem trC_eval {P : Prog Int} {n : Nat} {fr : Frame Int n} {ρ : Nat → Option Int} (hf : FrOk fr ρ) :
    ∀ c : Cn, c.lits → c.maxVar ≤ n → ∃ r, Eval P fr (trC n c) r ∧ r.isSome = ctruth ρ c := by
  intro c
  induction c with
  | val e =>
      intro hl hv
      exact ⟨_, trE_eval hf e hl hv, by simp [up, ctruth]⟩
  | and a b iha ihb =>
      intro hl hv
      simp only [Cn.maxVar] at hv
      obtain ⟨ra, ha, ta⟩ := iha hl.1 (by omega)
      obtain ⟨rb, hb, tb⟩ := ihb hl.2 (by omega)
      cases ra with
      | none => exact ⟨none, Eval.andN ha, by simp [ctruth, ← ta]⟩
      | some x => exact ⟨rb, Eval.andS ha hb, by simp [ctruth, ← ta, tb]⟩
  | or a b iha ihb =>
      intro hl hv
      simp only [Cn.maxVar] at hv
      obtain ⟨ra, ha, ta⟩ := iha hl.1 (by omega)
      obtain ⟨rb, hb, tb⟩ := ihb hl.2 (by omega)
      cases ra with
      | none => exact ⟨rb, Eval.orN ha hb, by simp [ctruth, ← ta, tb]⟩
      | some x => exact ⟨some x, Eval.orS ha, by simp [ctruth, ← ta]⟩

/-! ## 4. 行: 答えの一致と、`(c & v) | 残り` との違い -/

/-- 設計者の大きい歩みの答えは `rowsSem`(前提なしに一致) -/
theorem trArms_eval {P : Prog Int} {n : Nat} {fr : Frame Int n} {ρ : Nat → Option Int} (hf : FrOk fr ρ) :
    ∀ R : Rows, R.lits → R.maxVar ≤ n →
      ∃ o, EvalArms P fr (trArms n R) (trDflt n R) o ∧ o.join = up (rowsSem ρ R) := by
  intro R
  induction R with
  | nil => intro _ _; exact ⟨none, EvalArms.noDflt, rfl⟩
  | dflt e => intro hl hv; exact ⟨_, EvalArms.dflt (trE_eval hf e hl hv), rfl⟩
  | row c v rest ih =>
      intro hl hv
      simp only [Rows.maxVar] at hv
      obtain ⟨r, hc, tc⟩ := trC_eval (P := P) hf c hl.1 (by omega)
      cases r with
      | none =>
          obtain ⟨o, ho, eo⟩ := ih hl.2.2 (by omega)
          refine ⟨o, EvalArms.skip hc ho, ?_⟩
          have : ctruth ρ c = false := by rw [← tc]; rfl
          simp [rowsSem, this, eo]
      | some x =>
          refine ⟨_, EvalArms.pick hc (EvalB.expr (trE_eval hf v hl.2.1 (by omega))), ?_⟩
          have : ctruth ρ c = true := by rw [← tc]; rfl
          simp [rowsSem, this]

theorem trR_eval {P : Prog Int} {n : Nat} {fr : Frame Int n} {ρ : Nat → Option Int} (hf : FrOk fr ρ)
    (R : Rows) (hl : R.lits) (hv : R.maxVar ≤ n) :
    ∃ o, EvalB P fr (trR n R) o ∧ o.join = up (rowsSem ρ R) := by
  obtain ⟨o, h, e⟩ := trArms_eval (P := P) hf R hl hv
  exact ⟨o, EvalB.cases h, e⟩

/-- 腕ごとの(条件が立ったか, 値)の並びと既定の行。設計者の `caseVal`・`chainVal` に渡す形 -/
def armVals (ρ : Nat → Option Int) : Rows → List (Option Unit × Option Int)
  | .row c v rest => ((if ctruth ρ c then some () else none), sem ρ v) :: armVals ρ rest
  | _ => []

def dfltVal (ρ : Nat → Option Int) : Rows → Option (Option Int)
  | .nil => none
  | .dflt e => some (sem ρ e)
  | .row _ _ rest => dfltVal ρ rest

theorem rowsSem_caseVal (ρ : Nat → Option Int) : ∀ R, rowsSem ρ R = (caseVal (armVals ρ R) (dfltVal ρ R)).join := by
  intro R
  induction R with
  | nil => rfl
  | dflt e => rfl
  | row c v rest ih => cases h : ctruth ρ c <;> simp [rowsSem, armVals, dfltVal, caseVal, h, ih]

/-- 2 つの読みが割れるのは、選んだ行の値が `!_` で、後ろの行に値がある時、その時だけ(設計者の N.2(c) を当てる)。
    `chainVal` は `(c & v) | 残り` の読み(2026-12-31 より前の alpha1 の V8・R128) -/
theorem sem_ne_chain_iff (ρ : Nat → Option Int) (R : Rows) :
    rowsSem ρ R ≠ chainVal (armVals ρ R) (dfltVal ρ R) ↔
      ∃ i, firstSome ((armVals ρ R).map (·.1)) = some i ∧ ((armVals ρ R)[i]?).map (·.2) = some none ∧
        (chainVal ((armVals ρ R).drop (i + 1)) (dfltVal ρ R)).isSome = true := by
  rw [rowsSem_caseVal]; exact case_ne_chain_iff _ _

/-! ## 5. 橋: 命令列の答え = 設計者の大きい歩みの答え -/

/-- **橋 1**: どの本体でも、翻訳 `compileR` の命令列の答えは、設計者の大きい歩みの答え -/
theorem compileR_designer {P : Prog Int} {n : Nat} {fr : Frame Int n} {ρ : Nat → Option Int} (hf : FrOk fr ρ)
    (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (R : Rows) (Γ : Ctx) (d : Nat) (s : St)
    (hΓ : GSound ρ Γ) (hl : R.lits) (hv : R.maxVar ≤ n) (hs : s.pc = 0)
    (hm : ∀ k < n, s.m k = encode (ρ k)) :
    ∃ s' o, Steps (compileR n d Γ R) s s' ∧ s'.pc = (compileR n d Γ R).size ∧
      EvalB P fr (trR n R) o ∧ up (decode (s'.r 0)) = o.join := by
  obtain ⟨s', h, p, r, _, i⟩ := compileR_ok ρ hρ hvs n d R Γ s hΓ hl hv hs hm
  obtain ⟨o, ho, eo⟩ := trR_eval (P := P) hf R hl hv
  exact ⟨s', o, h, p, ho, by rw [r, decode_encode _ i, eo]⟩

/-! ## 6. 実例: 前提が満たせることと、2 つの読みが実際に割れること -/

/-- `f : x ?` ⏎ `x > 0 : 1 / 0` ⏎ `7` の本体 -/
def exBad : Rows := .row (.val (.cmp .gt (.var 0) (.lit 0))) (.op .div (.lit 1) (.lit 0)) (.dflt (.lit 7))
/-- `g : x ?` ⏎ `x > 0 : x` ⏎ `7` の本体 -/
def exGood : Rows := .row (.val (.cmp .gt (.var 0) (.lit 0))) (.var 0) (.dflt (.lit 7))

def ρ3 : Nat → Option Int := fun _ => some 3
def fr3 : Frame Int 1 := ⟨[.atom 3], rfl⟩
def st3 : St := { r := fun _ => 0, m := fun _ => encode (some 3), z := false, n := false, v := false, pc := 0, lr := 0, stk := [] }

theorem fr3_ok : FrOk fr3 ρ3 := by
  intro ⟨i, hi⟩
  have : i = 0 := by omega
  subst this; exact ⟨rfl, 3, rfl⟩
theorem ρ3_in : ∀ k, InR (ρ3 k) := by intro k z h; cases h; unfold M; omega
theorem ρ3_val : ∀ k, ∃ z, ρ3 k = some z := fun _ => ⟨3, rfl⟩
theorem Γ0_ok (ρ : Nat → Option Int) : GSound ρ (fun _ => none) := by intro k lo hi h; cases h

example : rowsSem ρ3 exBad = none := by decide
example : chainVal (armVals ρ3 exBad) (dfltVal ρ3 exBad) = some 7 := by decide
example : rowsSem ρ3 exGood = some 3 := by decide

/-- 翻訳した命令列は、この本体で `!_` を返す -/
theorem exBad_now : ∃ s', Steps (compileR 1 0 (fun _ => none) exBad) st3 s' ∧ decode (s'.r 0) = none := by
  obtain ⟨s', h, _, r, _, i⟩ := compileR_ok ρ3 ρ3_in ρ3_val 1 0 exBad (fun _ => none) st3 (Γ0_ok _)
    (by simp [exBad, Rows.lits, Cn.lits, E.lits, M]) (by decide) rfl (fun _ _ => rfl)
  exact ⟨s', h, by rw [r, decode_encode _ i]; decide⟩

/-- 設計者の意味では、どの導出でも `!_`(答えは 1 つ) -/
theorem exBad_designer (P : Prog Int) : ∀ o, EvalB P fr3 (trR 1 exBad) o → o.join = none := by
  intro o ho
  obtain ⟨o', h', e'⟩ := trR_eval (P := P) fr3_ok exBad (by simp [exBad, Rows.lits, Cn.lits, E.lits, M]) (by decide)
  rw [evalB_det ho _ h', e']; decide

/-- 橋 1 の前提は、実際の本体で満たせる -/
theorem exGood_bridge (P : Prog Int) : ∃ s' o, Steps (compileR 1 0 (fun _ => none) exGood) st3 s' ∧
    s'.pc = (compileR 1 0 (fun _ => none) exGood).size ∧ EvalB P fr3 (trR 1 exGood) o ∧ up (decode (s'.r 0)) = o.join :=
  compileR_designer (P := P) fr3_ok ρ3_in ρ3_val exGood (fun _ => none) 0 st3
  (Γ0_ok _) (by simp [exGood, Rows.lits, Cn.lits, E.lits, M]) (by decide) rfl (fun _ _ => rfl)
theorem exBad_bridge (P : Prog Int) : ∃ s' o, Steps (compileR 1 0 (fun _ => none) exBad) st3 s' ∧
    s'.pc = (compileR 1 0 (fun _ => none) exBad).size ∧ EvalB P fr3 (trR 1 exBad) o ∧ up (decode (s'.r 0)) = o.join :=
  compileR_designer (P := P) fr3_ok ρ3_in ρ3_val exBad (fun _ => none) 0 st3
  (Γ0_ok _) (by simp [exBad, Rows.lits, Cn.lits, E.lits, M]) (by decide) rfl (fun _ _ => rfl)

end SignLink

#print axioms SignLink.trR_eval
#print axioms SignLink.sem_ne_chain_iff
#print axioms SignLink.compileR_designer
#print axioms SignLink.exBad_now
#print axioms SignLink.exBad_designer
#print axioms SignLink.exGood_bridge
#print axioms SignLink.exBad_bridge
