/-
  呼びと再帰の橋。`SirZT` の関数表の意味 `ΦF`(燃料つき)と、設計者の燃料の無い大きい歩み `Eval` をつなぐ。
  範囲: 本体が 1 つの式 `E`、引数 1・2 個の呼び(`call1`・`call2`)。
-/
import SignLink

namespace SignLink
open SignMath SignMath.Scope SirZT

def trE2 (n : Nat) : E → Expr Int n
  | .lit z => .lit z
  | .var k => if h : k < n then .var ⟨k, h⟩ else .lit 0
  | .op o l r => .prim (liftOp (arith o)) (trE2 n l) (trE2 n r)
  | .neg e => .prim (liftOp fun a _ => a.map fun x => -x) (trE2 n e) (.lit 0)
  | .cmp c l r => .prim (liftOp (cmpSem c)) (trE2 n l) (trE2 n r)
  | .call1 f a => .call f [trE2 n a]
  | .call2 f a b => .call f [trE2 n a, trE2 n b]
  | _ => .lit 0

/-- 裸の口だけの仮引数 -/
def bares : (k n : Nat) → Params Int k n
  | _, 0 => .nil
  | k, n + 1 => .bare (bares (k + 1) n)

/-- 関数の表を、設計者のプログラムへ -/
def trP (ar : Nat → Nat) (body : Nat → E) : Prog Int := fun f => ⟨ar f, bares 0 (ar f), .expr (trE2 (ar f) (body f))⟩

/-- 実引数の根に関数が残らない: 根が呼びなら、その実引数はどれも値 -/
def RootV (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) : E → Prop
  | .call1 _ a => (sem2 Φ ρ a).isSome = true
  | .call2 _ a b => (sem2 Φ ρ a).isSome = true ∧ (sem2 Φ ρ b).isSome = true
  | _ => True

/-- `SirZT.Term`(呼びが止まる)に、実引数の根の条件 `RootV` を足した物 -/
def TermH (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) : E → Prop
  | .lit _ => True
  | .var _ => True
  | .op _ l r => TermH Φ Dom ρ l ∧ TermH Φ Dom ρ r
  | .neg e => TermH Φ Dom ρ e
  | .cmp _ l r => TermH Φ Dom ρ l ∧ TermH Φ Dom ρ r
  | .call1 f a => TermH Φ Dom ρ a ∧ RootV Φ ρ a ∧ ((∀ v ∈ [sem2 Φ ρ a], ∃ z, v = some z) → Dom f [sem2 Φ ρ a])
  | .call2 f a b => TermH Φ Dom ρ a ∧ TermH Φ Dom ρ b ∧ RootV Φ ρ a ∧ RootV Φ ρ b ∧
      ((∀ v ∈ [sem2 Φ ρ a, sem2 Φ ρ b], ∃ z, v = some z) → Dom f [sem2 Φ ρ a, sem2 Φ ρ b])
  | _ => False

def DomH (body : Nat → E) : Nat → Nat → List (Option Int) → Prop
  | 0, _, _ => False
  | k + 1, f, vs => TermH (ΦF body k) (DomH body k) (envOf vs) (body f)

theorem termH_term (Φ : Nat → List (Option Int) → Option Int) (D D' : Nat → List (Option Int) → Prop)
    (h : ∀ f vs, D f vs → D' f vs) (ρ : Nat → Option Int) : ∀ e, TermH Φ D ρ e → Term Φ D' ρ e := by
  intro e
  induction e with
  | lit _ => intro _; simp [Term]
  | var _ => intro _; simp [Term]
  | op _ _ _ il ir => intro t; simp only [Term]; exact ⟨il t.1, ir t.2⟩
  | neg _ i => intro t; simp only [Term]; exact i t
  | cmp _ _ _ il ir => intro t; simp only [Term]; exact ⟨il t.1, ir t.2⟩
  | call1 f a i => intro t; simp only [Term]; exact ⟨i t.1, fun q => h _ _ (t.2.2 q)⟩
  | call2 f a b i j => intro t; simp only [Term]; exact ⟨i t.1, j t.2.1, fun q => h _ _ (t.2.2.2.2 q)⟩
  | _ => intro t; exact t.elim

theorem domH_domF (body : Nat → E) : ∀ k f vs, DomH body k f vs → DomF body k f vs
  | 0, _, _, h => h.elim
  | k + 1, _, _, h => termH_term _ _ _ (domH_domF body k) _ _ h

/-- 関数を名指しの形に置き換えてから `Eval.call` を当てる -/
theorem call_as {P : Prog Int} {n : Nat} {fr : Frame Int n} {f : FnName} {as : List (Expr Int n)} (F : Fn Int) (hF : P f = F)
    {w : List (Option (Val Int))} {sfr : List (Val Int × Src)} {o : Option (Option (Val Int))}
    (ha : EvalArgs P f fr as w) (hs : seat F.params w = some (sfr, []))
    (hb : EvalB P (k := F.n) ⟨sfr.map Prod.fst, seat_frame_length hs⟩ F.body o) : Eval P fr (.call f as) o.join := by
  subst hF; exact Eval.call ha hs hb

theorem short_as {P : Prog Int} {n : Nat} {fr : Frame Int n} {f : FnName} {as : List (Expr Int n)} (F : Fn Int) (hF : P f = F)
    {w : List (Option (Val Int))} (ha : EvalArgs P f fr as w) (hs : seat F.params w = none) : Eval P fr (.call f as) none := by
  subst hF; exact Eval.callShort ha hs

theorem root_as {P : Prog Int} {n : Nat} {fr : Frame Int n} {f : FnName} {as : List (Expr Int n)} (F : Fn Int) (hF : P f = F)
    {w : List (Option (Val Int))} (ha : EvalArgs P f fr as w) (hn : F.n ≠ 0) (hc : coversGo F.params w = true) :
    RootOk P fr (.call f as) := by
  subst hF; exact RootOk.call ha hn hc

theorem trP_at (ar : Nat → Nat) (body : Nat → E) (f m : Nat) (h : ar f = m) :
    trP ar body f = ⟨m, bares 0 m, .expr (trE2 m (body f))⟩ := by subst h; rfl

theorem notSeq_up (v : Option Int) : NotSeq (up v) := by cases v <;> exact trivial

theorem fr1_ok (a : Int) : FrOk (⟨[.atom a], rfl⟩ : Frame Int 1) (envOf [some a]) := by
  intro ⟨i, hi⟩
  have : i = 0 := by omega
  subst this; exact ⟨rfl, a, rfl⟩
theorem fr2_ok (a b : Int) : FrOk (⟨[.atom a, .atom b], rfl⟩ : Frame Int 2) (envOf [some a, some b]) := by
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with h | h <;> subst h
  · exact ⟨rfl, a, rfl⟩
  · exact ⟨rfl, b, rfl⟩

/-- **橋 2**: 燃料 `k` で止まり、実引数の根に関数が残らないなら、`sem2` の答えは設計者の大きい歩みの答え(再帰を含む) -/
theorem trE2_eval (ar : Nat → Nat) (body : Nat → E)
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f) :
    ∀ (k : Nat) (n : Nat) (fr : Frame Int n) (ρ : Nat → Option Int), FrOk fr ρ →
      ∀ e : E, e.lits2 → e.arOk ar → e.maxVar ≤ n → TermH (ΦF body k) (DomH body k) ρ e →
        Eval (trP ar body) fr (trE2 n e) (up (sem2 (ΦF body k) ρ e)) ∧
        (RootV (ΦF body k) ρ e → RootOk (trP ar body) fr (trE2 n e)) := by
  intro k
  induction k with
  | zero | succ k ihk =>
    all_goals
    intro n fr ρ hf e
    induction e with
    | lit z =>
        intro hl _ _ _
        have h' : -M ≤ z ∧ z ≤ M := hl
        refine ⟨?_, fun _ => RootOk.lit z⟩
        have h : ∀ Φ, sem2 Φ ρ (.lit z) = some z := by intro Φ; simp [sem2, clamp, h']
        rw [h]; exact Eval.lit z
    | var j =>
        intro _ _ hv _
        have hj : j < n := hv
        obtain ⟨h1, z, hz⟩ := hf ⟨j, hj⟩
        have h : ∀ Φ, up (sem2 Φ ρ (.var j)) = some (fr.get ⟨j, hj⟩) := by
          intro Φ; simp only [sem2]; show up (ρ j) = _; rw [h1, hz]; rfl
        rw [h]; simp only [trE2, hj, dite_true]
        exact ⟨Eval.var _, fun _ => RootOk.var _⟩
    | op o l r il ir =>
        intro hl ha hv ht
        simp only [E.maxVar] at hv
        exact ⟨Eval.prim (il hl.1 ha.1 (by omega) ht.1).1 (ir hl.2 ha.2 (by omega) ht.2).1
          (by simp only [liftOp, low_up, sem2]), fun _ => RootOk.prim _ _ _⟩
    | neg e i =>
        intro hl ha hv ht
        exact ⟨Eval.prim (i hl ha hv ht).1 (Eval.lit 0) (by simp only [liftOp, low_up, sem2]), fun _ => RootOk.prim _ _ _⟩
    | cmp c l r il ir =>
        intro hl ha hv ht
        simp only [E.maxVar] at hv
        exact ⟨Eval.prim (il hl.1 ha.1 (by omega) ht.1).1 (ir hl.2 ha.2 (by omega) ht.2).1
          (by simp only [liftOp, low_up, sem2]), fun _ => RootOk.prim _ _ _⟩
    | call1 f a i =>
        intro hl ha hv ht
        have hF := trP_at ar body f 1 ha.1
        obtain ⟨ea, ra⟩ := i hl ha.2 hv ht.1
        have hA : EvalArgs (trP ar body) f fr [trE2 n a] [up (sem2 (ΦF body _) ρ a)] :=
          .cons ea (notSeq_up _) (ra ht.2.1) .nil
        have hD := ht.2.2
        constructor
        · simp only [sem2, trE2]
          cases h : sem2 (ΦF body _) ρ a with
          | none => rw [h] at hA; exact short_as _ hF hA rfl
          | some z =>
              rw [h] at hA hD
              have hd := hD (by simp)
              first
                | exact hd.elim
                | (have hbd := (ihk 1 ⟨[.atom z], rfl⟩ (envOf [some z]) (fr1_ok z) (body f) (hb f).1 (hb f).2.1 (ha.1 ▸ (hb f).2.2) hd).1
                   exact call_as _ hF hA rfl (.expr hbd))
        · intro hr
          simp only [RootV] at hr
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hr
          rw [hz] at hA
          exact root_as _ hF hA (by simp) rfl
    | call2 f a b i j =>
        intro hl ha hv ht
        simp only [E.maxVar] at hv
        have hF := trP_at ar body f 2 ha.1
        obtain ⟨ea, ra⟩ := i hl.1 ha.2.1 (by omega) ht.1
        obtain ⟨eb, rb⟩ := j hl.2 ha.2.2 (by omega) ht.2.1
        have hA : EvalArgs (trP ar body) f fr [trE2 n a, trE2 n b] [up (sem2 (ΦF body _) ρ a), up (sem2 (ΦF body _) ρ b)] :=
          .cons ea (notSeq_up _) (ra ht.2.2.1) (.cons eb (notSeq_up _) (rb ht.2.2.2.1) .nil)
        have hD := ht.2.2.2.2
        constructor
        · simp only [sem2, trE2]
          cases h : sem2 (ΦF body _) ρ a with
          | none =>
              rw [h] at hA
              cases h2 : sem2 (ΦF body _) ρ b <;> (rw [h2] at hA; exact short_as _ hF hA rfl)
          | some z =>
              cases h2 : sem2 (ΦF body _) ρ b with
              | none => rw [h, h2] at hA; exact short_as _ hF hA rfl
              | some y =>
                rw [h, h2] at hA hD
                have hd := hD (by simp)
                first
                  | exact hd.elim
                  | (have hbd := (ihk 2 ⟨[.atom z, .atom y], rfl⟩ (envOf [some z, some y]) (fr2_ok z y) (body f) (hb f).1 (hb f).2.1 (ha.1 ▸ (hb f).2.2) hd).1
                     exact call_as _ hF hA rfl (.expr hbd))
        · intro hr
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hr.1
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hr.2
          rw [hz, hy] at hA
          exact root_as _ hF hA (by simp) rfl
    | _ => intro hl; exact hl.elim

/-- **橋 3**: 呼び(再帰を含む)のある式の命令列の答えは、設計者の大きい歩みの答え -/
theorem compileS2_designer (ar tgt : Nat → Nat) (body : Nat → E) (P : Array I2)
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcodeG (ar f) (compileS2 novR (ar f) tgt (tgt f + 1 + ar f) 0 (body f)))[k]? = some x → P[tgt f + k]? = some x)
    (k n : Nat) (fr : Frame Int n) (ρ : Nat → Option Int) (hf : FrOk fr ρ) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z)
    (e : E) (he : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ n) (ht : TermH (ΦF body k) (DomH body k) ρ e)
    (a d : Nat) (s : St) (hs : s.pc = a) (hm : ∀ j < n, s.m j = encode (ρ j))
    (hC : ∀ i x, (compileS2 novR n tgt a d e)[i]? = some x → P[a + i]? = some x) :
    ∃ s' r, Steps2 P s s' ∧ s'.pc = a + (compileS2 novR n tgt a d e).size ∧
      Eval (trP ar body) fr (trE2 n e) r ∧ up (decode (s'.r 0)) = r := by
  obtain ⟨s', h, p, r, _, _⟩ := compileS2_fuel_ok novR (fun Φ => novR_sound2 Φ) body ar tgt P hb hP k ρ hρ hvs n e he har hv a d
    s hs hm hC (termH_term _ _ _ (domH_domF body k) _ _ ht)
  refine ⟨s', _, h, p, (trE2_eval ar body hb k n fr ρ hf e he har hv ht).1, ?_⟩
  rw [r, decode_encode _ (sem2_inR _ (ΦF_inR body (fun f => (hb f).1) k) ρ hρ e he)]

/-! ## 実例: `sm : x ? x + (sm ((x - 1) > 0))`、`sm 3` = 6 -/

def smBody : Nat → E := fun _ => .op .add (.var 0) (.call1 0 (.cmp .gt (.op .sub (.var 0) (.lit 1)) (.lit 0)))
def smF : Array I2 := fcodeG 1 (compileS2 novR 1 (fun _ => 0) 2 0 (smBody 0))
def smCall : E := .call1 0 (.lit 3)
def smP : Array I2 := smF ++ compileS2 novR 0 (fun _ => 0) smF.size 0 smCall

theorem sm_term : TermH (ΦF smBody 4) (DomH smBody 4) (fun _ => some 0) smCall := by
  simp [smCall, TermH, DomH, smBody, RootV, sem2, ΦF, envOf, arith, arithInt, cmpSem, CmpOp.holds, clamp, M]

theorem sm_bridge : ∃ s' r, Steps2 smP { st3 with pc := smF.size } s' ∧
    Eval (trP (fun _ => 1) smBody) ⟨[], rfl⟩ (.call 0 [.lit 3]) r ∧ up (decode (s'.r 0)) = r ∧ r = some (.atom 6) := by
  have hb : ∀ f, (smBody f).lits2 ∧ (smBody f).arOk (fun _ => 1) ∧ (smBody f).maxVar ≤ 1 := by
    intro f; refine ⟨?_, ?_, ?_⟩ <;> simp [smBody, E.lits2, E.arOk, E.maxVar, M]
  have hf : FrOk (⟨[], rfl⟩ : Frame Int 0) (fun _ => some 0) := fun i => i.elim0
  have h3 : smCall.lits2 := by simp [smCall, E.lits2, M]
  have h4 : smCall.arOk (fun _ => 1) := by simp [smCall, E.arOk]
  obtain ⟨s', r, h, _, he, hr⟩ := compileS2_designer (fun _ => 1) (fun _ => 0) smBody smP hb
    (by intro f k x hx
        have hx' : smF[k]? = some x := hx
        have hk : k < smF.size := by
          rcases Nat.lt_or_ge k smF.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at hx'; cases hx'
        rw [Nat.zero_add]; unfold smP; rw [Array.getElem?_append_left hk]; exact hx')
    4 0 ⟨[], rfl⟩ (fun _ => some 0) hf (by intro j z h; cases h; unfold M; omega) (fun _ => ⟨0, rfl⟩)
    smCall h3 h4 (by decide) sm_term smF.size 0 { st3 with pc := smF.size } rfl (by intro j hj; omega)
    (by intro i x hx; unfold smP; rw [Array.getElem?_append_right (by omega)]; simpa using hx)
  have e6 := (trE2_eval (fun _ => 1) smBody hb 4 0 ⟨[], rfl⟩ (fun _ => some 0) hf smCall h3 h4 (by decide) sm_term).1
  have h6 : sem2 (ΦF smBody 4) (fun _ => some 0) smCall = some 6 := by
    simp [smCall, smBody, sem2, ΦF, envOf, arith, arithInt, cmpSem, CmpOp.holds, callSem, clamp, M]
  rw [h6] at e6
  exact ⟨s', r, h, he, hr, eval_det he _ e6⟩

end SignLink

#print axioms SignLink.trE2_eval
#print axioms SignLink.compileS2_designer
#print axioms SignLink.sm_bridge
