import SirZPC
/-!
# 既定の形(最小値を対で運ぶ)の、関数の表と再帰(SirZPF、2027-01-01)

`SirZPE`・`SirZPC` は、呼び先が約束どおりに答えること(`EnvOk`)を前提に、呼ぶ側の正しさを示した。ここでは、その約束が、翻訳したどの関数でも成り立つことを示す。

  * 末尾の呼び(`compT`・`compVT`・`compWT`): 自分への末尾の呼びは仮引数の枠を書き換えて本体の頭へ戻り(輪)、ほかの関数への末尾の呼びはフレームを戻して飛ぶ。
  * 表の検査(`chkTab`・`chkCalls`): 処理系が決めた性質(`!_` になりうるか・答えの範囲・対で返すか・仮引数の範囲)が本体と矛盾しないかを、1 段だけ見る。表の求め方は信用しない。
  * `spec`: 機械の出てこない、プログラムの意味(呼びの深さごと)。`lev`: 機械の実行(呼びと輪の 1 回りを段に数える)。
  * `run_ok`・`run_list`: 検査を通ったプログラムでは、止まる実引数で呼べば、どの関数も仕様の答えを約束の読み方で置いて戻る。
今の `sign_asm.py` の出力との照合と、処理系の決めた表が検査を通ることは `test_sirzpf_lean.py`。実際の配置の機械へのつなぎは `SirZPG.lean`。
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SirZP
open SirZT

/-! ## 末尾の呼びの翻訳 -/

section Code
variable [Att]

/-- 実引数 1 つを x9 へ(字面は直に) -/
def ld9 (base d : Nat) : E → I
  | .lit n => .movi 9 n
  | _ => .ldr 9 (base + d)
/-- 自分への末尾の呼び: 求めた実引数を、仮引数の枠 `j`… へ写す -/
def copyA (base : Nat) : Nat → Nat → E → List H
  | j, d, .acons a r => [h (ld9 base d a), h (.str 9 j)] ++ copyA base (j + 1) (d + 1) r
  | _, _, _ => []
/-- 末尾の呼びの、呼び全体が `!_` の時の答え -/
def unitT : List H := [h (.movz 0)] ++ (if Att.me then [.j (.mov0 17)] else [])
/-- 末尾の呼びにするか: 自分へは輪、ほかの関数へは飛び。答えを対で返す関数から、対で返さない関数へは飛ばない -/
def isTail (f : Nat) : Bool := f = Att.slf || !(Att.me && !Att.pr f)
/-- 末尾の呼び。`n` は、この並びの後ろに残る命令の数 -/
def compT (Γ : Ctx) (base d n f : Nat) (as : E) : List H :=
  let U : List H := if anyU Γ f 0 as then unitT else []
  let J : List H := if f = Att.slf then copyA base 0 d as ++ [.loop (U.length + n)] else loadA base 0 d as ++ [.tail f (U.length + n)]
  let C : List H := (if anyL Γ f 0 as then [h (.movz 13)] else []) ++ chkA Γ base f 0 d J.length as
  compA Γ base f 0 d (C.length + J.length) as ++ (C ++ (J ++ U))

/-- `&`・`|` でない式の、末尾での出し方: 末尾の呼びになれるなら飛ぶ -/
def lfT (Γ : Ctx) (base d n : Nat) (a : Bool) : E → List H
  | .callN f as => if isTail f then compT Γ base d n f as else compP Γ base a d (.callN f as)
  | e => compP Γ base a d e
/-- 枝の値(末尾の呼びを含む)。`c & v`・`a | b` の選ばれた側の呼びも、末尾の呼びになる -/
def compVT (Γ : Ctx) (base d n : Nat) (aw : Bool) (e : E) : List H :=
  tB (lfT Γ base d) Γ base d ((mkV Γ aw e).length + n) (aw && imay Γ e) e ++ mkV Γ aw e

/-- 枝(末尾の呼びを含む)。`n` は、この並びの後ろに残る、関数の終わりまでの命令の数。入れ子の内側の末尾の呼びも、関数の終わりへ直に飛ぶ -/
def compWT (base d : Nat) : Nat → Bool → Ctx → Rows → List H
  | _, aw, _, .nil => [h (.movz 0)] ++ ((if Att.me || aw then [.j (.mov0 17)] else []) ++ (if aw then [.j (.mov0 17)] else []))
  | n, aw, Γ, .dflt e => compVT Γ base d n aw e
  | n, aw, Γ, .row c v rest =>
      let Γt := cuP Γ c true
      let S : List H := if aw && !imayV Γt v then [.j (markV Γt v)] else []
      let R := compWT base d n aw (cuP Γ c false) rest
      let V := compWT base d (S.length + (R.length + 1 + n)) (aw && imayV Γt v) Γt v ++ S
      compQ Γ base d (V.length + 1) c ++ (V ++ ([h (.b (R.length + 1))] ++ R))

/-- 仮引数を枠へ置く -/
def prolog (n : Nat) : List H := (List.range n).map fun i => h (.str i i)
/-- 関数の本体: 仮引数 n 個・仮引数の範囲 Γ -/
def bodyF (n : Nat) (Γ : Ctx) (R : Rows) : List H := compWT n 0 0 (rootAwR Γ R) Γ R

/-! ## 性質の表の検査

処理系が決めた性質の表(`Att`)と仮引数の範囲が、関数の本体と矛盾しないかを、1 段だけ見る。表の求め方(不動点)は信用しない。 -/

/-- 範囲 `a` と `b` の中では、比べが決して成り立たないか -/
def never (c : CmpOp) (a b : Int × Int) : Bool := match c with
  | .lt => decide (b.2 ≤ a.1) | .le => decide (b.2 < a.1) | .gt => decide (a.2 ≤ b.1) | .ge => decide (a.2 < b.1)
  | .eq => decide (b.2 < a.1) || decide (a.2 < b.1)
/-- 値なら入る範囲。溢れないと分かる時は、細かい方(`rng`) -/
def valR (Γ : Ctx) (e : E) : Option (Int × Int) := match rng Γ e with
  | some r => some r
  | none => match e with
    | .op o l r => if !mu Γ l && !mu Γ r then (match rngOp o (sqV l r) (an Γ l).1 (an Γ r).1 with | some q => some q | none => (an Γ e).1) else (an Γ e).1
    | _ => (an Γ e).1
/-- 比べが必ず成り立つか(両方が必ず値で、範囲から分かる) -/
def sureC (Γ : Ctx) (c : CmpOp) (l r : E) : Bool := !mu Γ l && !mu Γ r && (match valR Γ l, valR Γ r with
      | some a, some b => (match negC c with | some o => never o a b | none => decide (a.1 = b.2 ∧ a.2 = b.1)) | _, _ => false)
def deadC (Γ : Ctx) (c : CmpOp) (l r : E) : Bool := match valR Γ l, valR Γ r with | some a, some b => never c a b | _, _ => true
def deadH (Γ : Ctx) : E → List (CmpOp × E) → Bool
  | _, [] => false
  | p, (o, e) :: xs => deadC Γ o p e || deadH Γ e xs
def sureH (Γ : Ctx) : E → List (CmpOp × E) → Bool
  | _, [] => true
  | p, (o, e) :: xs => sureC Γ o p e && sureH Γ e xs
/-- 条件が決して成り立たないか -/
def deadQ (Γ : Ctx) : Cn → Bool
  | .val (.cmp c l r) => deadC Γ c l r
  | .val e => (valR Γ e).isNone
  | .ne l r => match valR Γ l, valR Γ r with | none, none => true | some a, some b => !mu Γ l && !mu Γ r && decide (a.1 = b.2 ∧ a.2 = b.1) | _, _ => false
  | .ch l xs => deadH Γ l xs
  | .and a b => deadQ Γ a || deadQ Γ b
  | .or a b => deadQ Γ a && deadQ Γ b
/-- 条件が必ず成り立つか -/
def sureQ (Γ : Ctx) : Cn → Bool
  | .val (.cmp c l r) => sureC Γ c l r
  | .val e => !mu Γ e
  | .ne l r => (!mu Γ l || !mu Γ r) && (match valR Γ l, valR Γ r with | some a, some b => never .eq a b | _, _ => true)
  | .ch l xs => sureH Γ l xs
  | .and a b => sureQ Γ a && sureQ Γ b
  | .or a b => sureQ Γ a || sureQ Γ b

/-- どの枝の値も、その行の条件で絞った範囲の中で `p` を満たすか(当たる行が無い道は `q`)。決して当たらない行は見ない -/
def allR (p : Ctx → E → Bool) (q : Bool) : Ctx → Rows → Bool
  | _, .nil => q
  | Γ, .dflt e => p Γ e
  | Γ, .row c v rest => (deadQ Γ c || allR p q (cuP Γ c true) v) && (sureQ Γ c || allR p q (cuP Γ c false) rest)
/-- 範囲 `r` が `q` に入るか(`r` が none なら、値は無い) -/
def sub (r q : Option (Int × Int)) : Bool := match r, q with
  | none, _ => true
  | some r, some q => decide (q.1 ≤ r.1) && decide (r.2 ≤ q.2)
  | some _, none => false
/-- 答えの性質の検査 -/
def chkRet (f : Nat) (Γ : Ctx) (R : Rows) : Bool :=
  ((Att.rm f && !(Att.w1 f && !Att.pr f)) || allR (fun Γ e => !mu Γ e) false Γ R) &&
  (Att.pr f || Att.w1 f || allR (fun Γ e => match valR Γ e with | none => true | some r => decide (MINI < r.1)) true Γ R) &&
  allR (fun Γ e => sub (valR Γ e) (Att.rg f)) true Γ R &&
  (match Att.rg f with | none => true | some r => decide (MINI ≤ r.1 ∧ r.1 ≤ M ∧ MINI ≤ r.2 ∧ r.2 ≤ M))
/-- 実引数の範囲が、呼び先の仮引数の範囲 `G` に入るか -/
def fits (Γ G : Ctx) : Nat → E → Bool
  | i, .acons a r => (match G i with | none => true | some q => sub (valR Γ a) (some q)) && fits Γ G (i + 1) r
  | _, _ => true
/-- 決して値にならない実引数があるか(あれば呼び先は走らない) -/
def someNone (Γ : Ctx) : E → Bool
  | .acons a r => (valR Γ a).isNone || someNone Γ r
  | _ => false
/-- 式の検査: 字面は値域の中、名前は仮引数、呼びは口の数が合い、実引数が仮引数の範囲に入る -/
def okE (ar : Nat → Nat) (G : Nat → Ctx) (base : Nat) (Γ : Ctx) : E → Bool
  | .lit n => decide (0 ≤ n ∧ n ≤ M)
  | .var k => decide (k < base)
  | .neg a => okE ar G base Γ a
  | .sh _ _ e | .rf _ _ e => okE ar G base Γ e
  | .ch3 _ _ a b e => okE ar G base Γ a && (okE ar G base Γ b && okE ar G base Γ e)
  | .op _ l r | .cmp _ l r | .neV l r | .sel l r | .alt l r => okE ar G base Γ l && okE ar G base Γ r
  | .callN f as => okE ar G base Γ as && decide (lenA as = ar f ∧ lenA as ≤ 8) && (someNone Γ as || fits Γ (G f) 0 as)
  | .acons a r => okE ar G base Γ a && okE ar G base Γ r
  | .anil => true
def okH (ar : Nat → Nat) (G : Nat → Ctx) (base : Nat) (Γ : Ctx) (xs : List (CmpOp × E)) : Bool := xs.all fun x => okE ar G base Γ x.2
def okQ (ar : Nat → Nat) (G : Nat → Ctx) (base : Nat) (Γ : Ctx) : Cn → Bool
  | .val (.cmp _ l r) => okE ar G base Γ l && okE ar G base Γ r
  | .val e => okE ar G base Γ e
  | .ne l r => okE ar G base Γ l && okE ar G base Γ r
  | .ch l xs => okE ar G base Γ l && okH ar G base Γ xs
  | .and a b | .or a b => okQ ar G base Γ a && okQ ar G base Γ b
def okR (ar : Nat → Nat) (G : Nat → Ctx) (base : Nat) : Ctx → Rows → Bool
  | _, .nil => true
  | Γ, .dflt e => okE ar G base Γ e
  | Γ, .row c v rest => okQ ar G base Γ c && (deadQ Γ c || okR ar G base (cuP Γ c true) v) && (sureQ Γ c || okR ar G base (cuP Γ c false) rest)
end Code

/-! ## 末尾の呼びの翻訳の正しさ -/

section Body
variable [Att] [Env] [EnvOk]

omit [Att] [Env] [EnvOk] in
theorem loadA_ld (base : Nat) (as : E) : ∀ i d, (loadA base i d as).all (fun x => !isLd x) = true := by
  induction as with
  | acons a r _ ih => intro i d; simp only [loadA, List.all_cons, ih]; rfl
  | _ => intro i d; rfl
omit [Att] [EnvOk] in
theorem semA_len {m : Nat → W} (as : E) : ∀ vs, semA m as = some vs → vs.length = lenA as := by
  induction as with
  | acons a r _ ihr =>
    intro vs h; simp only [semA] at h; split at h
    · rename_i x xs _ hx; cases h; simp only [List.length_cons, lenA, ihr _ hx]
    · cases h
  | anil => intro vs h; cases h; rfl
  | _ => intro vs h; cases h

omit [Att] [EnvOk] in
theorem copyA_ok {m : Nat → W} {base : Nat} (as : E) : ∀ (j d : Nat) (s : St), wfL base m as → Sv m base s.m d as → j + lenA as ≤ base →
    WP (copyA base j d as) 0 s False (fun k t => k = 0 ∧ (∀ i, i < j → t.m i = s.m i) ∧
      ∃ vs, semA m as = some vs ∧ ∀ i (h : i < vs.length), (t.m (j + i)).toInt = vs[i]) := by
  induction as with
  | acons a r _ ihr =>
    intro j d s hw hs hj
    simp only [lenA] at hj
    have hsv : ∀ (u : Nat → W) (e : E) (d' : Nat), (∀ i, base ≤ i → u i = s.m i) → Sv m base s.m d' e → Sv m base u d' e := by
      intro u e; induction e with
      | acons a r _ ih => intro d' hu h; exact ⟨fun hl => by rw [hu _ (by omega)]; exact h.1 hl, ih _ hu h.2⟩
      | _ => intro d' _ _; trivial
    have hL : copyA base j d (.acons a r) = [SirZP.h (ld9 base d a), SirZP.h (.str 9 j)] ++ copyA base (j + 1) (d + 1) r := rfl
    generalize hI : ld9 base d a = ins at hL
    have hone : ∃ u, actH (SirZP.h ins) s = some (0, u) ∧ u.m = s.m ∧ semE m a = some (u.r 9).toInt := by
      by_cases hl : ∃ n, a = .lit n
      · obtain ⟨n, rfl⟩ := hl
        simp only [ld9] at hI; subst hI
        have h1 : 0 ≤ n := hw.1.1; have h2 : n ≤ M := hw.1.2
        exact ⟨_, rfl, rfl, by simp only [semE, stepJ, step, St.set, ite_true]; rw [toInt_ofInt' n (by unfold M at h2; omega)]⟩
      · have h1 := hs.1 (by cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ hl)
        have he : ld9 base d a = .ldr 9 (base + d) := by cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ hl
        rw [he] at hI; subst hI
        exact ⟨_, rfl, rfl, by simp only [stepJ, step, St.set, ite_true]; exact h1⟩
    obtain ⟨u, e1, um, e2⟩ := hone
    generalize hx : u.r 9 = x at e2
    rw [hL]
    apply WP.append
    have hw1 : WP [SirZP.h ins, SirZP.h (.str 9 j)] 0 s False (fun k t => k = 0 ∧ (∀ i, i ≠ j → t.m i = s.m i) ∧ t.m j = x) := by
      refine WP.append (a := [SirZP.h ins]) (wp_act e1 (wp_act rfl ?_))
      exact ⟨rfl, fun i hi => by simp [stepJ, step, hi, um], by simp [stepJ, step, hx]⟩
    refine WP.mono hw1 id ?_
    rintro k t ⟨rfl, tm, tj⟩
    refine WP.mono (ihr (j + 1) (d + 1) t hw.2 (hsv t.m r (d + 1) (fun i hi => tm i (by omega)) hs.2) (by omega)) id ?_
    rintro k t' ⟨rfl, tm', vs, hv, hi⟩
    refine ⟨rfl, fun i h => by rw [tm' i (by omega), tm i (by omega)], x.toInt :: vs, by simp only [semA, e2, hv], ?_⟩
    intro i h
    cases i with
    | zero => simp only [Nat.add_zero, List.getElem_cons_zero]; rw [tm' j (by omega), tj]
    | succ i => simp only [List.getElem_cons_succ]; rw [← hi i (by simpa using h), show j + (i + 1) = j + 1 + i by omega]
  | anil => intro j d s _ _ _; exact ⟨rfl, fun _ _ => rfl, [], rfl, fun i h => by simp at h⟩
  | _ => intro j d s hw; exact hw.elim

/-- 関数の終わりでの答えの置き方: 対で返す関数なら対の読み、そうでなければ、対・値・1 語の読みのどれか -/
def Good (v : Option Int) (x fl : W) : Prop :=
  if Att.me then decodeP x fl = v else (decodeP x fl = v ∨ v = some x.toInt ∨ decode x = v)

/-- 自分の本体の頭へ戻る輪の約束 -/
def LoopOk (base : Nat) : Prop := ∀ vs (s : St), Env.Dom Att.slf vs → vs.length = base ∧ Env.LD vs ∧ ((∀ i (h : i < vs.length), (s.m i).toInt = vs[i]) →
  match Env.L s with
  | none => Env.Bad Att.slf vs
  | some t => Good (Env.Φ Att.slf vs) (t.r 0) (t.r 17))

theorem compT_ok {Γ : Ctx} {base d n f : Nat} {as : E} {s : St} (hL : LoopOk base) (hΓ : GSP base s.m Γ) (hw : wfA base s.m (.callN f as)) (ht : isTail f = true) :
    WP (compT Γ base d n f as) 0 s (Hit s.m (.callN f as)) (fun k t => (k = n ∧ Good (semE s.m (.callN f as)) (t.r 0) (t.r 17)) ∨
      (k = 0 ∧ semA s.m as = none ∧ t.r 0 = NICHE ∧ (Att.me = true → t.r 17 = 0#64))) := by
  unfold compT; simp only
  generalize hU : (if anyU Γ f 0 as = true then unitT else []) = U
  generalize hJ : (if f = Att.slf then copyA base 0 d as ++ [.loop (U.length + n)] else loadA base 0 d as ++ [.tail f (U.length + n)] : List H) = J
  generalize hC : ((if anyL Γ f 0 as = true then [h (.movz 13)] else []) ++ chkA Γ base f 0 d J.length as : List H) = C
  -- 「呼び全体が `!_`」
  have unit : ∀ t : St, semA s.m as = none → anyU Γ f 0 as = true →
      WP U 0 t (Hit s.m (.callN f as)) (fun k t => (k = n ∧ Good (semE s.m (.callN f as)) (t.r 0) (t.r 17)) ∨
        (k = 0 ∧ semA s.m as = none ∧ t.r 0 = NICHE ∧ (Att.me = true → t.r 17 = 0#64))) := by
    intro t hn hu
    rw [← hU, ite_eq_left hu]; unfold unitT
    cases hm : Att.me
    · exact Or.inr ⟨rfl, hn, by simp [stepJ, step, St.set], fun h => by cases h⟩
    · exact Or.inr ⟨rfl, hn, by simp [stepJ, step, St.set], fun _ => by simp [stepJ, step, St.set]⟩
  apply WP.append
  refine WP.mono ((compB_ok base as).2 f 0 d _ s hΓ hw.1) Or.inl ?_
  rintro k t ⟨tm, ⟨rfl, hs⟩ | ⟨rfl, hn, hu⟩⟩
  · apply WP.append
    rw [← hC]; apply WP.append
    have h13 : WP (if anyL Γ f 0 as = true then [h (.movz 13)] else []) 0 t (Hit s.m (.callN f as)) (fun k u => k = 0 ∧ u.m = t.m ∧ (anyL Γ f 0 as = true → u.r 13 = NICHE)) := by
      cases anyL Γ f 0 as
      · exact ⟨rfl, rfl, fun h => by cases h⟩
      · exact ⟨rfl, rfl, fun _ => by simp [stepJ, step, St.set]⟩
    refine WP.mono h13 id ?_
    rintro k u ⟨rfl, um, u13⟩
    refine WP.mono (chkA_ok _ as 0 d u (by rw [um]; exact hs) u13) False.elim ?_
    rintro k w ⟨wm, ⟨rfl, hv⟩ | ⟨rfl, hn, hu⟩⟩
    · have hv : Sv s.m base w.m d as := by rw [wm]; exact hv
      apply WP.append
      rw [← hJ]
      by_cases hf : f = Att.slf
      · subst hf; rw [ite_eq_left rfl]
        -- 自分へ: 仮引数の枠を書き換えて、頭へ
        obtain ⟨vs0, hvs0⟩ : ∃ vs, semA s.m as = some vs := by
          have := ((loadA_ok as 0 d w hw.1 hv).plain (loadA_ld base as 0 d)).sound
          split at this
          · exact this.elim
          · obtain ⟨-, -, -, vs, h, -⟩ := this; exact ⟨vs, h⟩
        have hd := hw.2.2 vs0 hvs0
        have hlen : lenA as = base := by rw [← semA_len as vs0 hvs0]; exact (hL vs0 w hd).1
        apply WP.append
        refine WP.mono (copyA_ok as 0 d w hw.1 hv (by omega)) False.elim ?_
        rintro k y ⟨rfl, -, vs, hvs, hi⟩
        rw [hvs0] at hvs; cases hvs
        have hse : semE s.m (.callN Att.slf as) = Env.Φ Att.slf vs0 := by simp only [semE, hvs0]
        have hr : ∀ i (h : i < vs0.length), (y.m i).toInt = vs0[i] := fun i h => by have := hi i h; rwa [Nat.zero_add] at this
        have hc := (hL vs0 y hd).2.2 hr
        refine ⟨⟨vs0, (hL vs0 y hd).2.1, hr⟩, ?_⟩
        cases hK : Env.L y with
        | none => rw [hK] at hc; exact Or.inr ⟨vs0, hvs0, Or.inl hc⟩
        | some z =>
          rw [hK] at hc
          show WP U (U.length + n) z _ _
          exact WP.skip (k := n) (by omega) (Or.inl ⟨rfl, by rw [hse]; exact hc⟩)
      · rw [ite_eq_right hf]
        -- ほかの関数へ
        apply WP.append
        refine WP.mono (loadA_ok as 0 d w hw.1 hv) False.elim ?_
        rintro k y ⟨rfl, ym, -, vs, hvs, hj⟩
        have hse : semE s.m (.callN f as) = Env.Φ f vs := by simp only [semE, hvs]
        have hr : ∀ i (h : i < vs.length), (y.r i).toInt = vs[i] := fun i hi => by have := hj i hi; rwa [Nat.zero_add] at this
        have hc := EnvOk.call f vs y (hw.2.2 vs hvs) hr
        refine ⟨⟨vs, hw.2.2 vs hvs, hr⟩, ?_⟩
        cases hK : Env.K f y with
        | none => rw [hK] at hc; exact Or.inr ⟨vs, hvs, Or.inl hc⟩
        | some z =>
          rw [hK] at hc
          show WP U (U.length + n) z _ _
          refine WP.skip (k := n) (by omega) (Or.inl ⟨rfl, ?_⟩)
          rw [hse]; have ha := hc.2; unfold AnsK at ha; unfold Good
          have hp : Att.me = true → Att.pr f = true := by
            intro h; simp only [isTail, hf, h, decide_false, Bool.false_or, Bool.true_and, Bool.not_not] at ht; exact ht
          cases hm : Att.me
          · simp only [Bool.false_eq_true, ite_false]
            split at ha
            · exact Or.inl ha
            · split at ha
              · exact Or.inr (Or.inl ha)
              · exact Or.inr (Or.inr ha)
          · rw [hp hm] at ha; exact ha
    · apply WP.append
      exact WP.skip (k := 0) rfl (unit w hn hu)
  · apply WP.append
    refine WP.skip (k := J.length) rfl ?_
    apply WP.append
    exact WP.skip (k := 0) rfl (unit t hn hu)

omit [Env] [EnvOk] in
theorem good_rp {aw : Bool} {v : Option Int} {x fl : W} (h1 : Att.me = true → aw = true) (h : RP aw v x fl) : Good v x fl := by
  unfold Good; cases hm : Att.me
  · simp only [Bool.false_eq_true, ite_false]
    cases aw
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rw [h1 hm] at h; exact h

/-- 選ぶ演算でない式。対で出すなら、末尾の呼びの検査 `tailCk` を通ること -/
theorem lfT_ok {Γ : Ctx} {base d : Nat} (hL : LoopOk base) (n : Nat) (a : Bool) (e : E) (s : St) (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) (hC : a = true → imay Γ e = true ∧ tailCk Γ e = true) :
    WP (lfT Γ base d n a e) 0 s (Hit s.m e) (QT Good False (PostE Γ a e (semE s.m e)) (base + d) n s.m (semE s.m e)) := by
  have plain : WP (compP Γ base a d e) 0 s (Hit s.m e) (QT Good False (PostE Γ a e (semE s.m e)) (base + d) n s.m (semE s.m e)) :=
    WP.mono (compP_ok base e a d s hΓ hw) id (fun k t h => Or.inr ⟨h.1, False.elim, h.2.2⟩)
  cases e with
  | callN f as =>
    simp only [lfT]
    cases ht : isTail f
    · simp only [Bool.false_eq_true, ite_false]; exact plain
    · simp only [ite_true]
      refine WP.mono (compT_ok hL hΓ hw ht) id ?_
      rintro k t (⟨rfl, hg⟩ | ⟨rfl, hs, h0, h17⟩)
      · exact Or.inl ⟨rfl, hg⟩
      · have hse : semE s.m (.callN f as) = none := by simp only [semE, hs]
        have hmu : mu Γ (.callN f as) = true := by
          cases h : mu Γ (.callN f as)
          · obtain ⟨z, hz⟩ := (an_ok hΓ hw).2 h; rw [hse] at hz; cases hz
          · rfl
        refine Or.inr ⟨rfl, False.elim, ?_⟩
        rw [hse]; simp only [PostE, hmu, ite_true]
        cases a
        · simp [decode, h0]
        · cases imay Γ (.callN f as)
          · simp [decode, h0]
          · have hme : Att.me = true := by
              obtain ⟨h1, h2⟩ := hC rfl
              simpa [tailCk, h1, hmu] using h2
            simp [decodeP, h0, h17 hme]
  | _ => exact plain

/-- 枝の値: 並びの後ろへ流れるか(k = 0)、末尾の呼びで関数の終わりへ飛ぶ(k = n) -/
theorem compVT_ok {Γ : Ctx} {base d n : Nat} {aw m : Bool} {e : E} {s : St} (hL : LoopOk base) (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) (hn : ckW aw m Γ (.dflt e) = true) :
    WP (compVT Γ base d n aw e) 0 s (Hit s.m e) (fun k t => (k = n ∧ Good (semE s.m e) (t.r 0) (t.r 17)) ∨ (k = 0 ∧ PW aw m (semE s.m e) (t.r 0) (t.r 17))) := by
  have h := side_ok (G := Good) (fr := False) (n := n) (a := aw) hΓ hw
    (tB_ok (C := fun a e => a = true → imay Γ e = true ∧ tailCk Γ e = true) (lf := lfT Γ base d)
      (fun n a e s _ h1 h2 h3 => lfT_ok hL n a e s h1 h2 h3)
      (fun a c v h hq => by obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ hq; exact ⟨h2, (h h1).2⟩)
      (fun a x b h hq => by
        obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ hq
        have h3 := (h h1).2
        refine ⟨h2, ?_⟩
        cases x with
        | sel c v => simp only [tailCk, Bool.and_eq_true] at h3; exact h3.2
        | _ => exact h3)
      (fun a c v b hm h hq => by
        obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ hq
        have h3 := (h h1).2
        simp only [tailCk, hm, Bool.false_or, Bool.and_eq_true] at h3
        exact ⟨h2, h3.1⟩) e ((mkV Γ aw e).length + n) (aw && imay Γ e) s hΓ hw
      (fun h => by
        obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ h
        subst h1; exact ⟨h2, by simpa [ckW, h2] using hn⟩)
      (fun h hs => by
        cases aw
        · have h1 : ((if m then mu Γ e || nomin Γ e else !mu Γ e) && (!isS e || !imay Γ e)) = true := hn
          have := (Bool.and_eq_true _ _ ▸ h1).2
          simpa [hs] using this
        · simpa using h))
  unfold compVT; refine WP.mono h id ?_
  rintro k t (⟨rfl, hg⟩ | ⟨rfl, _, h2⟩)
  · exact Or.inl ⟨rfl, hg⟩
  · exact Or.inr ⟨rfl, pv_pw hΓ hw hn h2⟩

/-- **末尾の呼びを含む枝の意味保存**: 関数の終わりへ飛ぶか、並びの後ろへ流れる。どちらでも、条件の成り立った最初の行の値が答え -/
theorem compWT_ok {base : Nat} (hL : LoopOk base) (R : Rows) (d n : Nat) (aw m : Bool) (Γ : Ctx) (s : St) (hΓ : GSP base s.m Γ) (hw : wfR base s.m R) (hn : ckW aw m Γ R = true) :
    WP (compWT base d n aw Γ R) 0 s (HitR s.m R) (fun k t => (k = n ∧ Good (semR s.m R) (t.r 0) (t.r 17)) ∨ (k = 0 ∧ PW aw m (semR s.m R) (t.r 0) (t.r 17))) := by
  induction R generalizing Γ s n aw m with
  | nil => exact WP.mono (compW_ok .nil d aw m Γ s hΓ hw hn) id (fun k t h => Or.inr ⟨h.1, h.2.2⟩)
  | dflt e => exact compVT_ok hL hΓ hw hn
  | row c v rest iv ih =>
    obtain ⟨wc, wv, wr⟩ := hw
    simp only [ckW, Bool.and_eq_true] at hn
    obtain ⟨nv, nr⟩ := hn
    simp only [compWT]
    apply WP.append
    refine WP.mono (compQ_ok c d _ s hΓ wc) Or.inl ?_
    rintro k t ⟨hk, tm⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    generalize hRR : compWT base d n aw (cuP Γ c false) rest = RR
    cases hc : trQ s.m c
    · rw [hc, hRR] at hk; simp only [Bool.false_eq_true, ite_false] at hk
      apply WP.append
      refine WP.skip (k := 1) hk ?_
      apply WP.append
      refine WP.skip (k := 0) rfl ?_
      rw [← hRR]
      refine WP.mono (ih n aw m _ t ((cuP_ok c hΓ wc hc).congr tb) (wfR_congr (wr hc) tb) nr) (fun h => Or.inr (by rw [hc]; exact HitR_congr (wr hc) tb h)) ?_
      intro k t' h2
      rw [semR_congr (wr hc) tb] at h2
      simp only [semR, hc]; exact h2
    · rw [hc] at hk; simp only [ite_true] at hk; subst hk
      -- 並びの後ろへ流れた時: 「終わりへ」で、次の行を飛ばす
      have fin : ∀ t' : St, PW aw m (semR s.m v) (t'.r 0) (t'.r 17) →
          WP ([h (.b (RR.length + 1))] ++ RR) 0 t' (HitR s.m (.row c v rest))
            (fun k u => (k = n ∧ Good (semR s.m (.row c v rest)) (u.r 0) (u.r 17)) ∨ (k = 0 ∧ PW aw m (semR s.m (.row c v rest)) (u.r 0) (u.r 17))) := by
        intro t' h2
        refine WP.append (wp_b ?_)
        exact WP.skip (k := 0) (by omega) (Or.inr ⟨rfl, by simp only [semR, hc]; exact h2⟩)
      -- 関数の終わりへ飛んだ時
      have far : ∀ t' : St, Good (semR s.m v) (t'.r 0) (t'.r 17) → WP ([h (.b (RR.length + 1))] ++ RR) (RR.length + 1 + n) t' (HitR s.m (.row c v rest))
            (fun k u => (k = n ∧ Good (semR s.m (.row c v rest)) (u.r 0) (u.r 17)) ∨ (k = 0 ∧ PW aw m (semR s.m (.row c v rest)) (u.r 0) (u.r 17))) := by
        intro t' h2
        exact WP.skip (k := n) (by simp) (Or.inl ⟨rfl, by simp only [semR, hc]; exact h2⟩)
      apply WP.append
      apply WP.append
      refine WP.mono (iv _ _ _ _ t ((cuP_ok c hΓ wc hc).congr tb) (wfR_congr (wv hc) tb) nv) (fun h => Or.inr (by rw [hc]; exact HitR_congr (wv hc) tb h)) ?_
      intro k t' h2
      rw [semR_congr (wv hc) tb] at h2
      rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact WP.skip (k := RR.length + 1 + n) rfl (far t' h2)
      · cases aw
        · simp only [Bool.false_and, Bool.false_eq_true, ite_false] at h2 ⊢
          exact fin t' h2
        · cases hi : imayV (cuP Γ c true) v
          · simp only [hi, Bool.and_false, ite_true, Bool.not_false, Bool.and_self] at h2 ⊢
            exact wp_act (mark_act _ _ _) (fin _ (mark_ok h2))
          · simp only [hi, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at h2 ⊢
            exact fin t' h2
end Body

/-! ## 検査の正しさ(1 段分) -/

section Check
variable [Att] [Env] [EnvOk]

omit [Att] [Env] [EnvOk] in
theorem never_ok {c : CmpOp} {a b : Int × Int} {x y : Int} (h : never c a b = true) (hx : a.1 ≤ x ∧ x ≤ a.2) (hy : b.1 ≤ y ∧ y ≤ b.2) : c.holds x y = false := by
  cases c <;> simp only [never, Bool.or_eq_true, decide_eq_true_eq] at h <;> simp only [CmpOp.holds, decide_eq_false_iff_not] <;> omega

theorem valR_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) {z : Int} (hz : semE m e = some z) :
    ∃ r, valR Γ e = some r ∧ r.1 ≤ z ∧ z ≤ r.2 := by
  unfold valR; cases h : rng Γ e with
  | some r => obtain ⟨z', h1, h2⟩ := rng_ok hΓ hw h; rw [hz] at h1; cases h1; exact ⟨r, rfl, h2⟩
  | none =>
    have base' := (an_ok hΓ hw).1 z hz
    cases e with
    | op o l r =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        cases hq : rngOp o (sqV l r) (an Γ l).1 (an Γ r).1 with
        | none => exact base'
        | some q =>
          obtain ⟨x, hx⟩ := (an_ok hΓ hw.1).2 hc.1
          obtain ⟨y, hy⟩ := (an_ok hΓ hw.2).2 hc.2
          obtain ⟨a, ha, a1⟩ := (an_ok hΓ hw.1).1 x hx
          obtain ⟨b, hb, b1⟩ := (an_ok hΓ hw.2).1 y hy
          rw [ha, hb] at hq
          obtain ⟨z', h1, h2⟩ := rngOp_ok a1.1 a1.2 b1.1 b1.2 (semE_in hw.1 hx) (semE_in hw.2 hy) (by
            intro hs
            cases l <;> cases r <;> simp [sqV] at hs
            subst hs; rw [hx] at hy; cases hy; rfl) hq
          simp only [semE, hx, hy, arithD] at hz; rw [hz] at h1; cases h1
          exact ⟨q, rfl, h2⟩
      · exact base'
    | _ => exact base'

theorem deadC_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {c : CmpOp} {l r : E} (hl' : wfA base m l) (hr' : wfA base m r) (h : deadC Γ c l r = true) : trC c (semE m l) (semE m r) = false := by
  cases hl : semE m l with
  | none => rfl
  | some x => cases hr : semE m r with
    | none => rfl
    | some y =>
      obtain ⟨a, ha, a1⟩ := valR_ok hΓ hl' hl
      obtain ⟨b, hb, b1⟩ := valR_ok hΓ hr' hr
      simp only [deadC, ha, hb] at h
      exact never_ok h a1 b1
theorem sureC_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {c : CmpOp} {l r : E} (hl' : wfA base m l) (hr' : wfA base m r) (h : sureC Γ c l r = true) : trC c (semE m l) (semE m r) = true := by
  simp only [sureC, Bool.and_eq_true] at h
  obtain ⟨x, hl⟩ := (an_ok hΓ hl').2 (by simpa [mu] using h.1.1)
  obtain ⟨y, hr⟩ := (an_ok hΓ hr').2 (by simpa [mu] using h.1.2)
  obtain ⟨a, ha, a1⟩ := valR_ok hΓ hl' hl
  obtain ⟨b, hb, b1⟩ := valR_ok hΓ hr' hr
  have h := h.2
  simp only [ha, hb] at h
  simp only [hl, hr, trC]
  cases hn : negC c with
  | none =>
    rw [hn] at h; simp only [decide_eq_true_eq] at h
    have : c = .eq := by cases c <;> simp [negC] at hn <;> rfl
    subst this; simp only [CmpOp.holds, decide_eq_true_eq]; omega
  | some o =>
    rw [hn] at h
    have h1 := never_ok h a1 b1
    cases h2 : c.holds x y with
    | true => rfl
    | false => rw [neg_holds c o hn x y h2] at h1; cases h1
theorem deadH_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) (xs : List (CmpOp × E)) : ∀ p, wfA base m p → wfH base m (semE m p) xs → deadH Γ p xs = true → trH m (semE m p) xs = false := by
  induction xs with
  | nil => intro p _ _ h; cases h
  | cons x xs ih =>
    intro p hp hw h
    simp only [deadH, Bool.or_eq_true] at h
    cases hc : trC x.1 (semE m p) (semE m x.2)
    · simp only [trH, hc, Bool.false_and]
    · rcases h with h | h
      · rw [deadC_ok hΓ hp hw.1 h] at hc; cases hc
      · simp only [trH, hc, Bool.true_and]; exact ih x.2 hw.1 (hw.2 hc) h
theorem sureH_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) (xs : List (CmpOp × E)) : ∀ p, wfA base m p → wfH base m (semE m p) xs → sureH Γ p xs = true → trH m (semE m p) xs = true := by
  induction xs with
  | nil => intro p _ _ _; rfl
  | cons x xs ih =>
    intro p hp hw h
    simp only [sureH, Bool.and_eq_true] at h
    have hc := sureC_ok hΓ hp hw.1 h.1
    simp only [trH, hc, Bool.true_and]; exact ih x.2 hw.1 (hw.2 hc) h.2

theorem deadQ_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) (c : Cn) (hw : wfQ base m c) (h : deadQ Γ c = true) : trQ m c = false := by
  have val : ∀ e, wfA base m e → (valR Γ e).isNone = true → (semE m e).isSome = false := by
    intro e hw h; cases hs : semE m e with
    | none => rfl
    | some z => obtain ⟨r, hr, -⟩ := valR_ok hΓ hw hs; rw [hr] at h; cases h
  induction c with
  | val e => cases e with
    | cmp c l r =>
      exact deadC_ok hΓ hw.1 hw.2 h
    | _ => exact val _ hw h
  | ne l r =>
    simp only [deadQ] at h; simp only [trQ]
    cases hl : semE m l with
    | none => cases hr : semE m r with
      | none => rfl
      | some y =>
        obtain ⟨b, hb, b1⟩ := valR_ok hΓ hw.2 hr
        cases ha : valR Γ l with
        | none => rw [ha, hb] at h; cases h
        | some a =>
          rw [ha, hb] at h; simp only [Bool.and_eq_true] at h
          obtain ⟨x, hx⟩ := (an_ok hΓ hw.1).2 (by simpa [mu] using h.1.1); rw [hl] at hx; cases hx
    | some x =>
      obtain ⟨a, ha, a1⟩ := valR_ok hΓ hw.1 hl
      cases hr : semE m r with
      | none => cases hb : valR Γ r with
        | none => rw [ha, hb] at h; cases h
        | some b =>
          rw [ha, hb] at h; simp only [Bool.and_eq_true] at h
          obtain ⟨x, hx⟩ := (an_ok hΓ hw.2).2 (by simpa [mu] using h.1.2); rw [hr] at hx; cases hx
      | some y =>
        obtain ⟨b, hb, b1⟩ := valR_ok hΓ hw.2 hr
        rw [ha, hb] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [trN, decide_eq_false_iff_not, ne_eq, Decidable.not_not]; omega
  | ch l xs => exact deadH_ok hΓ xs l hw.1 hw.2 h
  | and a b iha ihb =>
    simp only [deadQ, Bool.or_eq_true] at h
    cases ha : trQ m a
    · simp only [trQ, ha, Bool.false_and]
    · rcases h with h | h
      · rw [iha hw.1 h] at ha; cases ha
      · simp only [trQ, ha, ihb (hw.2 ha) h, Bool.and_false]
  | or a b iha ihb =>
    simp only [deadQ, Bool.and_eq_true] at h
    have ha := iha hw.1 h.1
    simp only [trQ, ha, ihb (hw.2 ha) h.2, Bool.or_false]

theorem sureQ_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) (c : Cn) (hw : wfQ base m c) (h : sureQ Γ c = true) : trQ m c = true := by
  have val : ∀ e, wfA base m e → (!mu Γ e) = true → (semE m e).isSome = true := by
    intro e hw h; obtain ⟨z, hz⟩ := (an_ok hΓ hw).2 (by simpa [mu] using h); rw [hz]; rfl
  induction c with
  | val e => cases e with
    | cmp c l r =>
      exact sureC_ok hΓ hw.1 hw.2 h
    | _ => exact val _ hw h
  | ne l r =>
    simp only [sureQ, Bool.and_eq_true, Bool.or_eq_true] at h; simp only [trQ]
    cases hl : semE m l with
    | none => cases hr : semE m r with
      | some y => rfl
      | none =>
        rcases h.1 with h | h
        · obtain ⟨x, hx⟩ := (an_ok hΓ hw.1).2 (by simpa [mu] using h); rw [hl] at hx; cases hx
        · obtain ⟨x, hx⟩ := (an_ok hΓ hw.2).2 (by simpa [mu] using h); rw [hr] at hx; cases hx
    | some x => cases hr : semE m r with
      | none => rfl
      | some y =>
        obtain ⟨a, ha, a1⟩ := valR_ok hΓ hw.1 hl
        obtain ⟨b, hb, b1⟩ := valR_ok hΓ hw.2 hr
        have h := h.2; rw [ha, hb] at h
        have := never_ok h a1 b1
        simp only [CmpOp.holds, decide_eq_false_iff_not] at this
        simp only [trN, decide_eq_true_eq]; exact this
  | ch l xs => exact sureH_ok hΓ xs l hw.1 hw.2 h
  | and a b iha ihb =>
    simp only [sureQ, Bool.and_eq_true] at h
    have ha := iha hw.1 h.1
    simp only [trQ, ha, ihb (hw.2 ha) h.2, Bool.and_true]
  | or a b iha ihb =>
    simp only [sureQ, Bool.or_eq_true] at h
    cases ha : trQ m a
    · rcases h with h | h
      · rw [iha hw.1 h] at ha; cases ha
      · simp only [trQ, ha, ihb (hw.2 ha) h, Bool.or_true]
    · simp only [trQ, ha, Bool.true_or]

/-- 枝の答えは、`p` を満たす行の値か、(当たる行が無い道があれば)`!_` -/
theorem allR_ok {p : Ctx → E → Bool} {q : Bool} {m : Nat → W} {base : Nat} (R : Rows) (Γ : Ctx) (hΓ : GSP base m Γ) (hw : wfR base m R) (h : allR p q Γ R = true) :
    (∃ Γ' e, GSP base m Γ' ∧ wfA base m e ∧ p Γ' e = true ∧ semR m R = semE m e) ∨ (q = true ∧ semR m R = none) := by
  induction R generalizing Γ with
  | nil => exact Or.inr ⟨h, rfl⟩
  | dflt e => exact Or.inl ⟨Γ, e, hΓ, hw, h, rfl⟩
  | row c v rest iv ih =>
    simp only [allR, Bool.and_eq_true, Bool.or_eq_true] at h
    cases hc : trQ m c
    · have h2 := h.2.resolve_left (fun hs => by rw [sureQ_ok hΓ c hw.1 hs] at hc; cases hc)
      simp only [semR, hc, Bool.false_eq_true, ite_false]
      exact ih _ (cuP_ok c hΓ hw.1 hc) (hw.2.2 hc) h2
    · have h1 := h.1.resolve_left (fun hs => by rw [deadQ_ok hΓ c hw.1 hs] at hc; cases hc)
      simp only [semR, hc, ite_true]
      exact iv _ (cuP_ok c hΓ hw.1 hc) (hw.2.1 hc) h1

/-- 検査を通った表は、本体の答えと合う -/
theorem chkRet_ok {m : Nat → W} {base f : Nat} {Γ : Ctx} {R : Rows} (hΓ : GSP base m Γ) (hw : wfR base m R) (h : chkRet f Γ R = true) :
    ((Att.rm f = false ∨ (Att.w1 f = true ∧ Att.pr f = false)) → ∃ z, semR m R = some z) ∧
    (Att.pr f = false → Att.w1 f = false → semR m R ≠ some MINI) ∧
    (∀ z, semR m R = some z → ∃ r, Att.rg f = some r ∧ r.1 ≤ z ∧ z ≤ r.2) ∧
    (∀ r, Att.rg f = some r → MINI ≤ r.1 ∧ r.1 ≤ M ∧ MINI ≤ r.2 ∧ r.2 ≤ M) := by
  simp only [chkRet, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    have h1 : allR (fun Γ e => !mu Γ e) false Γ R = true := by
      rcases Bool.or_eq_true _ _ ▸ h1 with h | h
      · rcases hc with hc | hc
        · rw [hc] at h; cases h
        · rw [hc.1, hc.2] at h; simp at h
      · exact h
    rcases allR_ok R Γ hΓ hw h1 with ⟨Γ', e, g1, g2, g3, g4⟩ | ⟨h, -⟩
    · rw [g4]; exact (an_ok g1 g2).2 (by simpa [mu] using g3)
    · cases h
  · intro hp h1' hs
    rw [hp, h1'] at h2; simp only [Bool.false_or] at h2
    rcases allR_ok R Γ hΓ hw h2 with ⟨Γ', e, g1, g2, g3, g4⟩ | ⟨-, h⟩
    · rw [g4] at hs; obtain ⟨r, hr, r1, -⟩ := valR_ok g1 g2 hs
      rw [hr] at g3; simp only [decide_eq_true_eq] at g3; omega
    · rw [h] at hs; cases hs
  · intro z hs
    rcases allR_ok R Γ hΓ hw h3 with ⟨Γ', e, g1, g2, g3, g4⟩ | ⟨-, h⟩
    · rw [g4] at hs; obtain ⟨r, hr, r1, r2⟩ := valR_ok g1 g2 hs
      rw [hr] at g3; cases hq : Att.rg f with
      | none => rw [hq] at g3; cases g3
      | some q => rw [hq] at g3; simp only [sub, Bool.and_eq_true, decide_eq_true_eq] at g3; exact ⟨q, rfl, by omega, by omega⟩
    · rw [h] at hs; cases hs
  · intro r hr; rw [hr] at h4; simpa using h4

omit [Env] [EnvOk] in
/-- 関数の終わりでの置き方から、呼ぶ側の読み方へ -/
theorem good_ans {f : Nat} {v : Option Int} {x fl : W} (hm : Att.me = Att.pr f) (h : Good v x fl)
    (h1 : Att.w1 f = true ∧ Att.pr f = false → ∃ z, v = some z) (h2 : Att.pr f = false → Att.w1 f = false → v ≠ some MINI) : AnsK f v x fl := by
  unfold Good at h; rw [hm] at h; unfold AnsK
  have dp : ∀ z, decodeP x fl = some z → x.toInt = z := by
    intro z h; by_cases hx : x = NICHE
    · by_cases hf : fl = 0#64
      · simp [decodeP, hx, hf] at h
      · simp [decodeP, hx, hf] at h; rw [hx, toInt_niche, ← h]; rfl
    · simpa [decodeP, hx] using h
  cases hp : Att.pr f
  · rw [hp] at h; simp only [Bool.false_eq_true, ite_false] at h ⊢
    cases hw : Att.w1 f
    · simp only [Bool.false_eq_true, ite_false]
      have h2 := h2 hp hw
      rcases h with h | h | h
      · by_cases hx : x = NICHE
        · by_cases hf : fl = 0#64
          · rw [← h]; simp [decode, decodeP, hx, hf]
          · exact absurd (by rw [← h]; simp [decodeP, hx, hf]) h2
        · rw [← h]; simp [decode, decodeP, hx]
      · by_cases hx : x = NICHE
        · exact absurd (by rw [h, hx, toInt_niche]; rfl) h2
        · rw [h]; simp [decode, hx]
      · exact h
    · simp only [ite_true]
      obtain ⟨z, hz⟩ := h1 ⟨hw, hp⟩
      rcases h with h | h | h
      · rw [hz] at h ⊢; rw [dp z h]
      · exact h
      · rw [hz] at h ⊢; rw [(decode_some h).2]
  · rw [hp] at h; exact h
end Check

/-! ## 呼びの深さごとの意味と実行 -/

/-- プログラム: 関数ごとの、仮引数の数・仮引数の範囲・本体 -/
structure Prog where
  ar : Nat → Nat
  G : Nat → Ctx
  R : Nat → Rows
/-- 関数 `f` を翻訳する時の性質の表 -/
@[reducible] def attF (A : Att) (f : Nat) : Att := { A with slf := f, me := A.pr f }
/-- 実引数の並びを置いた枠 -/
def argM (vs : List Int) : Nat → W := fun i => BitVec.ofInt 64 (vs.getD i 0)
/-- 関数 `f` の、フレームを作った後から、フレームを戻す前まで -/
def codeF (A : Att) (P : Prog) (f : Nat) : List H := @bodyF (attF A f) (P.ar f) (P.G f) (P.R f)

/-- 深さ n までの呼び。`Φ` は答えの意味、`Dom` は「n 段のうちに止まり、どの呼びの実引数も仮引数の範囲にある」、`Bad` は「読む所の演算か呼びの答えが、ちょうど最小値になる」。
`K` は、呼ばれた関数が新しい枠(中身は何でもよい `J`)で走る実行、`L` は、関数 `f` の輪の実行。輪の 1 回りも呼びと同じに数える -/
@[instance_reducible] def lev (A : Att) (P : Prog) (J : St → Nat → W) : Nat → Nat → Env
  | 0, _ => { Φ := fun _ _ => none, Dom := fun _ _ => False, Bad := fun _ _ => False, K := fun _ _ => none, L := fun _ => none, LD := fun _ => False }
  | n + 1, f =>
    { Φ := fun g vs => @semR (lev A P J n g) (argM vs) (P.R g)
      Dom := fun g vs => vs.length = P.ar g ∧ (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) ∧ GSP (P.ar g) (argM vs) (P.G g) ∧ @wfR (lev A P J n g) (P.ar g) (argM vs) (P.R g)
      Bad := fun g vs => @HitR (lev A P J n g) (argM vs) (P.R g)
      K := fun g s => match @ex (lev A P J n g) (prolog (P.ar g) ++ codeF A P g) 0 { s with m := J s } with | none => none | some (_, t) => some { t with m := s.m }
      L := fun s => match @ex (lev A P J n f) (codeF A P f) 0 s with | none => none | some (_, t) => some t
      LD := fun vs => vs.length = P.ar f ∧ (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) ∧ GSP (P.ar f) (argM vs) (P.G f) ∧ @wfR (lev A P J n f) (P.ar f) (argM vs) (P.R f) }

theorem argM_get {vs : List Int} (hv : ∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) (i : Nat) (h : i < vs.length) : (argM vs i).toInt = vs[i] := by
  have := hv _ (List.getElem_mem h)
  simp only [argM, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact toInt_ofInt' _ (by unfold MINI M at this; omega)
theorem argM_eq {vs : List Int} (hv : ∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) {u : Nat → W} (h : ∀ i (h : i < vs.length), (u i).toInt = vs[i]) (i : Nat) (hi : i < vs.length) : u i = argM vs i :=
  BitVec.eq_of_toInt_eq (by rw [h i hi, argM_get hv i hi])

theorem prolog_ok [Env] (n : Nat) (s : St) : WP (prolog n) 0 s False (fun k t => k = 0 ∧ t.r = s.r ∧ (∀ i, i < n → t.m i = s.r i) ∧ ∀ i, n ≤ i → t.m i = s.m i) := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun i h => absurd h (by omega), fun _ _ => rfl⟩
  | succ n ih =>
    simp only [prolog, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    apply WP.append
    refine WP.mono ih id ?_
    rintro k t ⟨rfl, tr, t1, t2⟩
    refine wp_act rfl ⟨rfl, tr, ?_, ?_⟩
    · intro i hi; by_cases h : i = n
      · subst h; simp [stepJ, step, tr]
      · simp [stepJ, step, h]; exact t1 i (by omega)
    · intro i hi; simp [stepJ, step, show i ≠ n by omega]; exact t2 i (by omega)

/-- 翻訳に使う表 `A` と、検査を通る表(答えの範囲だけが違ってよい。値を返さない関数を `none` にできる) -/
structure Tab (A : Att) (P : Prog) (rg' : Nat → Option (Int × Int)) : Prop where
  rg : ∀ f r, rg' f = some r → A.rg f = some r
  bd : ∀ f r, A.rg f = some r → MINI ≤ r.1 ∧ r.1 ≤ M ∧ MINI ≤ r.2 ∧ r.2 ≤ M
  ret : ∀ f, @chkRet { A with rg := rg' } f (P.G f) (P.R f) = true
  ck : ∀ f, @ckW (attF A f) (@rootAwR (attF A f) (P.G f) (P.R f)) true (P.G f) (P.R f) = true
  cb : ∀ f, P.ar f ≤ CB
  cs : ∀ f, chkD (P.ar f) (prolog (P.ar f) ++ codeF A P f) [some []] = true

/-- 呼びは、呼ぶ側の枠を変えない -/
theorem lev_m {A : Att} {P : Prog} {J : St → Nat → W} (n f : Nat) : ∀ g s t, (lev A P J n f).K g s = some t → t.m = s.m := by
  intro g s t h
  cases n with
  | zero => cases h
  | succ n =>
    have h : (match @ex (lev A P J n g) (prolog (P.ar g) ++ codeF A P g) 0 { s with m := J s } with | none => none | some (_, t) => some { t with m := s.m }) = some t := h
    split at h
    · cases h
    · cases h; rfl
theorem atD_nil [Env] (b : Nat) (s : St) : AtD b [some []] 0 s := ⟨[], rfl, fun x hx => by cases hx⟩
/-- 仮引数を枠に置く所の後ろだけを走らせる時(輪)も、検査は通っている -/
theorem chkD_drop {b : Nat} {c : List H} : ∀ (n : Nat), n ≤ b → ∀ m, chkD b ((List.range' m n).map (fun i => SirZP.h (.str i i)) ++ c) [some []] = true → m + n ≤ b → chkD b c [some []] = true := by
  intro n
  induction n with
  | zero => intro _ m h _; exact h
  | succ n ih =>
    intro hn m h hm
    refine ih (by omega) (m + 1) ?_ (by omega)
    have h : (okD b (SirZP.h (.str m m)) [] && chkD b ((List.range' (m + 1) n).map (fun i => SirZP.h (.str i i)) ++ c)
      (putD (putD [] 0 (adv b (SirZP.h (.str m m)) [])) 0 (adv b (SirZP.h (.str m m)) []))) = true := h
    have e : adv b (SirZP.h (.str m m)) [] = [] := by simp only [adv, strJ]; exact ite_eq_left (by omega)
    rw [e] at h; exact (Bool.and_eq_true _ _ ▸ h).2
theorem Tab.cs' {A : Att} {P : Prog} {rg' : Nat → Option (Int × Int)} (hT : Tab A P rg') (f : Nat) : chkD (P.ar f) (codeF A P f) [some []] = true := by
  refine chkD_drop (P.ar f) (Nat.le_refl _) 0 ?_ (by omega)
  have := hT.cs f; unfold prolog at this; rw [List.range_eq_range'] at this; exact this

/-- **約束は、どの深さの、どの関数でも成り立つ** -/
theorem lev_ok {A : Att} {P : Prog} {J : St → Nat → W} {rg' : Nat → Option (Int × Int)} (hT : Tab A P rg') (n : Nat) : ∀ f,
    @EnvOk { A with rg := rg' } (lev A P J n f) ∧ @EnvOk (attF A f) (lev A P J n f) ∧ @LoopOk (attF A f) (lev A P J n f) (P.ar f) := by
  induction n with
  | zero =>
    intro f
    refine ⟨@EnvOk.mk { A with rg := rg' } (lev A P J 0 f) ?_ ?_ ?_ ?_, @EnvOk.mk (attF A f) (lev A P J 0 f) ?_ ?_ hT.bd ?_, ?_⟩
    · intro _ _ h; exact False.elim h
    · intro _ _ _ h; exact False.elim h
    · intro g r hr; exact hT.bd g r (hT.rg g r hr)
    · intro _ _ _ h; exact False.elim h
    · intro _ _ h; exact False.elim h
    · intro _ _ _ h; exact False.elim h
    · intro _ _ _ h; exact False.elim h
    · intro _ _ h; exact False.elim h
  | succ n ih =>
    -- 本体の答えの性質
    have ret : ∀ g vs, (lev A P J (n + 1) g).Dom g vs → _ := fun g vs (h : vs.length = P.ar g ∧ (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) ∧ GSP (P.ar g) (argM vs) (P.G g) ∧ @wfR (lev A P J n g) (P.ar g) (argM vs) (P.R g)) =>
      @chkRet_ok { A with rg := rg' } (lev A P J n g) (ih g).1 (argM vs) (P.ar g) g (P.G g) (P.R g) h.2.2.1 h.2.2.2 (hT.ret g)
    -- 本体の実行
    have run : ∀ g vs (s : St), vs.length = P.ar g → (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) → GSP (P.ar g) (argM vs) (P.G g) → @wfR (lev A P J n g) (P.ar g) (argM vs) (P.R g) →
        (∀ i (h : i < vs.length), (s.m i).toInt = vs[i]) →
        @WP (lev A P J n g) (codeF A P g) 0 s (@HitR (lev A P J n g) (argM vs) (P.R g))
          (fun k t => k = 0 ∧ @Good (attF A g) (@semR (lev A P J n g) (argM vs) (P.R g)) (t.r 0) (t.r 17)) := by
      intro g vs s hl hv hG hw hs
      letI := attF A g; letI := lev A P J n g; haveI := (ih g).2.1
      have hm : ∀ i, i < P.ar g → s.m i = argM vs i := fun i hi => argM_eq hv hs i (by omega)
      have hb := compWT_ok (ih g).2.2 (P.R g) 0 0 (rootAwR (P.G g) (P.R g)) true (P.G g) s (hG.congr hm) (wfR_congr hw hm) (hT.ck g)
      rw [semR_congr hw hm] at hb
      exact WP.mono hb (HitR_congr hw hm) (fun _ _ h => h.elim id (fun h => ⟨h.1, good_rp (aw := rootAwR (P.G g) (P.R g)) (by intro h; simp [rootAwR, h]) h.2⟩))
    have good : ∀ g vs (x fl : W), (lev A P J (n + 1) g).Dom g vs → @Good (attF A g) (@semR (lev A P J n g) (argM vs) (P.R g)) x fl → @AnsK A g (@semR (lev A P J n g) (argM vs) (P.R g)) x fl := by
      intro g vs x fl hd hg
      have hr := ret g vs hd
      exact @good_ans (attF A g) g _ x fl rfl hg (fun h => hr.1 (Or.inr h)) hr.2.1
    intro f
    have call : ∀ g vs (s : St), (lev A P J (n + 1) f).Dom g vs → (∀ i (h : i < vs.length), (s.r i).toInt = vs[i]) →
        match (lev A P J (n + 1) f).K g s with
        | none => (lev A P J (n + 1) f).Bad g vs
        | some t => t.m = s.m ∧ @AnsK A g ((lev A P J (n + 1) f).Φ g vs) (t.r 0) (t.r 17) := by
      intro g vs s hd hr
      obtain ⟨hl, hv, hG, hw⟩ := id hd
      have h : @WP (lev A P J n g) (prolog (P.ar g) ++ codeF A P g) 0 { s with m := J s } (@HitR (lev A P J n g) (argM vs) (P.R g))
          (fun k t => k = 0 ∧ @Good (attF A g) (@semR (lev A P J n g) (argM vs) (P.R g)) (t.r 0) (t.r 17)) := by
        letI := lev A P J n g
        apply WP.append
        refine WP.mono (prolog_ok (P.ar g) { s with m := J s }) False.elim ?_
        rintro k t ⟨rfl, -, t1, -⟩
        exact run g vs t hl hv hG hw (fun i hi => by rw [t1 i (by omega)]; exact hr i hi)
      show match (match @ex (lev A P J n g) (prolog (P.ar g) ++ codeF A P g) 0 { s with m := J s } with | none => none | some (_, t) => some { t with m := s.m }) with
        | none => _ | some t => _
      have h := @WPs.sound (lev A P J n g) _ _ _ _ _ (@WP.lift (lev A P J n g) (P.ar g) (hT.cb g) (lev_m n g) _ _ _ _ _ _ (hT.cs g) (@atD_nil (lev A P J n g) _ _) h)
      cases he : @ex (lev A P J n g) (prolog (P.ar g) ++ codeF A P g) 0 { s with m := J s } with
      | none => rw [he] at h; exact h
      | some p => rw [he] at h; exact ⟨rfl, good g vs _ _ hd h.2⟩
    refine ⟨@EnvOk.mk { A with rg := rg' } (lev A P J (n + 1) f) ?_ ?_ ?_ call, @EnvOk.mk (attF A f) (lev A P J (n + 1) f) ?_ ?_ hT.bd call, ?_⟩
    · intro g vs hd hr; exact (ret g vs hd).1 (Or.inl hr)
    · intro g vs z hd hz; exact (ret g vs hd).2.2.1 z hz
    · intro g r hr; exact hT.bd g r (hT.rg g r hr)
    · intro g vs hd hr; exact (ret g vs hd).1 (Or.inl hr)
    · intro g vs z hd hz; obtain ⟨r, hr, h⟩ := (ret g vs hd).2.2.1 z hz; exact ⟨r, hT.rg g r hr, h⟩
    · intro vs s hd
      obtain ⟨hl, hv, hG, hw⟩ := id hd
      refine ⟨hl, hd, fun hs => ?_⟩
      have h := run f vs s hl hv hG hw hs
      show match (match @ex (lev A P J n f) (codeF A P f) 0 s with | none => none | some (_, t) => some t) with
        | none => _ | some t => _
      have h := @WPs.sound (lev A P J n f) _ _ _ _ _ (@WP.lift (lev A P J n f) (P.ar f) (hT.cb f) (lev_m n f) _ _ _ _ _ _ (hT.cs' f) (@atD_nil (lev A P J n f) _ _) h)
      cases he : @ex (lev A P J n f) (codeF A P f) 0 s with
      | none => rw [he] at h; exact h
      | some p => rw [he] at h; exact h.2

/-! ## 仕様だけの意味と、最後の定理 -/

/-- 機械の出てこない、プログラムの意味。`Dom f vs` は「n 段のうちに止まる」(実引数は口の数だけの Int の値)、`Φ f vs` はその答え、`Bad f vs` は「読む所の演算か呼びの答えが、ちょうど最小値になる」 -/
@[instance_reducible] def spec (P : Prog) : Nat → Env
  | 0 => { Φ := fun _ _ => none, Dom := fun _ _ => False, Bad := fun _ _ => False, K := fun _ _ => none, L := fun _ => none }
  | n + 1 =>
    { Φ := fun g vs => @semR (spec P n) (argM vs) (P.R g)
      Dom := fun g vs => vs.length = P.ar g ∧ (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) ∧ @wfR (spec P n) (P.ar g) (argM vs) (P.R g)
      Bad := fun g vs => @HitR (spec P n) (argM vs) (P.R g)
      K := fun _ _ => none, L := fun _ => none }

section Two
variable {E1 E2 : Env}

/-- 意味は `Φ` だけで決まる -/
theorem sem_phi (h : E1.Φ = E2.Φ) (m : Nat → W) (e : E) : @semE E1 m e = @semE E2 m e ∧ @semA E1 m e = @semA E2 m e := by
  induction e with
  | neg a ih => exact ⟨by simp only [semE, ih.1], rfl⟩
  | op o l r ihl ihr => exact ⟨by simp only [semE, ihl.1, ihr.1], rfl⟩
  | callN f as ih => exact ⟨by simp only [semE, ih.2, h], rfl⟩
  | cmp c l r ihl ihr => exact ⟨by simp only [semE, ihl.1, ihr.1], rfl⟩
  | neV l r ihl ihr => exact ⟨by simp only [semE, ihl.1, ihr.1], rfl⟩
  | ch3 c1 c2 a b e iha ihb ihe => exact ⟨by simp only [semE, iha.1, ihb.1, ihe.1], rfl⟩
  | sel c v ihl ihr => exact ⟨by simp only [semE, ihl.1, ihr.1], rfl⟩
  | alt a b ihl ihr => exact ⟨by simp only [semE, ihl.1, ihr.1], rfl⟩
  | acons a r iha ihr => exact ⟨rfl, by simp only [semA, iha.1, ihr.2]⟩
  | sh k q e ih => exact ⟨ih.1, rfl⟩
  | rf k q e ih => exact ⟨ih.1, rfl⟩
  | _ => exact ⟨rfl, rfl⟩
theorem trH_phi (h : E1.Φ = E2.Φ) (m : Nat → W) (xs : List (CmpOp × E)) : ∀ v, @trH E1 m v xs = @trH E2 m v xs := by
  induction xs with
  | nil => intro v; rfl
  | cons x xs ih => intro v; simp only [trH, (sem_phi h m x.2).1, ih]
theorem trQ_phi (h : E1.Φ = E2.Φ) (m : Nat → W) (c : Cn) : @trQ E1 m c = @trQ E2 m c := by
  induction c with
  | val e =>
    have key : (@semE E1 m e).isSome = (@semE E2 m e).isSome := by rw [(sem_phi h m e).1]
    cases e with
    | cmp c l r => simp only [trQ, (sem_phi h m l).1, (sem_phi h m r).1]
    | _ => exact key
  | ne l r => simp only [trQ, (sem_phi h m l).1, (sem_phi h m r).1]
  | ch l xs => simp only [trQ, (sem_phi h m l).1, trH_phi h m xs]
  | and a b iha ihb => simp only [trQ, iha, ihb]
  | or a b iha ihb => simp only [trQ, iha, ihb]
theorem semR_phi (h : E1.Φ = E2.Φ) (m : Nat → W) (R : Rows) : @semR E1 m R = @semR E2 m R := by
  induction R with
  | nil => rfl
  | dflt e => exact (sem_phi h m e).1
  | row c v rest iv ih => simp only [semR, trQ_phi h m c, iv, ih]
theorem Hit_phi (h : E1.Φ = E2.Φ) (hb : E1.Bad = E2.Bad) (m : Nat → W) (e : E) : @Hit E1 m e = @Hit E2 m e := by
  induction e with
  | neg a ih => exact ih
  | op o l r ihl ihr => simp only [Hit, ihl, ihr, (sem_phi h m (.op o l r)).1]
  | cmp c l r ihl ihr => simp only [Hit, ihl, ihr, (sem_phi h m (.cmp c l r)).1]
  | neV l r ihl ihr => simp only [Hit, ihl, ihr, (sem_phi h m (.neV l r)).1]
  | ch3 c1 c2 a b e iha ihb ihe => simp only [Hit, iha, ihb, ihe, (sem_phi h m (.ch3 c1 c2 a b e)).1]
  | sel c v ihl ihr => simp only [Hit, ihl, ihr, (sem_phi h m c).1, (sem_phi h m v).1]
  | alt a b ihl ihr => simp only [Hit, ihl, ihr, (sem_phi h m a).1, (sem_phi h m b).1]
  | callN f as ih => simp only [Hit, ih, (sem_phi h m as).2, h, hb]
  | acons a r iha ihr => simp only [Hit, iha, ihr]
  | sh k q e ih => exact ih
  | rf k q e ih => exact ih
  | _ => rfl
theorem HitH_phi (h : E1.Φ = E2.Φ) (hb : E1.Bad = E2.Bad) (m : Nat → W) (xs : List (CmpOp × E)) : ∀ v, @HitH E1 m v xs = @HitH E2 m v xs := by
  induction xs with
  | nil => intro v; rfl
  | cons x xs ih => intro v; simp only [HitH, (sem_phi h m x.2).1, Hit_phi h hb m x.2, ih]
theorem HitQ_phi (h : E1.Φ = E2.Φ) (hb : E1.Bad = E2.Bad) (m : Nat → W) (c : Cn) : @HitQ E1 m c = @HitQ E2 m c := by
  induction c with
  | val e =>
    have key := Hit_phi h hb m e
    cases e with
    | cmp c l r => simp only [HitQ, Hit_phi h hb m l, Hit_phi h hb m r]
    | _ => exact key
  | ne l r => simp only [HitQ, Hit_phi h hb m l, Hit_phi h hb m r]
  | ch l xs => simp only [HitQ, Hit_phi h hb m l, (sem_phi h m l).1, HitH_phi h hb m xs]
  | and a b iha ihb => simp only [HitQ, iha, ihb, trQ_phi h m a]
  | or a b iha ihb => simp only [HitQ, iha, ihb, trQ_phi h m a]
theorem HitR_phi (h : E1.Φ = E2.Φ) (hb : E1.Bad = E2.Bad) (m : Nat → W) (R : Rows) : @HitR E1 m R = @HitR E2 m R := by
  induction R with
  | nil => rfl
  | dflt e => exact Hit_phi h hb m e
  | row c v rest iv ih => simp only [HitR, HitQ_phi h hb m c, iv, ih, trQ_phi h m c]

/-- 約束の中で答えが同じなら、式の意味も同じ -/
theorem step_E (h : ∀ f vs, E1.Dom f vs → E2.Dom f vs ∧ E2.Φ f vs = E1.Φ f vs ∧ (E2.Bad f vs ↔ E1.Bad f vs)) {base : Nat} {m : Nat → W} (e : E) :
    (@wfA E1 base m e → @wfA E2 base m e ∧ @semE E2 m e = @semE E1 m e ∧ (@Hit E2 m e ↔ @Hit E1 m e)) ∧
    (@wfL E1 base m e → @wfL E2 base m e ∧ @semA E2 m e = @semA E1 m e ∧ (@Hit E2 m e ↔ @Hit E1 m e)) := by
  induction e with
  | lit n => exact ⟨fun hw => ⟨⟨hw.1, hw.2⟩, rfl, Iff.rfl⟩, fun h => h.elim⟩
  | var k => exact ⟨fun hw => ⟨hw, rfl, Iff.rfl⟩, fun h => h.elim⟩
  | neg a ih => exact ⟨fun hw => by obtain ⟨a1, a2, a3⟩ := ih.1 hw; exact ⟨a1, by simp only [semE, a2], a3⟩, fun h => h.elim⟩
  | op o l r ihl ihr =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    obtain ⟨a1, a2, a3⟩ := ihl.1 hw.1; obtain ⟨b1, b2, b3⟩ := ihr.1 hw.2
    exact ⟨⟨a1, b1⟩, by simp only [semE, a2, b2], by simp only [Hit, semE, a2, b2, a3, b3]⟩
  | cmp c l r ihl ihr =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    obtain ⟨a1, a2, a3⟩ := ihl.1 hw.1; obtain ⟨b1, b2, b3⟩ := ihr.1 hw.2
    exact ⟨⟨a1, b1⟩, by simp only [semE, a2, b2], by simp only [Hit, semE, a2, b2, a3, b3]⟩
  | neV l r ihl ihr =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    obtain ⟨a1, a2, a3⟩ := ihl.1 hw.1; obtain ⟨b1, b2, b3⟩ := ihr.1 hw.2
    exact ⟨⟨a1, b1⟩, by simp only [semE, a2, b2], by simp only [Hit, semE, a2, b2, a3, b3]⟩
  | ch3 c1 c2 a b e iha ihb ihe =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    obtain ⟨a1, a2, a3⟩ := iha.1 hw.1; obtain ⟨b1, b2, b3⟩ := ihb.1 hw.2.1; obtain ⟨e1, e2, e3⟩ := ihe.1 hw.2.2
    exact ⟨⟨a1, b1, e1⟩, by simp only [semE, a2, b2, e2], by simp only [Hit, semE, a2, b2, e2, a3, b3, e3]⟩
  | sel c v ihc ihv =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    obtain ⟨a1, a2, a3⟩ := ihc.1 hw.1
    cases hc : (@semE E1 m c).isSome
    · exact ⟨⟨a1, hw.2.1, fun h => by rw [a2, hc] at h; cases h⟩, by simp only [semE, a2, hc]; rfl, by simp only [Hit, a2, a3, hc, Bool.false_eq_true, false_and]⟩
    · obtain ⟨b1, b2, b3⟩ := ihv.1 (hw.2.2 hc)
      exact ⟨⟨a1, hw.2.1, fun _ => b1⟩, by simp only [semE, a2, hc, b2], by simp only [Hit, a2, a3, b2, b3]⟩
  | alt a b iha ihb =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    obtain ⟨a1, a2, a3⟩ := iha.1 hw.1
    cases hc : (@semE E1 m a).isSome
    · obtain ⟨b1, b2, b3⟩ := ihb.1 (hw.2.2 hc)
      exact ⟨⟨a1, hw.2.1, fun _ => b1⟩, by simp only [semE, a2, hc, b2], by simp only [Hit, a2, a3, b2, b3]⟩
    · exact ⟨⟨a1, hw.2.1, fun h => by rw [a2, hc] at h; cases h⟩, by simp only [semE, a2, hc, ite_true], by simp only [Hit, a2, a3, hc, Bool.true_eq_false, false_and]⟩
  | callN f as ih =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    obtain ⟨a1, a2, a3⟩ := ih.2 hw.1
    refine ⟨⟨a1, hw.2.1, fun vs hv => (h f vs (hw.2.2 vs (by rw [← a2]; exact hv))).1⟩, ?_, ?_⟩
    · simp only [semE, a2]; cases hv : @semA E1 m as with
      | none => rfl
      | some vs => exact (h f vs (hw.2.2 vs hv)).2.1
    · simp only [Hit, a2, a3]; refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨vs, hv, hb⟩; have := (h f vs (hw.2.2 vs hv)).2; exact ⟨vs, hv, by rw [← this.1, ← this.2]; exact hb⟩
      · rintro ⟨vs, hv, hb⟩; have := (h f vs (hw.2.2 vs hv)).2; exact ⟨vs, hv, by rw [this.1, this.2]; exact hb⟩
  | acons a r iha ihr =>
    refine ⟨fun h => h.elim, fun hw => ?_⟩
    obtain ⟨a1, a2, a3⟩ := iha.1 hw.1; obtain ⟨b1, b2, b3⟩ := ihr.2 hw.2
    exact ⟨⟨a1, b1⟩, by simp only [semA, a2, b2], by simp only [Hit, a3, b3]⟩
  | sh k q e ih => exact ⟨fun hw => by obtain ⟨a1, a2, a3⟩ := ih.1 hw.2; exact ⟨⟨hw.1, a1⟩, by simp only [semE, a2], a3⟩, fun h => h.elim⟩
  | rf k q e ih => exact ⟨fun hw => by obtain ⟨a1, a2, a3⟩ := ih.1 hw.2; exact ⟨⟨hw.1, a1⟩, by simp only [semE, a2], a3⟩, fun h => h.elim⟩
  | anil => exact ⟨fun h => h.elim, fun h => ⟨h, rfl, Iff.rfl⟩⟩
theorem step_H (h : ∀ f vs, E1.Dom f vs → E2.Dom f vs ∧ E2.Φ f vs = E1.Φ f vs ∧ (E2.Bad f vs ↔ E1.Bad f vs)) {base : Nat} {m : Nat → W} (xs : List (CmpOp × E)) : ∀ v, @wfH E1 base m v xs →
    @wfH E2 base m v xs ∧ @trH E2 m v xs = @trH E1 m v xs ∧ (@HitH E2 m v xs ↔ @HitH E1 m v xs) := by
  induction xs with
  | nil => intro v _; exact ⟨trivial, rfl, Iff.rfl⟩
  | cons x xs ih =>
    intro v hw
    obtain ⟨o, e⟩ := x
    obtain ⟨a1, a2, a3⟩ := (step_E h e).1 hw.1
    cases hc : trC o v (@semE E1 m e)
    · refine ⟨⟨a1, fun h' => by rw [a2, hc] at h'; cases h'⟩, by simp only [trH, a2, hc, Bool.false_and], ?_⟩
      simp only [HitH, a2, a3, hc, Bool.false_eq_true, false_and]
    · obtain ⟨b1, b2, b3⟩ := ih _ (hw.2 hc)
      exact ⟨⟨a1, fun _ => by rw [a2]; exact b1⟩, by simp only [trH, a2, b2], by simp only [HitH, a2, a3, b3]⟩
theorem step_Q (h : ∀ f vs, E1.Dom f vs → E2.Dom f vs ∧ E2.Φ f vs = E1.Φ f vs ∧ (E2.Bad f vs ↔ E1.Bad f vs)) {base : Nat} {m : Nat → W} (c : Cn) (hw : @wfQ E1 base m c) :
    @wfQ E2 base m c ∧ @trQ E2 m c = @trQ E1 m c ∧ (@HitQ E2 m c ↔ @HitQ E1 m c) := by
  induction c with
  | val e =>
    have key : @wfA E1 base m e → @wfA E2 base m e ∧ (@semE E2 m e).isSome = (@semE E1 m e).isSome ∧ (@Hit E2 m e ↔ @Hit E1 m e) := fun hw => by
      obtain ⟨a, b, c⟩ := (step_E h e).1 hw; exact ⟨a, by rw [b], c⟩
    cases e with
    | cmp c l r =>
      obtain ⟨a1, a2, a3⟩ := (step_E h l).1 hw.1; obtain ⟨b1, b2, b3⟩ := (step_E h r).1 hw.2
      exact ⟨⟨a1, b1⟩, by simp only [trQ, a2, b2], by simp only [HitQ, a3, b3]⟩
    | _ => exact key hw
  | ne l r =>
    obtain ⟨a1, a2, a3⟩ := (step_E h l).1 hw.1; obtain ⟨b1, b2, b3⟩ := (step_E h r).1 hw.2
    exact ⟨⟨a1, b1⟩, by simp only [trQ, a2, b2], by simp only [HitQ, a3, b3]⟩
  | ch l xs =>
    obtain ⟨a1, a2, a3⟩ := (step_E h l).1 hw.1; obtain ⟨b1, b2, b3⟩ := step_H h xs _ hw.2
    exact ⟨⟨a1, by rw [a2]; exact b1⟩, by simp only [trQ, a2, b2], by simp only [HitQ, a2, a3, b3]⟩
  | and a b iha ihb =>
    obtain ⟨a1, a2, a3⟩ := iha hw.1
    cases ha : @trQ E1 m a
    · refine ⟨⟨a1, fun h => by rw [a2, ha] at h; cases h⟩, by simp only [trQ, a2, ha, Bool.false_and], ?_⟩
      simp only [HitQ, a2, a3, ha, Bool.false_eq_true, false_and]
    · obtain ⟨b1, b2, b3⟩ := ihb (hw.2 ha)
      exact ⟨⟨a1, fun _ => b1⟩, by simp only [trQ, a2, b2], by simp only [HitQ, a2, a3, b3]⟩
  | or a b iha ihb =>
    obtain ⟨a1, a2, a3⟩ := iha hw.1
    cases ha : @trQ E1 m a
    · obtain ⟨b1, b2, b3⟩ := ihb (hw.2 ha)
      exact ⟨⟨a1, fun _ => b1⟩, by simp only [trQ, a2, b2], by simp only [HitQ, a2, a3, b3]⟩
    · refine ⟨⟨a1, fun h => by rw [a2, ha] at h; cases h⟩, by simp only [trQ, a2, ha, Bool.true_or], ?_⟩
      simp only [HitQ, a2, a3, ha, Bool.true_eq_false, false_and]
theorem step_R (h : ∀ f vs, E1.Dom f vs → E2.Dom f vs ∧ E2.Φ f vs = E1.Φ f vs ∧ (E2.Bad f vs ↔ E1.Bad f vs)) {base : Nat} {m : Nat → W} (R : Rows) (hw : @wfR E1 base m R) :
    @wfR E2 base m R ∧ @semR E2 m R = @semR E1 m R ∧ (@HitR E2 m R ↔ @HitR E1 m R) := by
  induction R with
  | nil => exact ⟨trivial, rfl, Iff.rfl⟩
  | dflt e => exact (step_E h e).1 hw
  | row c v rest iv ih =>
    obtain ⟨a1, a2, a3⟩ := step_Q h c hw.1
    cases hc : @trQ E1 m c
    · obtain ⟨b1, b2, b3⟩ := ih (hw.2.2 hc)
      refine ⟨⟨a1, fun h => (by rw [a2, hc] at h; cases h), fun _ => b1⟩, by simp only [semR, a2, hc, Bool.false_eq_true, ite_false, b2], ?_⟩
      simp only [HitR, a2, a3, hc, Bool.false_eq_true, ite_false, b3]
    · obtain ⟨b1, b2, b3⟩ := iv (hw.2.1 hc)
      refine ⟨⟨a1, fun _ => b1, fun h => by rw [a2, hc] at h; cases h⟩, by simp only [semR, a2, hc, ite_true, b2], ?_⟩
      simp only [HitR, a2, a3, hc, ite_true, b3]
end Two

/-- **意味は段の数によらない**: n 段で止まる呼びは、n + 1 段でも同じ答えで止まる -/
theorem spec_mono (P : Prog) (n : Nat) : ∀ f vs, (spec P n).Dom f vs →
    (spec P (n + 1)).Dom f vs ∧ (spec P (n + 1)).Φ f vs = (spec P n).Φ f vs ∧ ((spec P (n + 1)).Bad f vs ↔ (spec P n).Bad f vs) := by
  induction n with
  | zero => intro _ _ h; exact False.elim h
  | succ n ih =>
    intro f vs hd
    obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ @wfR (spec P n) _ _ _ := hd
    obtain ⟨a, b, c⟩ := step_R ih (P.R f) h3
    exact ⟨⟨h1, h2, a⟩, b, c⟩

theorem lev_spec (A : Att) (P : Prog) (J : St → Nat → W) (n : Nat) : ∀ f, (lev A P J n f).Φ = (spec P n).Φ ∧ (lev A P J n f).Bad = (spec P n).Bad := by
  induction n with
  | zero => intro f; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro f
    exact ⟨funext fun g => funext fun vs => semR_phi (ih g).1 _ _, funext fun g => funext fun vs => HitR_phi (ih g).1 (ih g).2 _ _⟩

section Up
variable {B : Att} {E1 E2 : Env} {P : Prog} {base : Nat} {m : Nat → W}

theorem fits_ok {Γ G : Ctx} (hE : @EnvOk B E2) (hΓ : GSP base m Γ) (as : E) : ∀ i vs, @wfL E2 base m as → @semA E2 m as = some vs → @fits B Γ G i as = true →
    ∀ j (h : j < vs.length) r, G (i + j) = some r → r.1 ≤ vs[j] ∧ vs[j] ≤ r.2 := by
  letI := B; letI := E2; haveI := hE
  induction as with
  | acons a t _ ih =>
    intro i vs hw hs hf j h r hr
    simp only [semA] at hs; split at hs
    · rename_i x xs hx hxs; cases hs
      simp only [fits, Bool.and_eq_true] at hf
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hr; rw [hr] at hf
        obtain ⟨q, hq, q1, q2⟩ := valR_ok hΓ hw.1 hx
        have h1 := hf.1; simp only [hq, sub, Bool.and_eq_true, decide_eq_true_eq] at h1
        simp only [List.getElem_cons_zero]; omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih (i + 1) xs hw.2 hxs hf.2 j (by simpa using h) r (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hr)
    · cases hs
  | anil => intro i vs _ hs _ j h; cases hs; simp at h
  | _ => intro i vs hw; exact hw.elim

theorem semA_in (hE : @EnvOk B E2) (as : E) : ∀ vs, @wfL E2 base m as → @semA E2 m as = some vs → ∀ v ∈ vs, MINI ≤ v ∧ v ≤ M := by
  letI := B; letI := E2; haveI := hE
  induction as with
  | acons a t _ ih =>
    intro vs hw hs v hv
    simp only [semA] at hs; split at hs
    · rename_i x xs hx hxs; cases hs
      rcases List.mem_cons.1 hv with rfl | hv
      · exact semE_in hw.1 hx
      · exact ih xs hw.2 hxs v hv
    · cases hs
  | anil => intro vs _ hs v hv; cases hs; cases hv
  | _ => intro vs hw; exact hw.elim

theorem none_ok {Γ : Ctx} (hE : @EnvOk B E2) (hΓ : GSP base m Γ) (as : E) : ∀ vs, @wfL E2 base m as → @semA E2 m as = some vs → @someNone B Γ as = false := by
  letI := B; letI := E2; haveI := hE
  induction as with
  | acons a t _ ih =>
    intro vs hw hs
    simp only [semA] at hs; split at hs
    · rename_i x xs hx hxs
      obtain ⟨q, hq, -⟩ := valR_ok hΓ hw.1 hx
      simp only [someNone, hq, Option.isNone_some, Bool.false_or]; exact ih xs hw.2 hxs
    · cases hs
  | anil => intro vs _ _; rfl
  | _ => intro vs hw; exact hw.elim

/-- 検査を通った式では、止まるだけで、どの呼びの実引数も呼び先の仮引数の範囲に入る -/
theorem up_E (hE : @EnvOk B E2) (hΦ : E1.Φ = E2.Φ) (hG : ∀ f k r, k < P.ar f → P.G f k = some r → MINI ≤ r.1 ∧ r.2 ≤ M)
    (hD : ∀ f vs, E1.Dom f vs → vs.length = P.ar f → (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) → GSP (P.ar f) (argM vs) (P.G f) → E2.Dom f vs)
    {Γ : Ctx} (hΓ : GSP base m Γ) (e : E) (ho : @okE B P.ar P.G base Γ e = true) : (@wfA E1 base m e → @wfA E2 base m e) ∧ (@wfL E1 base m e → @wfL E2 base m e) := by
  induction e with
  | lit n => exact ⟨fun hw => ⟨hw.1, hw.2⟩, fun h => h.elim⟩
  | var k => exact ⟨fun hw => hw, fun h => h.elim⟩
  | neg a ih => exact ⟨(ih ho).1, fun h => h.elim⟩
  | op o l r ihl ihr =>
    simp only [okE, Bool.and_eq_true] at ho
    exact ⟨fun hw => ⟨(ihl ho.1).1 hw.1, (ihr ho.2).1 hw.2⟩, fun h => h.elim⟩
  | cmp c l r ihl ihr =>
    simp only [okE, Bool.and_eq_true] at ho
    exact ⟨fun hw => ⟨(ihl ho.1).1 hw.1, (ihr ho.2).1 hw.2⟩, fun h => h.elim⟩
  | neV l r ihl ihr =>
    simp only [okE, Bool.and_eq_true] at ho
    exact ⟨fun hw => ⟨(ihl ho.1).1 hw.1, (ihr ho.2).1 hw.2⟩, fun h => h.elim⟩
  | ch3 c1 c2 a b e iha ihb ihe =>
    simp only [okE, Bool.and_eq_true] at ho
    exact ⟨fun hw => ⟨(iha ho.1).1 hw.1, (ihb ho.2.1).1 hw.2.1, (ihe ho.2.2).1 hw.2.2⟩, fun h => h.elim⟩
  | sel c v ihc ihv =>
    simp only [okE, Bool.and_eq_true] at ho
    exact ⟨fun hw => ⟨(ihc ho.1).1 hw.1, hw.2.1, fun hc => (ihv ho.2).1 (hw.2.2 (by rw [(sem_phi hΦ m c).1]; exact hc))⟩, fun h => h.elim⟩
  | alt a b iha ihb =>
    simp only [okE, Bool.and_eq_true] at ho
    exact ⟨fun hw => ⟨(iha ho.1).1 hw.1, hw.2.1, fun hc => (ihb ho.2).1 (hw.2.2 (by rw [(sem_phi hΦ m a).1]; exact hc))⟩, fun h => h.elim⟩
  | callN f as ih =>
    simp only [okE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ho
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    have hl := (ih ho.1.1).2 hw.1
    refine ⟨hl, hw.2.1, fun vs hv => ?_⟩
    have hlen := semA_len as vs hv
    have hin := semA_in hE as vs hl hv
    refine hD f vs (hw.2.2 vs (by rw [(sem_phi hΦ m as).2]; exact hv)) (by omega) hin ?_
    intro k hk r hr
    have hf := ho.2.resolve_left (fun h => by rw [none_ok hE hΓ as vs hl hv] at h; cases h)
    have h1 := fits_ok hE hΓ as 0 vs hl hv hf k (by omega) r (by rw [Nat.zero_add]; exact hr)
    have h2 := hG f k r hk hr
    rw [argM_get hin k (by omega)]; exact ⟨h2.1, h1.1, h1.2, h2.2⟩
  | acons a r iha ihr =>
    simp only [okE, Bool.and_eq_true] at ho
    exact ⟨fun h => h.elim, fun hw => ⟨(iha ho.1).1 hw.1, (ihr ho.2).2 hw.2⟩⟩
  | sh k q e ih => exact ⟨fun hw => ⟨hw.1, (ih ho).1 hw.2⟩, fun h => h.elim⟩
  | rf k q e ih => exact ⟨fun hw => ⟨hw.1, (ih ho).1 hw.2⟩, fun h => h.elim⟩
  | anil => exact ⟨fun h => h.elim, fun h => h⟩
theorem up_H (hE : @EnvOk B E2) (hΦ : E1.Φ = E2.Φ) (hG : ∀ f k r, k < P.ar f → P.G f k = some r → MINI ≤ r.1 ∧ r.2 ≤ M)
    (hD : ∀ f vs, E1.Dom f vs → vs.length = P.ar f → (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) → GSP (P.ar f) (argM vs) (P.G f) → E2.Dom f vs)
    {Γ : Ctx} (hΓ : GSP base m Γ) (xs : List (CmpOp × E)) : ∀ v, @okH B P.ar P.G base Γ xs = true → @wfH E1 base m v xs → @wfH E2 base m v xs := by
  induction xs with
  | nil => intro v _ _; trivial
  | cons x xs ih =>
    intro v ho hw
    simp only [okH, List.all_cons, Bool.and_eq_true] at ho
    have he : @semE E1 m x.2 = @semE E2 m x.2 := (sem_phi hΦ m x.2).1
    refine ⟨(up_E hE hΦ hG hD hΓ x.2 ho.1).1 hw.1, fun hc => ?_⟩
    have := ih _ ho.2 (hw.2 (by rw [he]; exact hc)); rw [he] at this; exact this
theorem up_Q (hE : @EnvOk B E2) (hΦ : E1.Φ = E2.Φ) (hG : ∀ f k r, k < P.ar f → P.G f k = some r → MINI ≤ r.1 ∧ r.2 ≤ M)
    (hD : ∀ f vs, E1.Dom f vs → vs.length = P.ar f → (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) → GSP (P.ar f) (argM vs) (P.G f) → E2.Dom f vs)
    {Γ : Ctx} (hΓ : GSP base m Γ) (c : Cn) (ho : @okQ B P.ar P.G base Γ c = true) (hw : @wfQ E1 base m c) : @wfQ E2 base m c := by
  induction c with
  | val e =>
    have key : @okE B P.ar P.G base Γ e = true → @wfA E1 base m e → @wfA E2 base m e := fun h => (up_E hE hΦ hG hD hΓ e h).1
    cases e with
    | cmp c l r =>
      simp only [okQ, Bool.and_eq_true] at ho
      exact ⟨(up_E hE hΦ hG hD hΓ l ho.1).1 hw.1, (up_E hE hΦ hG hD hΓ r ho.2).1 hw.2⟩
    | _ => exact key ho hw
  | ne l r =>
    simp only [okQ, Bool.and_eq_true] at ho
    exact ⟨(up_E hE hΦ hG hD hΓ l ho.1).1 hw.1, (up_E hE hΦ hG hD hΓ r ho.2).1 hw.2⟩
  | ch l xs =>
    simp only [okQ, Bool.and_eq_true] at ho
    exact ⟨(up_E hE hΦ hG hD hΓ l ho.1).1 hw.1, by rw [← (sem_phi hΦ m l).1]; exact up_H hE hΦ hG hD hΓ xs _ ho.2 hw.2⟩
  | and a b iha ihb =>
    simp only [okQ, Bool.and_eq_true] at ho
    exact ⟨iha ho.1 hw.1, fun h => ihb ho.2 (hw.2 (by rw [trQ_phi hΦ]; exact h))⟩
  | or a b iha ihb =>
    simp only [okQ, Bool.and_eq_true] at ho
    exact ⟨iha ho.1 hw.1, fun h => ihb ho.2 (hw.2 (by rw [trQ_phi hΦ]; exact h))⟩
theorem up_R (hE : @EnvOk B E2) (hΦ : E1.Φ = E2.Φ) (hG : ∀ f k r, k < P.ar f → P.G f k = some r → MINI ≤ r.1 ∧ r.2 ≤ M)
    (hD : ∀ f vs, E1.Dom f vs → vs.length = P.ar f → (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) → GSP (P.ar f) (argM vs) (P.G f) → E2.Dom f vs)
    (R : Rows) (Γ : Ctx) (hΓ : GSP base m Γ) (ho : @okR B P.ar P.G base Γ R = true) (hw : @wfR E1 base m R) : @wfR E2 base m R := by
  letI := B; letI := E2; haveI := hE
  induction R generalizing Γ with
  | nil => trivial
  | dflt e => exact (up_E hE hΦ hG hD hΓ e ho).1 hw
  | row c v rest iv ih =>
    simp only [okR, Bool.and_eq_true, Bool.or_eq_true] at ho
    have hq := up_Q hE hΦ hG hD hΓ c ho.1.1 hw.1
    refine ⟨hq, fun hc => ?_, fun hc => ?_⟩
    · have h1 := ho.1.2.resolve_left (fun hs => by rw [deadQ_ok hΓ c hq hs] at hc; cases hc)
      exact iv _ (cuP_ok c hΓ hq hc) h1 (hw.2.1 (by rw [trQ_phi hΦ]; exact hc))
    · have h1 := ho.2.resolve_left (fun hs => by rw [sureQ_ok hΓ c hq hs] at hc; cases hc)
      exact ih _ (cuP_ok c hΓ hq hc) h1 (hw.2.2 (by rw [trQ_phi hΦ]; exact hc))
end Up

/-- 呼びの検査: どの関数のどの呼びも、口の数が合い、実引数が仮引数の範囲に入る -/
structure Calls (A : Att) (P : Prog) (rg' : Nat → Option (Int × Int)) : Prop where
  bd : ∀ f k r, k < P.ar f → P.G f k = some r → MINI ≤ r.1 ∧ r.2 ≤ M
  ok : ∀ f, @okR { A with rg := rg' } P.ar P.G (P.ar f) (P.G f) (P.R f) = true

theorem dom_of_spec {A : Att} {P : Prog} {J : St → Nat → W} {rg' : Nat → Option (Int × Int)} (hT : Tab A P rg') (hC : Calls A P rg') (n : Nat) : ∀ f' f vs,
    (spec P n).Dom f vs → GSP (P.ar f) (argM vs) (P.G f) → (lev A P J n f').Dom f vs := by
  induction n with
  | zero => intro _ _ _ h; exact False.elim h
  | succ n ih =>
    intro f' f vs hd hG
    obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ @wfR (spec P n) _ _ _ := hd
    exact ⟨h1, h2, hG, up_R (lev_ok hT n f).1 (lev_spec A P J n f).1.symm hC.bd (fun g ws hg _ _ hg' => ih f g ws hg hg') (P.R f) (P.G f) hG (hC.ok f) h3⟩

/-- **関数の表と再帰**: 表の検査(`Tab`・`Calls`)を通ったプログラムでは、どの関数も、n 段のうちに止まる実引数(仮引数の範囲 `P.G` の中)をレジスタに置いて呼べば、
戻った時に答えが約束の読み方で置かれていて、呼んだ側の枠は変わらない。戻らずに罠 7 で止まるのは、読む所の演算か呼びの答えがちょうど最小値になる時だけ -/
theorem run_ok {A : Att} {P : Prog} (J : St → Nat → W) {rg' : Nat → Option (Int × Int)} (hT : Tab A P rg') (hC : Calls A P rg') (n f : Nat) (vs : List Int) (s : St)
    (hd : (spec P n).Dom f vs) (hG : GSP (P.ar f) (argM vs) (P.G f)) (hs : ∀ i (h : i < vs.length), (s.r i).toInt = vs[i]) :
    match (lev A P J n f).K f s with
    | none => (spec P n).Bad f vs
    | some t => t.m = s.m ∧ @AnsK A f ((spec P n).Φ f vs) (t.r 0) (t.r 17) := by
  have h := (lev_ok (J := J) hT n f).2.1.call f vs s (dom_of_spec hT hC n f f vs hd hG) hs
  rw [(lev_spec A P J n f).1, (lev_spec A P J n f).2] at h; exact h

/-! ## 有限個の関数の表から -/

/-- 関数 1 つの、本体と、処理系が決めた性質。`rg` は翻訳に使う答えの範囲、`nv` は「値を返さない」と言えるか -/
structure Fn where
  ar : Nat := 0
  G : List (Option (Int × Int)) := []
  R : Rows := .nil
  pr : Bool := true
  rm : Bool := true
  w1 : Bool := false
  rg : Option (Int × Int) := none
  nv : Bool := false
  sf : List Nat := []
def fnAt (L : List Fn) (f : Nat) : Fn := L.getD f {}
def progOf (L : List Fn) : Prog := ⟨fun f => (fnAt L f).ar, fun f k => (fnAt L f).G.getD k none, fun f => (fnAt L f).R⟩
@[reducible] def attOf (L : List Fn) : Att :=
  { pr := fun f => (fnAt L f).pr, rm := fun f => (fnAt L f).rm, w1 := fun f => (fnAt L f).w1, rg := fun f => (fnAt L f).rg, sf := fun f i => (fnAt L f).sf.contains i, slf := 0, me := false }
def rgOf (L : List Fn) (f : Nat) : Option (Int × Int) := if (fnAt L f).nv then none else (fnAt L f).rg
/-- 答えの性質の検査(全部の関数) -/
def chkTab (L : List Fn) : Bool := (List.range L.length).all fun f =>
  @chkRet { attOf L with rg := rgOf L } f ((progOf L).G f) ((progOf L).R f) &&
  @ckW (attF (attOf L) f) (@rootAwR (attF (attOf L) f) ((progOf L).G f) ((progOf L).R f)) true ((progOf L).G f) ((progOf L).R f) &&
  (match (fnAt L f).rg with | none => true | some r => decide (MINI ≤ r.1 ∧ r.1 ≤ M ∧ MINI ≤ r.2 ∧ r.2 ≤ M)) &&
  (decide ((progOf L).ar f ≤ CB) && chkD ((progOf L).ar f) (prolog ((progOf L).ar f) ++ codeF (attOf L) (progOf L) f) [some []])
/-- 呼びの検査(全部の関数) -/
def chkCalls (L : List Fn) : Bool := (List.range L.length).all fun f =>
  @okR { attOf L with rg := rgOf L } (progOf L).ar (progOf L).G ((progOf L).ar f) ((progOf L).G f) ((progOf L).R f) &&
  (fnAt L f).G.all (fun r => match r with | none => true | some r => decide (MINI ≤ r.1 ∧ r.2 ≤ M))

theorem fnAt_ge {L : List Fn} {f : Nat} (h : ¬ f < L.length) : fnAt L f = {} := by
  simp only [fnAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : L.length ≤ f), Option.getD_none]
theorem chkRet_nil [Att] {f : Nat} (Γ : Ctx) (h1 : Att.rm f = true) (h2 : Att.pr f = true) (h3 : Att.rg f = none) : chkRet f Γ .nil = true := by
  simp [chkRet, allR, h1, h2, h3]
theorem tab_of {L : List Fn} (h : chkTab L = true) : Tab (attOf L) (progOf L) (rgOf L) := by
  simp only [chkTab, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f r hr; simp only [rgOf] at hr; split at hr
    · cases hr
    · exact hr
  · intro f r hr
    by_cases hf : f < L.length
    · have := (h f hf).1.2; have hr : (fnAt L f).rg = some r := hr; rw [hr] at this; simpa using this
    · have hr : (fnAt L f).rg = some r := hr; rw [fnAt_ge hf] at hr; cases hr
  · intro f
    by_cases hf : f < L.length
    · exact (h f hf).1.1.1
    · have e := fnAt_ge hf
      have h1 : @Att.rm { attOf L with rg := rgOf L } f = true := by show (fnAt L f).rm = true; rw [e]
      have h2 : @Att.pr { attOf L with rg := rgOf L } f = true := by show (fnAt L f).pr = true; rw [e]
      have h3 : @Att.rg { attOf L with rg := rgOf L } f = none := by show rgOf L f = none; rw [rgOf, e]; rfl
      have h4 : (progOf L).R f = .nil := by show (fnAt L f).R = _; rw [e]
      rw [h4]; exact @chkRet_nil { attOf L with rg := rgOf L } f _ h1 h2 h3
  · intro f
    by_cases hf : f < L.length
    · exact (h f hf).1.1.2
    · have h4 : (progOf L).R f = .nil := by show (fnAt L f).R = _; rw [fnAt_ge hf]
      rw [h4]; simp [ckW]
  · intro f
    by_cases hf : f < L.length
    · simpa using (h f hf).2.1
    · show (fnAt L f).ar ≤ CB; rw [fnAt_ge hf]; exact Nat.zero_le _
  · intro f
    by_cases hf : f < L.length
    · exact (h f hf).2.2
    · have h1 : (progOf L).ar f = 0 := by show (fnAt L f).ar = 0; rw [fnAt_ge hf]
      have h4 : (progOf L).R f = .nil := by show (fnAt L f).R = _; rw [fnAt_ge hf]
      have h2 : (attOf L).pr f = true := by show (fnAt L f).pr = true; rw [fnAt_ge hf]
      unfold codeF bodyF; rw [h1, h4]
      have h3 : (attF (attOf L) f).me = true := h2
      simp only [rootAwR, compWT, compW, nomR, Bool.not_true, Bool.or_false, h3]; rfl
theorem calls_of {L : List Fn} (h : chkCalls L = true) : Calls (attOf L) (progOf L) (rgOf L) := by
  simp only [chkCalls, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  refine ⟨?_, ?_⟩
  · intro f k r _ hr
    have hr : (fnAt L f).G.getD k none = some r := hr
    by_cases hf : f < L.length
    · rw [List.getD_eq_getElem?_getD] at hr
      cases hg : (fnAt L f).G[k]? with
      | none => rw [hg] at hr; cases hr
      | some q =>
        rw [hg] at hr; have hr : q = some r := hr; subst hr
        have := (h f hf).2 _ (List.mem_of_getElem? hg); simpa using this
    · rw [fnAt_ge hf] at hr; cases hr
  · intro f
    by_cases hf : f < L.length
    · exact (h f hf).1
    · have e := fnAt_ge hf
      simp only [progOf, e, okR]

/-- 検査を走らせて通ったプログラムについての、最後の形 -/
theorem run_list {L : List Fn} (h1 : chkTab L = true) (h2 : chkCalls L = true) (J : St → Nat → W) (n f : Nat) (vs : List Int) (s : St)
    (hd : (spec (progOf L) n).Dom f vs) (hG : GSP (fnAt L f).ar (argM vs) ((progOf L).G f)) (hs : ∀ i (h : i < vs.length), (s.r i).toInt = vs[i]) :
    match (lev (attOf L) (progOf L) J n f).K f s with
    | none => (spec (progOf L) n).Bad f vs
    | some t => t.m = s.m ∧ @AnsK (attOf L) f ((spec (progOf L) n).Φ f vs) (t.r 0) (t.r 17) :=
  run_ok J (tab_of h1) (calls_of h2) n f vs s hd hG hs

/-! ## 例: 前提は空でない

`f : x ? (x < 1) : 5 | f (x - 1)`(下の行は自分への末尾の呼び)。x が 2 なら 3 段で止まり、答えは 5。輪の翻訳が、必ず 5 を置いて戻る -/
namespace RecEx
def body : Rows := .row (.val (.cmp .lt (.var 0) (.lit 1))) (.dflt (.lit 5)) (.dflt (.callN 0 (.acons (.op .sub (.var 0) (.lit 1)) .anil)))
def tab : List Fn := [{ ar := 1, G := [some (0, 5)], R := body, pr := false, rm := false, w1 := true, rg := some (5, 5), sf := [0] }]
theorem ok1 : chkTab tab = true := by decide
theorem ok2 : chkCalls tab = true := by decide
theorem sDom (P : Prog) (n g : Nat) (vs : List Int) : (spec P (n + 1)).Dom g vs = (vs.length = P.ar g ∧ (∀ v ∈ vs, MINI ≤ v ∧ v ≤ M) ∧ @wfR (spec P n) (P.ar g) (argM vs) (P.R g)) := rfl
theorem sPhi (P : Prog) (n g : Nat) (vs : List Int) : (spec P (n + 1)).Φ g vs = @semR (spec P n) (argM vs) (P.R g) := rfl
theorem sBad (P : Prog) (n g : Nat) (vs : List Int) : (spec P (n + 1)).Bad g vs = @HitR (spec P n) (argM vs) (P.R g) := rfl
/-- x が 0 の段 -/
theorem dom0 (n : Nat) : (spec (progOf tab) (n + 1)).Dom 0 [0] ∧ (spec (progOf tab) (n + 1)).Φ 0 [0] = some 5 ∧ ¬ (spec (progOf tab) (n + 1)).Bad 0 [0] := by
  rw [sDom, sPhi, sBad]
  simp [progOf, fnAt, tab, body, wfR, wfQ, wfA, semR, semE, trQ, trC, HitR, HitQ, Hit, argM, CmpOp.holds, MINI, M]
/-- 1 段上がるごとに、x が 1 つ大きい -/
theorem domS (n : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < 100) (h : (spec (progOf tab) n).Dom 0 [x] ∧ (spec (progOf tab) n).Φ 0 [x] = some 5 ∧ ¬ (spec (progOf tab) n).Bad 0 [x]) :
    (spec (progOf tab) (n + 1)).Dom 0 [x + 1] ∧ (spec (progOf tab) (n + 1)).Φ 0 [x + 1] = some 5 ∧ ¬ (spec (progOf tab) (n + 1)).Bad 0 [x + 1] := by
  have e : (argM [x + 1] 0).toInt = x + 1 := argM_get (by intro v hv; have : v = x + 1 := by simpa using hv
                                                          unfold MINI M; omega) 0 (by simp)
  have c : clampD (x + 1 - 1) = some x := by rw [show x + 1 - 1 = x by omega]; exact clampD_eq (by unfold MINI M; omega)
  have t : decide (x + 1 < 1) = false := by simp; omega
  letI := spec (progOf tab) n
  have hs : semE (argM [x + 1]) (.op .sub (.var 0) (.lit 1)) = some x := by simp only [semE, arithD, arithIntD, e, c]
  have ha : semA (argM [x + 1]) (.acons (.op .sub (.var 0) (.lit 1)) .anil) = some [x] := by simp only [semA, hs]
  have hq : trQ (argM [x + 1]) (.val (.cmp .lt (.var 0) (.lit 1))) = false := by simp only [trQ, semE, trC, e, CmpOp.holds]; exact t
  rw [sDom, sPhi, sBad]
  show (1 = 1 ∧ _ ∧ wfR 1 (argM [x + 1]) body) ∧ semR (argM [x + 1]) body = some 5 ∧ ¬ HitR (argM [x + 1]) body
  refine ⟨⟨rfl, by intro v hv; have : v = x + 1 := by simpa using hv
                   unfold MINI M; omega, ⟨by show 0 < 1; omega, by show (0:Int) ≤ 1 ∧ (1:Int) ≤ M; unfold M; omega⟩, fun h' => (by rw [hq] at h'; cases h'),
    fun _ => ⟨⟨⟨by show 0 < 1; omega, by show (0:Int) ≤ 1 ∧ (1:Int) ≤ M; unfold M; omega⟩, trivial⟩, by decide, fun vs hv => ?_⟩⟩, ?_, ?_⟩
  · rw [ha] at hv; cases hv; exact h.1
  · simp only [body, semR, hq, Bool.false_eq_true, ite_false]; simp only [semE, ha]; exact h.2.1
  · simp only [body, HitR, hq, Bool.false_eq_true, ite_false, HitQ, Hit]
    rintro ((h' | h') | ((h' | h' | h') | h') | ⟨vs, hv, hb⟩)
    · exact h'
    · exact h'
    · rw [hs] at h'; cases h'; unfold MINI at h0; omega
    · exact h'
    · exact h'
    · exact h'
    · rw [ha] at hv; cases hv
      rcases hb with hb | hb
      · exact h.2.2 hb
      · rw [h.2.1] at hb; cases hb
theorem dom : (spec (progOf tab) 3).Dom 0 [2] ∧ (spec (progOf tab) 3).Φ 0 [2] = some 5 ∧ ¬ (spec (progOf tab) 3).Bad 0 [2] :=
  domS 2 1 (by omega) (by omega) (domS 1 0 (by omega) (by omega) (dom0 0))
theorem run (J : St → Nat → W) (s : St) (h : (s.r 0).toInt = 2) : ∃ t, (lev (attOf tab) (progOf tab) J 3 0).K 0 s = some t ∧ t.m = s.m ∧ (t.r 0).toInt = 5 := by
  have hr := run_list ok1 ok2 J 3 0 [2] s dom.1 (by
    intro k hk r hr
    have : k = 0 := by have : k < 1 := hk; omega
    subst this; have hr : some (0, 5) = some r := hr; cases hr; simp [argM, MINI, M]) (by
    intro i hi; have : i = 0 := by simpa using hi
    subst this; exact h)
  cases hk : (lev (attOf tab) (progOf tab) J 3 0).K 0 s with
  | none => rw [hk] at hr; exact absurd hr dom.2.2
  | some t =>
    rw [hk] at hr; refine ⟨t, rfl, hr.1, ?_⟩
    have h2 := hr.2; rw [dom.2.1] at h2
    have h2 : some 5 = some (t.r 0).toInt := h2
    exact (Option.some.inj h2).symm
end RecEx

end SirZP
