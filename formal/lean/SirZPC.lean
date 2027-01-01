import SirZPE
/-!
# 既定の形(最小値を対で運ぶ)の、比べ・条件・枝の翻訳と意味保存(SirZPC、2027-01-01)

`SirZPE` の算術の式の上に、条件(比べ `< <= > >= =`・`&`・`|`・式の値)と、枝(行の並び)の翻訳を、今の処理系の規則で定める。

  * `cuP`: 枝の条件が成り立った・外れた所で分かる、名前の範囲(処理系の `cond_ranges`・`side_range`)。`SirZPE` の範囲の文脈 `Γ` を絞る。
  * `compQ`: 条件。成り立てば下へ流れ、外れれば、後ろの n 命令を飛ばす(処理系の `gen_cond`・`gen_cmp`)。
  * `compW`: 枝(処理系の `gen_cases`)。条件の成り立った最初の行の値が、`!_` でも答え(2026-12-31 の決め)。
実際の `sign_asm.py` の出力(`--no-peephole --no-opt --no-range`)との照合は `test_sirzpc_lean.py`、呼びを含む物は `test_sirzpk_lean.py`。
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SirZP
open SirZT
variable [Att]

/-! ## 条件で絞る範囲 -/

/-- 相手の辺 b の範囲。分からなくても、`<`・`>` で b が必ず値なら値域全体 -/
def rbP (Γ : Ctx) (b : E) (o : CmpOp) (truth : Bool) : Option (Int × Int) :=
  match rng Γ b with
  | some p => some p
  | none => if (o = .lt ∨ o = .gt) ∧ (truth || !mu Γ b) = true then some (MINI, M) else none

/-- `side_range`: `x_k o (rb の中の値)` から分かる x_k の範囲 -/
def sideP (Γ : Ctx) (k : Nat) (rb : Option (Int × Int)) (o : CmpOp) : Option (Nat × (Int × Int)) :=
  match rb with
  | none => none
  | some rb =>
      let cur := (Γ k).getD (MINI, M)
      if loOf cur rb.1 o > hiOf cur rb.2 o then none else some (k, (loOf cur rb.1 o, hiOf cur rb.2 o))

/-- 範囲が 1 点なら、その数 -/
def pt : Option (Int × Int) → Option Int
  | some p => if p.1 = p.2 then some p.1 else none
  | none => none

/-- `u ± d o y` を、u の絞りに直す -/
def aff1 (Γ : Ctx) (k : Nat) (add uright : Bool) (d : Int) (ry : Int × Int) (o : CmpOp) : Option (Nat × (Int × Int)) :=
  if add then sideP Γ k (some (ry.1 - d, ry.2 - d)) o
  else if uright then sideP Γ k (some (d - ry.2, d - ry.1)) (flipC o)
  else sideP Γ k (some (ry.1 + d, ry.2 + d)) o

def affP (Γ : Ctx) (x y : E) (o : CmpOp) (truth : Bool) : Option (Nat × (Int × Int)) :=
  match x with
  | .op op l r =>
      if op = .add ∨ op = .sub then
        match rng Γ y with
        | none => none
        | some ry =>
          if (truth || (rng Γ x).isSome) = true then
            match l, pt (rng Γ r) with
            | .var k, some d => aff1 Γ k (op = .add) (sqV l r) d ry o
            | _, _ => match r, pt (rng Γ l) with
              | .var k, some d => aff1 Γ k (op = .add) true d ry o
              | _, _ => none
          else none
      else none
  | _ => none

def sideOf (Γ : Ctx) (x y : E) (o : CmpOp) (truth : Bool) : Option (Nat × (Int × Int)) :=
  match x with
  | .var k => sideP Γ k (rbP Γ y o truth) o
  | _ => affP Γ x y o truth

def neR (p : Int × Int) (c : Int) : Int × Int := (if p.1 = c then p.1 + 1 else p.1, if p.2 = c then p.2 - 1 else p.2)
/-- `x = c` が外れた: x の範囲の端が c なら、端を 1 つ内へ -/
def neP (Γ : Ctx) (x y : E) : Option (Nat × (Int × Int)) :=
  match x, pt (rng Γ y) with
  | .var k, some c => match Γ k with
    | some p =>
        if (neR p c).1 ≤ (neR p c).2 then some (k, neR p c) else none
    | none => none
  | _, _ => none

/-- `cond_ranges`(比べ 1 つ)。両辺とも、もとの文脈から求めて、右の辺の物が後に勝つ -/
def cu1 (Γ : Ctx) (c : CmpOp) (l r : E) (truth : Bool) : Ctx :=
  if truth then updC (updC Γ (sideOf Γ l r c true)) (sideOf Γ r l (flipC c) true)
  else match negC c with
    | some o => updC (updC Γ (sideOf Γ l r o false)) (sideOf Γ r l (flipC o) false)
    | none => updC (updC Γ (neP Γ l r)) (neP Γ r l)

/-- `cond_ranges` の全体 -/
def cuP (Γ : Ctx) (c : Cn) (truth : Bool) : Ctx :=
  match c, truth with
  | .val (.cmp c l r), t => cu1 Γ c l r t
  | .val _, _ => Γ
  | .and a b, true => cuP (cuP Γ a true) b true
  | .and _ _, false => Γ
  | .or a b, false => cuP (cuP Γ a false) b false
  | .or a b, true => hullC (cuP Γ a true) (cuP Γ b true)

/-! ## 翻訳 -/

/-- 成り立たない時の条件 -/
def invC : CmpOp → Cond
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne

/-- 比べの項: 名前・字面でなければ求めて、枠に預ける(対で受ける項は、印も隣へ) -/
def opdC (Γ : Ctx) (base d : Nat) (e : E) : List H :=
  if simpleP e then [] else
    compP Γ base (imay Γ e) d e ++ ([h (.str 0 (base + d))] ++ (if imay Γ e then [h (.str 17 (base + d + 1))] else []))
def opdN (Γ : Ctx) (e : E) : Nat := if simpleP e then 0 else if imay Γ e then 2 else 1
def opdL (base d reg : Nat) (e : E) : I := if simpleP e then loadP reg e else .ldr reg (base + d)
/-- 項が `!_` なら外れへ(この塊の後ろの n 命令を飛ばす) -/
def unitB (Γ : Ctx) (base d reg n : Nat) (e : E) : List H :=
  if mu Γ e then
    (if imay Γ e then [h (.cmpR reg 13), h (.bc .ne 3), h (.ldr 16 (base + d + 1)), .j (.cbz 16 (n + 1))] else [h (.cmpR reg 13), h (.bc .eq (n + 1))])
  else []

/-- 比べ 1 つの条件 -/
def cmpC (Γ : Ctx) (base d n : Nat) (c : CmpOp) (l r : E) : List H :=
  let dr := d + opdN Γ l
  let ur := unitB Γ base dr 10 (n + 2) r
  opdC Γ base d l ++ (opdC Γ base dr r ++ ([h (opdL base d 9 l), h (opdL base dr 10 r)] ++
    ((if mu Γ l || mu Γ r then [h (.movz 13)] else []) ++ (unitB Γ base d 9 (ur.length + (n + 2)) l ++ (ur ++ [h (.cmpR 9 10), h (.bc (invC c) (n + 1))])))))

/-- 値の式の条件: `!_` なら外れ -/
def valC (Γ : Ctx) (base d n : Nat) (e : E) : List H :=
  compP Γ base (imay Γ e) d e ++
    (if imay Γ e then [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 2), .j (.cbz 17 (n + 1))]
     else if mu Γ e then [h (.movz 13), h (.cmpR 0 13), h (.bc .eq (n + 1))] else [])

/-- 処理系が左右を入れ替える比べ: 左が字面の 0 の大小の比べ(`0 < x` を `x > 0`)と、`1 <= x`・`1 >= x` -/
def zL (c : CmpOp) (l : E) : Bool := match cint l with
  | some n => (n = 0 ∧ c ≠ .eq) ∨ (n = 1 ∧ (c = .le ∨ c = .ge))
  | none => false

/-- 条件(処理系の `gen_cond`)。成り立てば下へ流れ、外れれば、この並びの後ろの n 命令を飛ばす -/
def compQ (Γ : Ctx) (base d : Nat) : Nat → Cn → List H
  | n, .val (.cmp c l r) => if zL c l then cmpC Γ base d n (flipC c) r l else cmpC Γ base d n c l r
  | n, .val e => valC Γ base d n e
  | n, .and a b => let B := compQ Γ base d n b; compQ Γ base d (n + B.length) a ++ B
  | n, .or a b => let B := compQ Γ base d n b; compQ Γ base d 1 a ++ ([h (.b (B.length + 1))] ++ B)

/-- 枝の値。`aw` は、答えを対で返すか -/
def compV (Γ : Ctx) (base d : Nat) (aw : Bool) (e : E) : List H :=
  compP Γ base (aw && imay Γ e) d e ++ (if aw && !imay Γ e then [.j (if kd Γ e = .w1 then .mov1 17 else .mov0 17)] else [])

/-- 枝(処理系の `gen_cases`)。条件は前の行までの範囲で、値は、この行の条件でも絞った範囲で翻訳する -/
def compW (base d : Nat) (aw : Bool) : Ctx → Rows → List H
  | _, .nil => [h (.movz 0)] ++ (if aw then [.j (.mov0 17), .j (.mov0 17)] else [])
  | Γ, .dflt e => compV Γ base d aw e
  | Γ, .row c v rest =>
      let V := compV (cuP Γ c true) base d aw v
      let R := compW base d aw (cuP Γ c false) rest
      compQ Γ base d (V.length + 1) c ++ (V ++ ([h (.b (R.length + 1))] ++ R))

/-- どの枝の値も、最小値に着かないと分かるか -/
def nomR : Ctx → Rows → Bool
  | _, .nil => true
  | Γ, .dflt e => nomin Γ e
  | Γ, .row c v rest => nomin (cuP Γ c true) v && nomR (cuP Γ c false) rest

/-- 関数の答えとしての枝: 対で返す関数(`Att.me`)か、最小値に着きうる枝なら、印も置く -/
def rootW (base : Nat) (R : Rows) : List H := compW base 0 (Att.me || !nomR (fun _ => none) R) (fun _ => none) R

variable [Env] [EnvOk]

/-! ## 意味 -/

/-- 比べが成り立つか(どちらかが `!_` なら外れ) -/
def trC (c : CmpOp) : Option Int → Option Int → Bool
  | some a, some b => c.holds a b
  | _, _ => false

/-- 条件が成り立つか -/
def trQ (m : Nat → W) : Cn → Bool
  | .val (.cmp c l r) => trC c (semE m l) (semE m r)
  | .val e => (semE m e).isSome
  | .and a b => trQ m a && trQ m b
  | .or a b => trQ m a || trQ m b

/-- 枝の値: 条件の成り立った最初の行の値(`!_` でも)。どの行も当たらなければ `!_` -/
def semR (m : Nat → W) : Rows → Option Int
  | .nil => none
  | .dflt e => semE m e
  | .row c v rest => if trQ m c then semE m v else semR m rest

/-- 扱う条件。`&` の右は左が成り立つ時だけ、`|` の右は左が外れた時だけ読むので、その時だけ求める(呼びの約束は、読まない所では要らない) -/
def wfQ (base : Nat) (m : Nat → W) : Cn → Prop
  | .val (.cmp _ l r) => wfA base m l ∧ wfA base m r
  | .val e => wfA base m e
  | .and a b => wfQ base m a ∧ (trQ m a = true → wfQ base m b)
  | .or a b => wfQ base m a ∧ (trQ m a = false → wfQ base m b)
/-- 扱う枝。値は条件が成り立つ時だけ、次の行は外れた時だけ -/
def wfR (base : Nat) (m : Nat → W) : Rows → Prop
  | .nil => True
  | .dflt e => wfA base m e
  | .row c v rest => wfQ base m c ∧ (trQ m c = true → wfA base m v) ∧ (trQ m c = false → wfR base m rest)

/-! ## 範囲の絞りは正しい -/

/-- 範囲が値域の中にある -/
def BdC (base : Nat) (Γ : Ctx) : Prop := ∀ k, k < base → ∀ r, Γ k = some r → MINI ≤ r.1 ∧ r.2 ≤ M
omit [Att] [Env] [EnvOk] in
theorem GSP.bd {base : Nat} {m : Nat → W} {Γ : Ctx} (h : GSP base m Γ) : BdC base Γ := fun k hk r hr => by have := h k hk r hr; exact ⟨this.1, this.2.2.2⟩

/-- 付ける範囲 `u` が、名前の値と合う -/
def UOk (base : Nat) (m : Nat → W) (u : Option (Nat × (Int × Int))) : Prop :=
  ∀ k r, u = some (k, r) → k < base → r.1 ≤ (m k).toInt ∧ (m k).toInt ≤ r.2
def UBd (base : Nat) (u : Option (Nat × (Int × Int))) : Prop := ∀ k r, u = some (k, r) → k < base → MINI ≤ r.1 ∧ r.2 ≤ M

omit [Att] [Env] [EnvOk] in
theorem upd_bd {base : Nat} {Γ : Ctx} {u : Option (Nat × (Int × Int))} (h : BdC base Γ) (hu : UBd base u) : BdC base (updC Γ u) := by
  intro j hj r hr
  cases u with
  | none => exact h j hj r hr
  | some p =>
    obtain ⟨k, q⟩ := p
    simp only [updC] at hr
    by_cases e : j = k
    · subst e; simp only [ite_true] at hr; cases hr; exact hu j r rfl hj
    · rw [ite_eq_right e] at hr; exact h j hj r hr
omit [Att] [Env] [EnvOk] in
theorem upd_ok {base : Nat} {m : Nat → W} {Γ : Ctx} {u : Option (Nat × (Int × Int))} (h : GSP base m Γ) (hb : UBd base u) (hu : UOk base m u) : GSP base m (updC Γ u) := by
  intro j hj r hr
  cases u with
  | none => exact h j hj r hr
  | some p =>
    obtain ⟨k, q⟩ := p
    simp only [updC] at hr
    by_cases e : j = k
    · subst e; simp only [ite_true] at hr; cases hr
      have a := hb j r rfl hj; have b := hu j r rfl hj; exact ⟨a.1, b.1, b.2, a.2⟩
    · rw [ite_eq_right e] at hr; exact h j hj r hr

omit [Att] [Env] [EnvOk] in
theorem sideP_bd {base : Nat} {Γ : Ctx} (h : BdC base Γ) (k : Nat) (rb : Option (Int × Int)) (o : CmpOp) : UBd base (sideP Γ k rb o) := by
  intro j r hr hj
  cases rb with
  | none => cases hr
  | some rb =>
    simp only [sideP] at hr
    split at hr
    · cases hr
    · cases hr
      have hc : MINI ≤ ((Γ k).getD (MINI, M)).1 ∧ ((Γ k).getD (MINI, M)).2 ≤ M := by
        cases hg : Γ k with
        | none => simp
        | some q => exact h k hj q hg
      cases o <;> simp only [loOf, hiOf] <;> omega
theorem sideP_ok {base : Nat} {m : Nat → W} {Γ : Ctx} (h : GSP base m Γ) (k : Nat) {rb : Option (Int × Int)} {o : CmpOp} {zb : Int}
    (hb : ∀ r, rb = some r → r.1 ≤ zb ∧ zb ≤ r.2) (ho : o.holds (m k).toInt zb = true) : UOk base m (sideP Γ k rb o) := by
  intro j r hr hj
  cases rb with
  | none => cases hr
  | some rb =>
    simp only [sideP] at hr
    split at hr
    · cases hr
    · cases hr
      have hc : ((Γ k).getD (MINI, M)).1 ≤ (m k).toInt ∧ (m k).toInt ≤ ((Γ k).getD (MINI, M)).2 := by
        cases hg : Γ k with
        | none => exact semE_in (base := base) (e := .var k) hj rfl
        | some q => have := h k hj q hg; exact ⟨this.2.1, this.2.2.1⟩
      have := hb rb rfl
      exact narrow_sound _ _ _ _ _ o hc.1 hc.2 this.1 this.2 ho

omit [Att] [Env] [EnvOk] in
theorem pt_ok {r : Option (Int × Int)} {d : Int} (h : pt r = some d) : r = some (d, d) := by
  cases r with
  | none => cases h
  | some p => simp only [pt] at h; split at h
              · cases h; rename_i h; rw [show p = (p.1, p.1) from Prod.ext rfl h.symm]
              · cases h
theorem rng_pt {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) {d : Int} (h : pt (rng Γ e) = some d) : semE m e = some d := by
  obtain ⟨z, hz, h1, h2⟩ := rng_ok hΓ hw (pt_ok h)
  rw [hz]; simp only at h1 h2; congr 1; omega
theorem rng_in {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) {z : Int} (hz : semE m e = some z) :
    ∀ r, rng Γ e = some r → r.1 ≤ z ∧ z ≤ r.2 := by
  intro r hr; obtain ⟨z', hz', h⟩ := rng_ok hΓ hw hr; rw [hz] at hz'; cases hz'; exact h

omit [Att] [Env] [EnvOk] in
theorem aff1_bd {base : Nat} {Γ : Ctx} (h : BdC base Γ) (k : Nat) (add ur : Bool) (d : Int) (ry : Int × Int) (o : CmpOp) : UBd base (aff1 Γ k add ur d ry o) := by
  cases add <;> cases ur <;> simp only [aff1, ite_true, ite_false, Bool.false_eq_true] <;> exact sideP_bd h _ _ _
theorem aff1_ok {base : Nat} {m : Nat → W} {Γ : Ctx} (h : GSP base m Γ) {k : Nat} {add ur : Bool} {d zx zy : Int} {ry : Int × Int} {o : CmpOp}
    (hy : ry.1 ≤ zy ∧ zy ≤ ry.2) (ho : o.holds zx zy = true)
    (hx : zx = if add then (m k).toInt + d else if ur then d - (m k).toInt else (m k).toInt - d) : UOk base m (aff1 Γ k add ur d ry o) := by
  cases add
  · cases ur
    · simp only [aff1, ite_true, ite_false, Bool.false_eq_true]
      refine sideP_ok h k (zb := zy + d) (by intro r hr; cases hr; simp only; omega) ?_
      simp only [ite_false, Bool.false_eq_true] at hx
      cases o <;> simp only [CmpOp.holds, decide_eq_true_eq] at ho ⊢ <;> omega
    · simp only [aff1, ite_true, ite_false, Bool.false_eq_true]
      refine sideP_ok h k (zb := d - zy) (by intro r hr; cases hr; simp only; omega) ?_
      simp only [ite_true, ite_false, Bool.false_eq_true] at hx
      cases o <;> simp only [CmpOp.holds, flipC, decide_eq_true_eq] at ho ⊢ <;> omega
  · simp only [aff1, ite_true]
    refine sideP_ok h k (zb := zy - d) (by intro r hr; cases hr; simp only; omega) ?_
    simp only [ite_true] at hx
    cases o <;> simp only [CmpOp.holds, decide_eq_true_eq] at ho ⊢ <;> omega

omit [Env] [EnvOk] in
theorem affP_bd {base : Nat} {Γ : Ctx} (h : BdC base Γ) (x y : E) (o : CmpOp) (t : Bool) : UBd base (affP Γ x y o t) := by
  have hn : UBd base none := by intro k r h; cases h
  unfold affP
  split
  · split
    · split
      · exact hn
      · split
        · split
          · exact aff1_bd h _ _ _ _ _ _
          · split
            · exact aff1_bd h _ _ _ _ _ _
            · exact hn
        · exact hn
    · exact hn
  · exact hn

/-- `affP` が付ける範囲は正しい(両方が値で、比べが成り立つ時) -/
theorem affP_ok {base : Nat} {m : Nat → W} {Γ : Ctx} (h : GSP base m Γ) {x y : E} (hwx : wfA base m x) (hwy : wfA base m y) {o : CmpOp} {t : Bool} {zx zy : Int}
    (hx : semE m x = some zx) (hy : semE m y = some zy) (ho : o.holds zx zy = true) : UOk base m (affP Γ x y o t) := by
  have hn : UOk base m none := by intro k r h; cases h
  cases x with
  | op op l r =>
    simp only [affP]
    split
    · rename_i hop
      cases hry : rng Γ y with
      | none => exact hn
      | some ry =>
        have hyr := rng_in h hwy hy ry hry
        simp only
        split
        · rename_i hcond
          simp only [semE] at hx
          split
          · rename_i k d hd
            have hr := rng_pt h hwx.2 hd
            rw [hr] at hx; simp only [semE, arithD] at hx
            refine aff1_ok h hyr ho ?_
            rcases hop with rfl | rfl
            · simp only [arithIntD] at hx; have := clampD_in hx; simp; omega
            · simp only [arithIntD] at hx; have := clampD_in hx; simp
              split
              · rename_i hs
                have : r = .var k := by cases r <;> simp [sqV] at hs; rw [hs]
                subst this; simp only [semE] at hr; cases hr; omega
              · omega
          · rename_i hno
            split
            · rename_i k d hd
              have hl := rng_pt h hwx.1 hd
              rw [hl] at hx; simp only [semE, arithD] at hx
              refine aff1_ok h hyr ho ?_
              rcases hop with rfl | rfl
              · simp only [arithIntD] at hx; have := clampD_in hx; simp; omega
              · simp only [arithIntD] at hx; have := clampD_in hx; simp; omega
            · exact hn
        · exact hn
    · exact hn
  | _ => exact hn

omit [Env] [EnvOk] in
theorem sideOf_bd {base : Nat} {Γ : Ctx} (h : BdC base Γ) (x y : E) (o : CmpOp) (t : Bool) : UBd base (sideOf Γ x y o t) := by
  unfold sideOf; split
  · exact sideP_bd h _ _ _
  · exact affP_bd h _ _ _ _

/-- 両方が値で比べが成り立つなら、`sideOf` が付ける範囲は正しい -/
theorem sideOf_ok {base : Nat} {m : Nat → W} {Γ : Ctx} (h : GSP base m Γ) {x y : E} (hwx : wfA base m x) (hwy : wfA base m y) {o : CmpOp} {t : Bool} {zx zy : Int}
    (hx : semE m x = some zx) (hy : semE m y = some zy) (ho : o.holds zx zy = true) : UOk base m (sideOf Γ x y o t) := by
  unfold sideOf; split
  · simp only [semE] at hx; cases hx
    refine sideP_ok h _ (zb := zy) ?_ ho
    intro r hr; unfold rbP at hr
    cases hy' : rng Γ y with
    | some p => rw [hy'] at hr; cases hr; exact rng_in h hwy hy _ hy'
    | none => rw [hy'] at hr; simp only at hr; split at hr
              · cases hr; exact semE_in hwy hy
              · cases hr
  · exact affP_ok h hwx hwy hx hy ho

/-- 外れた側で範囲が付くのは、両辺が必ず値の時だけ -/
theorem sideOf_vals {base : Nat} {m : Nat → W} {Γ : Ctx} (h : GSP base m Γ) {x y : E} (hwx : wfA base m x) (hwy : wfA base m y) {o : CmpOp}
    {u : Nat × (Int × Int)} (hu : sideOf Γ x y o false = some u) : ∃ zx zy, semE m x = some zx ∧ semE m y = some zy := by
  have hyv : ∀ r, rng Γ y = some r → ∃ zy, semE m y = some zy := fun r hr => by obtain ⟨z, hz, _⟩ := rng_ok (m := m) h hwy hr; exact ⟨z, hz⟩
  unfold sideOf at hu; split at hu
  · rename_i k
    refine ⟨(m k).toInt, ?_⟩
    have : ∃ zy, semE m y = some zy := by
      cases hr : rng Γ y with
      | some p => exact hyv p hr
      | none =>
        by_cases hm : mu Γ y = true
        · simp [rbP, hr, hm, sideP] at hu
        · exact (an_ok (m := m) h hwy).2 (by simpa [mu] using hm)
    obtain ⟨zy, hz⟩ := this; exact ⟨zy, rfl, hz⟩
  · unfold affP at hu; split at hu
    · split at hu
      · cases hr : rng Γ y with
        | none => rw [hr] at hu; cases hu
        | some ry =>
          obtain ⟨zy, hzy⟩ := hyv ry hr
          rw [hr] at hu; simp only at hu
          split at hu
          · rename_i hc
            simp only [Bool.false_or] at hc
            obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hc
            obtain ⟨zx, hzx, _⟩ := rng_ok (m := m) h hwx hp
            exact ⟨zx, zy, hzx, hzy⟩
          · cases hu
      · cases hu
    · cases hu

omit [Env] [EnvOk] in
theorem neP_bd {base : Nat} {Γ : Ctx} (h : BdC base Γ) (x y : E) : UBd base (neP Γ x y) := by
  intro j r hr hj
  unfold neP at hr
  split at hr
  · rename_i k c hc
    split at hr
    · rename_i p hp
      split at hr
      · cases hr; have := h _ hj p hp; simp only [neR]; constructor <;> split <;> omega
      · cases hr
    · cases hr
  · cases hr
theorem neP_ok {base : Nat} {m : Nat → W} {Γ : Ctx} (h : GSP base m Γ) {x y : E} (hwy : wfA base m y)
    (ht : trC .eq (semE m x) (semE m y) = false) : UOk base m (neP Γ x y) := by
  intro j r hr hj
  unfold neP at hr
  split at hr
  · rename_i k c hc
    have hy := rng_pt h hwy hc
    rw [hy] at ht; simp only [semE, trC, CmpOp.holds, decide_eq_false_iff_not] at ht
    split at hr
    · rename_i p hp
      split at hr
      · cases hr; have := h _ hj p hp; simp only [neR]; constructor <;> split <;> omega
      · cases hr
    · cases hr
  · cases hr

omit [Env] [EnvOk] in
theorem cu1_bd {base : Nat} {Γ : Ctx} (h : BdC base Γ) (c : CmpOp) (l r : E) (t : Bool) : BdC base (cu1 Γ c l r t) := by
  unfold cu1; split
  · exact upd_bd (upd_bd h (sideOf_bd h _ _ _ _)) (sideOf_bd h _ _ _ _)
  · split
    · exact upd_bd (upd_bd h (sideOf_bd h _ _ _ _)) (sideOf_bd h _ _ _ _)
    · exact upd_bd (upd_bd h (neP_bd h _ _)) (neP_bd h _ _)

omit [Att] [Env] [EnvOk] in
theorem trC_flip (c : CmpOp) (a b : Option Int) : trC (flipC c) b a = trC c a b := by
  cases a <;> cases b <;> simp only [trC]; exact flip_holds c _ _

theorem cu1_ok {base : Nat} {m : Nat → W} {Γ : Ctx} (h : GSP base m Γ) {c : CmpOp} {l r : E} (hwl : wfA base m l) (hwr : wfA base m r) {t : Bool}
    (ht : trC c (semE m l) (semE m r) = t) : GSP base m (cu1 Γ c l r t) := by
  have hb := h.bd
  have val : ∀ {a b : Option Int} {c : CmpOp}, trC c a b = true → ∃ x y, a = some x ∧ b = some y ∧ c.holds x y = true := by
    intro a b c hh; cases a <;> cases b <;> simp only [trC, Bool.false_eq_true] at hh; exact ⟨_, _, rfl, rfl, hh⟩
  cases t with
  | true =>
    simp only [cu1, ite_true]
    obtain ⟨x, y, hx, hy, ho⟩ := val ht
    refine upd_ok (upd_ok h (sideOf_bd hb _ _ _ _) (sideOf_ok h hwl hwr hx hy ho)) (sideOf_bd hb _ _ _ _) (sideOf_ok h hwr hwl hy hx ?_)
    rw [flip_holds]; exact ho
  | false =>
    simp only [cu1, Bool.false_eq_true, ite_false]
    split
    · rename_i o hn
      have h1 : UOk base m (sideOf Γ l r o false) := by
        intro j q hq hj
        obtain ⟨x, y, hx, hy⟩ := sideOf_vals (m := m) h hwl hwr hq
        rw [hx, hy] at ht
        exact sideOf_ok h hwl hwr hx hy (neg_holds c o hn x y ht) j q hq hj
      have h2 : UOk base m (sideOf Γ r l (flipC o) false) := by
        intro j q hq hj
        obtain ⟨y, x, hy, hx⟩ := sideOf_vals (m := m) h hwr hwl hq
        rw [hx, hy] at ht
        exact sideOf_ok h hwr hwl hy hx (by rw [flip_holds]; exact neg_holds c o hn x y ht) j q hq hj
      exact upd_ok (upd_ok h (sideOf_bd hb _ _ _ _) h1) (sideOf_bd hb _ _ _ _) h2
    · rename_i hn
      have : c = .eq := by cases c <;> simp [negC] at hn <;> rfl
      subst this
      refine upd_ok (upd_ok h (neP_bd hb _ _) (neP_ok h hwr ht)) (neP_bd hb _ _) (neP_ok h hwl ?_)
      rw [← trC_flip]; exact ht

omit [Att] [Env] [EnvOk] in
theorem hull_bd {base : Nat} {Γ Δ : Ctx} (h1 : BdC base Γ) (h2 : BdC base Δ) : BdC base (hullC Γ Δ) := by
  intro k hk r hr
  simp only [hullC] at hr
  split at hr
  · rename_i p q hp hq; cases hr; have := h1 k hk p hp; have := h2 k hk q hq; simp only; omega
  · cases hr
omit [Att] [Env] [EnvOk] in
theorem hull_ok {base : Nat} {m : Nat → W} {Γ Δ : Ctx} (b1 : BdC base Γ) (b2 : BdC base Δ) (h : GSP base m Γ ∨ GSP base m Δ) : GSP base m (hullC Γ Δ) := by
  intro k hk r hr
  have hb := hull_bd b1 b2 k hk r hr
  refine ⟨hb.1, ?_⟩
  simp only [hullC] at hr
  split at hr
  · rename_i p q hp hq; cases hr
    rcases h with h | h
    · have := h k hk p hp; simp only at hb ⊢; omega
    · have := h k hk q hq; simp only at hb ⊢; omega
  · cases hr

omit [Env] [EnvOk] in
theorem cuP_bd {base : Nat} (c : Cn) {Γ : Ctx} (h : BdC base Γ) (t : Bool) : BdC base (cuP Γ c t) := by
  induction c generalizing Γ t with
  | val e => cases e <;> first | exact cu1_bd h _ _ _ _ | (cases t <;> exact h)
  | and a b iha ihb => cases t with
    | true => exact ihb (iha h true) true
    | false => exact h
  | or a b iha ihb => cases t with
    | true => exact hull_bd (iha h true) (ihb h true)
    | false => exact ihb (iha h false) false

/-- **枝の条件で絞った範囲は正しい**: 条件が成り立った(外れた)所では、絞った範囲に名前の値がある -/
theorem cuP_ok {base : Nat} {m : Nat → W} (c : Cn) {Γ : Ctx} (h : GSP base m Γ) (hw : wfQ base m c) {t : Bool} (ht : trQ m c = t) : GSP base m (cuP Γ c t) := by
  induction c generalizing Γ t with
  | val e => cases e with
    | cmp c l r => exact cu1_ok h hw.1 hw.2 ht
    | _ => cases t <;> exact h
  | and a b iha ihb => cases t with
    | true =>
      simp only [trQ, Bool.and_eq_true] at ht
      exact ihb (iha h hw.1 ht.1) (hw.2 ht.1) ht.2
    | false => exact h
  | or a b iha ihb => cases t with
    | true =>
      simp only [trQ, Bool.or_eq_true] at ht
      refine hull_ok (cuP_bd a h.bd true) (cuP_bd b h.bd true) ?_
      cases ha : trQ m a
      · exact Or.inr (ihb h (hw.2 ha) (by rw [ha] at ht; simpa using ht))
      · exact Or.inl (iha h hw.1 ha)
    | false =>
      simp only [trQ, Bool.or_eq_false_iff] at ht
      exact ihb (iha h hw.1 ht.1) (hw.2 ht.1) ht.2

/-! ## 条件の翻訳の正しさ -/

/-- 預けた項: 後で(枠の `base + d + opdN` より前が同じ状態から)取り出せば、値の語がレジスタに、印が枠にある -/
def Ldd (Γ : Ctx) (base d : Nat) (e : E) (v : Option Int) (m : Nat → W) : Prop :=
  ∀ (u : St) (reg : Nat), (∀ i, i < base + d + opdN Γ e → u.m i = m i) →
    ∃ x f u', actH (h (opdL base d reg e)) u = some (0, u') ∧ u'.m = u.m ∧ u'.r reg = x ∧ (∀ i, i ≠ reg → u'.r i = u.r i) ∧
      PostE Γ (imay Γ e) e v x f ∧ (imay Γ e = true → u.m (base + d + 1) = f)

theorem opdC_ok {Γ : Ctx} {base d : Nat} {e : E} {s : St} (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) :
    WP (opdC Γ base d e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ Ldd Γ base d e (semE s.m e) t.m) := by
  cases hs : simpleP e
  · simp only [opdC, hs, Bool.false_eq_true, ite_false]
    apply WP.append
    refine WP.mono (compP_ok base e (imay Γ e) d s hΓ hw) id ?_
    rintro k t ⟨rfl, hm, hp⟩
    refine WP.append (a := [h (.str 0 (base + d))]) (wp_act rfl ?_)
    generalize hS1 : stepJ (.i (.str 0 (base + d))) t = s1
    have r1 : s1.r = t.r := by rw [← hS1]; rfl
    have m1 : s1.m (base + d) = t.r 0 := by rw [← hS1]; simp [stepJ, step]
    have m1' : ∀ i, i < base + d → s1.m i = s.m i := by intro i hi; rw [← hm i hi, ← hS1]; simp [stepJ, step]; omega
    have hL : ∀ (t' : St), t'.m (base + d) = t.r 0 → (imay Γ e = true → t'.m (base + d + 1) = t.r 17) → Ldd Γ base d e (semE s.m e) t'.m := by
      intro t' h0 h1 u reg hu
      have hN : 1 ≤ opdN Γ e := by simp only [opdN, hs, Bool.false_eq_true, ite_false]; split <;> omega
      refine ⟨t.r 0, t.r 17, stepJ (.i (.ldr reg (base + d))) u, by simp only [opdL, hs, Bool.false_eq_true, ite_false]; rfl, rfl, ?_, ?_, hp, ?_⟩
      · simp [stepJ, step, St.set]; rw [hu _ (by omega)]; exact h0
      · intro i hi; simp [stepJ, step, St.set, hi]
      · intro hi
        have hN2 : opdN Γ e = 2 := by simp only [opdN, hs, hi, Bool.false_eq_true, ite_false, ite_true]
        rw [hu _ (by omega)]; exact h1 hi
    cases hi : imay Γ e
    · exact ⟨rfl, m1', hL s1 m1 (fun h => by rw [hi] at h; cases h)⟩
    · refine wp_act rfl ⟨rfl, ?_, hL _ ?_ ?_⟩
      · intro i hi; rw [← m1' i hi]; simp [stepJ, step]; omega
      · simp [stepJ, step]; exact m1
      · intro _; simp [stepJ, step, r1]
  · simp only [opdC, hs, ite_true]
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    intro u reg hu
    obtain ⟨hi, hf⟩ := simple_facts Γ hs
    obtain ⟨t, h1, h2, h3, h4⟩ := hf u.m base (wfA_congr hw (fun i hi => hu i (by omega))) u reg rfl
    refine ⟨t.r reg, t.r 17, t, by simp only [opdL, hs, ite_true]; exact h1, h2, rfl, h3, ?_, fun h => by rw [hi] at h; cases h⟩
    rw [hi, ← semE_congr hw (fun i hi => hu i (by omega))]; exact h4

/-- 見分けと種類のつながり: `!_` になりえないなら値、なりうる 1 語の項は `NICHE` が `!_`、対の項は印で読む -/
theorem unit_read {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) {x f : W} (hp : PostE Γ (imay Γ e) e (semE m e) x f) :
    (mu Γ e = false → (semE m e).isSome = true) ∧
    (mu Γ e = true → imay Γ e = false → (semE m e).isSome = decide (x ≠ NICHE)) ∧
    (imay Γ e = true → (semE m e).isSome = (decide (x ≠ NICHE) || decide (f ≠ 0))) ∧
    ((semE m e).isSome = true → semE m e = some x.toInt) := by
  obtain ⟨a, b, c⟩ := opd_ok hΓ hw hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm; obtain ⟨z, hz⟩ := (an_ok (m := m) hΓ hw).2 hm; rw [hz]; rfl
  · intro hm hi
    have : kd Γ e = .may := by unfold kd; rw [hi, hm]; rfl
    rw [← a, this]; simp only [decK, decode]; by_cases hx : x = NICHE <;> simp [hx]
  · intro hi
    have : kd Γ e = .pair := by unfold kd; rw [hi]; rfl
    rw [← a, this]; simp only [decK, decodeP]; by_cases hx : x = NICHE <;> by_cases hf : f = 0#64 <;> simp [hx, hf]
  · intro hs
    rw [← a] at hs ⊢
    rw [decK_eq _ _ _ b] at hs ⊢
    cases hpr : present (kd Γ e) x f
    · rw [hpr] at hs; cases hs
    · rfl

theorem unitB_ok {Γ : Ctx} {m : Nat → W} {base d reg n : Nat} {e : E} {s : St} {T : Prop} (hΓ : GSP base m Γ) (hw : wfA base m e) {x f : W}
    (hp : PostE Γ (imay Γ e) e (semE m e) x f) (hx : s.r reg = x) (hf : imay Γ e = true → s.m (base + d + 1) = f) (h13 : mu Γ e = true → s.r 13 = NICHE) :
    WP (unitB Γ base d reg n e) 0 s T (fun k t => k = (if (semE m e).isSome = true then 0 else n) ∧ t.m = s.m ∧ ∀ i, i ≠ 16 → t.r i = s.r i) := by
  obtain ⟨u1, u3, u4, -⟩ := unit_read hΓ hw hp
  unfold unitB
  cases hm : mu Γ e
  · simp only [Bool.false_eq_true, ite_false]; rw [u1 hm]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · simp only [ite_true]
    have h13 := h13 hm
    cases hi : imay Γ e
    · rw [u3 hm hi]
      by_cases hn : x = NICHE
      · have hc : (s.r reg = s.r 13) = True := by rw [hx, h13, hn]; simp
        simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, Cond.holds, hc, hn]
      · have hc : (s.r reg = s.r 13) = False := by rw [hx, h13]; simp [hn]
        simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, Cond.holds, hc, hn]
    · rw [u4 hi]
      have hf := hf hi
      by_cases hn : x = NICHE
      · have hc : (s.r reg = s.r 13) = True := by rw [hx, h13, hn]; simp
        by_cases hz : f = 0#64
        · simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, St.set, Cond.holds, hc, hn, hf, hz]
          intro i hi h16; exact absurd h16 hi
        · simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, St.set, Cond.holds, hc, hn, hf, hz]
          intro i hi h16; exact absurd h16 hi
      · have hc : (s.r reg = s.r 13) = False := by rw [hx, h13]; simp [hn]
        simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, Cond.holds, hc, hn]

omit [Att] [Env] [EnvOk] in
theorem invC_ok (s : St) (c : CmpOp) (a b : W) : (invC c).holds (s.flagsSub a b) = !c.holds a.toInt b.toInt := by
  cases c <;> simp only [invC, CmpOp.holds, hold_lt, hold_ge, hold_gt, hold_le, hold_ne] <;> rw [← decide_not] <;> apply decide_eq_decide.2 <;> omega

omit [Env] [EnvOk] in
theorem unitB_len (Γ : Ctx) (base d reg n n' : Nat) (e : E) : (unitB Γ base d reg n e).length = (unitB Γ base d reg n' e).length := by
  unfold unitB; split
  · split <;> rfl
  · rfl

omit [Att] [Env] [EnvOk] in
theorem skip_b (b : Bool) (n : Nat) : (if (!b) = true then n + 1 - 1 else 0) = if b = true then 0 else n := by cases b <;> simp

/-- 比べ 1 つの条件 -/
theorem cmpC_ok {Γ : Ctx} {base d n : Nat} {c : CmpOp} {l r : E} {s : St} (hΓ : GSP base s.m Γ) (hwl : wfA base s.m l) (hwr : wfA base s.m r) :
    WP (cmpC Γ base d n c l r) 0 s (Hit s.m l ∨ Hit s.m r)
      (fun k t => k = (if trC c (semE s.m l) (semE s.m r) = true then 0 else n) ∧ ∀ i, i < base + d → t.m i = s.m i) := by
  unfold cmpC
  simp only
  apply WP.append
  refine WP.mono (opdC_ok hΓ hwl) Or.inl ?_
  rintro k t ⟨rfl, tm, tl⟩
  have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
  apply WP.append
  refine WP.mono (opdC_ok (hΓ.congr tb) (wfA_congr hwr tb)) (fun h => Or.inr (Hit_congr hwr tb h)) ?_
  rintro k t2 ⟨rfl, tm2, tr⟩
  rw [semE_congr hwr tb] at tr
  have tm2' : ∀ i, i < base + d → t2.m i = s.m i := fun i hi => by rw [tm2 i (by omega)]; exact tm i hi
  -- 二つの取り出し
  obtain ⟨x, fx, u1, a1, a2, a3, a4, a5, a6⟩ := tl t2 9 (fun i hi => tm2 i (by omega))
  obtain ⟨y, fy, u2, b1, b2, b3, b4, b5, b6⟩ := tr u1 10 (fun i hi => by rw [a2])
  have hload : WP [h (opdL base d 9 l), h (opdL base (d + opdN Γ l) 10 r)] 0 t2 (Hit s.m l ∨ Hit s.m r) (fun k t => k = 0 ∧ t = u2) := by
    simp only [WP, ex, a1, b1]; exact ⟨trivial, trivial⟩
  apply WP.append
  refine WP.mono hload id ?_
  rintro k t' ⟨rfl, rfl⟩
  have h9 : t'.r 9 = x := by rw [b4 9 (by omega)]; exact a3
  have hm : t'.m = t2.m := by rw [b2, a2]
  -- 印のビット列
  apply WP.append
  have h13 : WP (if (mu Γ l || mu Γ r) = true then [h (.movz 13)] else []) 0 t' (Hit s.m l ∨ Hit s.m r)
      (fun k t => k = 0 ∧ t.m = t'.m ∧ t.r 9 = x ∧ t.r 10 = y ∧ ((mu Γ l || mu Γ r) = true → t.r 13 = NICHE)) := by
    cases hu : (mu Γ l || mu Γ r)
    · exact ⟨rfl, rfl, h9, b3, fun h => by cases h⟩
    · refine wp_act rfl ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp [stepJ, step, St.set, h9, b3]
  refine WP.mono h13 id ?_
  rintro k t3 ⟨rfl, m3, r9, r10, r13⟩
  have hΓ' : GSP base s.m Γ := hΓ
  -- 左
  apply WP.append
  refine WP.mono (unitB_ok hΓ hwl a5 r9 (fun hi => by rw [m3, hm, ← a6 hi]) (fun hu => r13 (by simp [hu]))) id ?_
  rintro k t4 ⟨rfl, m4, e4⟩
  have sl := (unit_read hΓ hwl a5).2.2.2
  have sr := (unit_read hΓ hwr b5).2.2.2
  have frame : ∀ i, i < base + d → t4.m i = s.m i := fun i hi => by rw [m4, m3, hm]; exact tm2' i hi
  cases hvl : semE s.m l with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, trC]
    refine WP.skip (k := n) (by simp; omega) ⟨rfl, frame⟩
  | some zl =>
    have hxl : x.toInt = zl := by have := sl (by rw [hvl]; rfl); rw [hvl] at this; cases this; rfl
    simp only [Option.isSome_some, ite_true]
    -- 右
    apply WP.append
    refine WP.mono (unitB_ok hΓ hwr b5 (s := t4) (by rw [e4 10 (by omega)]; exact r10) (fun hi => by rw [m4, m3, b2, ← b6 hi]) (fun hu => by rw [e4 13 (by omega)]; exact r13 (by simp [hu]))) id ?_
    rintro k t5 ⟨rfl, m5, e5⟩
    have frame5 : ∀ i, i < base + d → t5.m i = s.m i := fun i hi => by rw [m5]; exact frame i hi
    cases hvr : semE s.m r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, trC]
      exact WP.skip (k := n) (by simp; omega) ⟨rfl, frame5⟩
    | some zr =>
      have hyr : y.toInt = zr := by have := sr (by rw [hvr]; rfl); rw [hvr] at this; cases this; rfl
      simp only [Option.isSome_some, ite_true, trC]
      have q9 : t5.r 9 = x := by rw [e5 9 (by omega), e4 9 (by omega)]; exact r9
      have q10 : t5.r 10 = y := by rw [e5 10 (by omega), e4 10 (by omega)]; exact r10
      simp only [WP, ex, actH, actJ, stepJ, step, q9, q10]
      have hh := invC_ok { t5 with pc := t5.pc + 1 } c x y
      rw [hxl, hyr] at hh
      rw [hh]
      refine ⟨?_, frame5⟩
      exact skip_b _ _

/-- 値の式の条件 -/
theorem valC_ok {Γ : Ctx} {base d n : Nat} {e : E} {s : St} (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) :
    WP (valC Γ base d n e) 0 s (Hit s.m e) (fun k t => k = (if (semE s.m e).isSome = true then 0 else n) ∧ ∀ i, i < base + d → t.m i = s.m i) := by
  unfold valC
  apply WP.append
  refine WP.mono (compP_ok base e (imay Γ e) d s hΓ hw) id ?_
  rintro k t ⟨rfl, tm, tp⟩
  obtain ⟨u1, u3, u4, -⟩ := unit_read hΓ hw tp
  cases hi : imay Γ e
  · cases hm : mu Γ e
    · rw [u1 hm]; exact ⟨rfl, tm⟩
    · rw [u3 hm hi]
      by_cases hn : t.r 0 = NICHE
      · simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, St.set, Cond.holds, hn]; exact tm
      · simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, St.set, Cond.holds, hn]; exact tm
  · rw [u4 hi]
    by_cases hn : t.r 0 = NICHE
    · by_cases hz : t.r 17 = 0#64
      · simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, St.set, Cond.holds, hn, hz]; exact tm
      · simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, St.set, Cond.holds, hn, hz]; exact tm
    · simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, St.set, Cond.holds, hn]; exact tm

/-- 条件を読む間に、途中の演算の値がちょうど最小値になる(`&`・`|` の右は、読む時だけ) -/
def HitQ (m : Nat → W) : Cn → Prop
  | .val (.cmp _ l r) => Hit m l ∨ Hit m r
  | .val e => Hit m e
  | .and a b => HitQ m a ∨ (trQ m a = true ∧ HitQ m b)
  | .or a b => HitQ m a ∨ (trQ m a = false ∧ HitQ m b)

omit [Att] [EnvOk] in
theorem trQ_congr {m m' : Nat → W} {base : Nat} {c : Cn} (hw : wfQ base m c) (h : ∀ i, i < base → m' i = m i) : trQ m' c = trQ m c := by
  induction c with
  | val e =>
    have key : wfA base m e → (semE m' e).isSome = (semE m e).isSome := fun hw => by rw [semE_congr hw h]
    cases e with
    | cmp c l r => simp only [trQ]; rw [semE_congr hw.1 h, semE_congr hw.2 h]
    | _ => exact key hw
  | and a b iha ihb =>
    simp only [trQ]; rw [iha hw.1]
    cases ha : trQ m a
    · simp only [Bool.false_and, Bool.true_or]
    · rw [ihb (hw.2 ha)]
  | or a b iha ihb =>
    simp only [trQ]; rw [iha hw.1]
    cases ha : trQ m a
    · rw [ihb (hw.2 ha)]
    · simp only [Bool.false_and, Bool.true_or]
omit [Att] [EnvOk] in
theorem wfQ_congr {m m' : Nat → W} {base : Nat} {c : Cn} (hw : wfQ base m c) (h : ∀ i, i < base → m' i = m i) : wfQ base m' c := by
  induction c with
  | val e => cases e with
    | cmp c l r => exact ⟨wfA_congr hw.1 h, wfA_congr hw.2 h⟩
    | _ => simp only [wfQ] at hw ⊢; exact wfA_congr hw h
  | and a b iha ihb => exact ⟨iha hw.1, fun ha => ihb (hw.2 (by rw [← trQ_congr hw.1 h]; exact ha))⟩
  | or a b iha ihb => exact ⟨iha hw.1, fun ha => ihb (hw.2 (by rw [← trQ_congr hw.1 h]; exact ha))⟩
omit [Att] [EnvOk] in
theorem HitQ_congr {m m' : Nat → W} {base : Nat} {c : Cn} (hw : wfQ base m c) (h : ∀ i, i < base → m' i = m i) (hh : HitQ m' c) : HitQ m c := by
  induction c with
  | val e => cases e with
    | cmp c l r => exact hh.imp (Hit_congr hw.1 h) (Hit_congr hw.2 h)
    | _ => exact Hit_congr hw h hh
  | and a b iha ihb => exact hh.imp (iha hw.1) (fun p => by rw [trQ_congr hw.1 h] at p; exact ⟨p.1, ihb (hw.2 p.1) p.2⟩)
  | or a b iha ihb => exact hh.imp (iha hw.1) (fun p => by rw [trQ_congr hw.1 h] at p; exact ⟨p.1, ihb (hw.2 p.1) p.2⟩)

/-- **条件の意味保存**: 成り立てば下へ流れ(k = 0)、外れれば後ろの n 命令を飛ばす(k = n)。枠の `base + d` より前は変わらない -/
theorem compQ_ok {Γ : Ctx} {base : Nat} (c : Cn) (d n : Nat) (s : St) (hΓ : GSP base s.m Γ) (hw : wfQ base s.m c) :
    WP (compQ Γ base d n c) 0 s (HitQ s.m c) (fun k t => k = (if trQ s.m c = true then 0 else n) ∧ ∀ i, i < base + d → t.m i = s.m i) := by
  induction c generalizing n s with
  | val e => cases e with
    | cmp c l r =>
      simp only [compQ]
      split
      · refine WP.mono (cmpC_ok (c := flipC c) hΓ hw.2 hw.1) Or.symm ?_
        rintro k t ⟨h1, h2⟩; rw [trC_flip] at h1; exact ⟨h1, h2⟩
      · exact cmpC_ok hΓ hw.1 hw.2
    | _ => exact valC_ok hΓ hw
  | and a b iha ihb =>
    simp only [compQ]
    apply WP.append
    refine WP.mono (iha _ s hΓ hw.1) Or.inl ?_
    rintro k t ⟨hk, tm⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    cases ha : trQ s.m a
    · rw [ha] at hk; simp only [Bool.false_eq_true, ite_false] at hk
      exact WP.skip (k := n) (by omega) ⟨by simp [trQ, ha], tm⟩
    · rw [ha] at hk; simp only [ite_true] at hk; subst hk
      refine WP.mono (ihb n t (hΓ.congr tb) (wfQ_congr (hw.2 ha) tb)) (fun h => Or.inr ⟨ha, HitQ_congr (hw.2 ha) tb h⟩) ?_
      rintro k t' ⟨h1, h2⟩
      rw [trQ_congr (hw.2 ha) tb] at h1
      exact ⟨by simp [trQ, ha, h1], fun i hi => by rw [h2 i hi]; exact tm i hi⟩
  | or a b iha ihb =>
    simp only [compQ]
    apply WP.append
    refine WP.mono (iha 1 s hΓ hw.1) Or.inl ?_
    rintro k t ⟨hk, tm⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    cases ha : trQ s.m a
    · rw [ha] at hk; simp only [Bool.false_eq_true, ite_false] at hk; subst hk
      apply WP.append
      refine WP.skip (k := 0) rfl ?_
      refine WP.mono (ihb n t (hΓ.congr tb) (wfQ_congr (hw.2 ha) tb)) (fun h => Or.inr ⟨ha, HitQ_congr (hw.2 ha) tb h⟩) ?_
      rintro k t' ⟨h1, h2⟩
      rw [trQ_congr (hw.2 ha) tb] at h1
      exact ⟨by simp [trQ, ha, h1], fun i hi => by rw [h2 i hi]; exact tm i hi⟩
    · rw [ha] at hk; simp only [ite_true] at hk; subst hk
      refine WP.append (wp_b ?_)
      exact WP.skip (k := 0) (by omega) ⟨by simp [trQ, ha], tm⟩

/-! ## 枝の翻訳の正しさ -/

theorem compV_ok {Γ : Ctx} {base d : Nat} {aw : Bool} {e : E} {s : St} (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) (hn : aw = false → nomin Γ e = true) :
    WP (compV Γ base d aw e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ RP aw (semE s.m e) (t.r 0) (t.r 17)) := by
  have hni : nomin Γ e = true → imay Γ e = false := by intro h; cases e <;> simp [imay, h]
  unfold compV
  apply WP.append
  refine WP.mono (compP_ok base e (aw && imay Γ e) d s hΓ hw) id ?_
  rintro k t ⟨rfl, tm, tp⟩
  cases aw
  · have hi := hni (hn rfl)
    simp only [Bool.false_and] at tp
    have tp' : PostE Γ (imay Γ e) e (semE s.m e) (t.r 0) (t.r 17) := by rw [hi]; exact tp
    obtain ⟨a, b, -⟩ := opd_ok hΓ hw tp'
    refine ⟨rfl, tm, ?_⟩
    simp only [RP, Bool.false_eq_true, ite_false]
    rw [← a]
    unfold kd at b ⊢; rw [hi, hn rfl] at b ⊢
    cases hm : mu Γ e
    · rw [hm] at b; simp only [Bool.false_eq_true, ite_false, ite_true, pre] at b ⊢; simp only [decK, decode]; exact ite_eq_right b
    · rfl
  · cases hi : imay Γ e
    · rw [hi] at tp; simp only [Bool.and_false] at tp
      have tp' : PostE Γ (imay Γ e) e (semE s.m e) (t.r 0) (t.r 17) := by rw [hi]; exact tp
      obtain ⟨a, b, -⟩ := opd_ok hΓ hw tp'
      simp only [Bool.not_false, Bool.and_self, ite_true]
      have hk : kd Γ e ≠ .pair := by unfold kd; rw [hi]; simp only [Bool.false_eq_true, ite_false]; cases mu Γ e <;> cases nomin Γ e <;> simp
      by_cases hw1 : kd Γ e = .w1
      · simp only [hw1, ite_true]
        refine wp_act rfl ⟨rfl, tm, ?_⟩
        rw [hw1] at a; simp only [decK] at a
        simp only [RP, ite_true, ← a, stepJ, St.set, decodeP]
        by_cases hx : t.r 0 = NICHE
        · simp [hx]; rw [toInt_niche]; rfl
        · simp [hx]
      · simp only [hw1, ite_false]
        refine wp_act rfl ⟨rfl, tm, ?_⟩
        have hd : decode (t.r 0) = semE s.m e := by
          rw [← a]
          cases hk' : kd Γ e with
          | pair => exact absurd hk' hk
          | w1 => exact absurd hk' hw1
          | may => rfl
          | val => rw [hk'] at b; simp only [decK, decode]; exact ite_eq_right b
        simp only [RP, ite_true, ← hd, stepJ, St.set, decodeP, decode]
        by_cases hx : t.r 0 = NICHE <;> simp [hx]
    · rw [hi] at tp
      refine ⟨rfl, tm, ?_⟩
      cases e with
      | op o l r => exact tp
      | callN g as => simp only [PostE, Bool.true_and, hi, ite_true] at tp; exact tp
      | _ => cases hi

/-- 答えに着くまでに読む条件と値の、途中の演算の値がちょうど最小値になる -/
def HitR (m : Nat → W) : Rows → Prop
  | .nil => False
  | .dflt e => Hit m e
  | .row c v rest => HitQ m c ∨ (if trQ m c = true then Hit m v else HitR m rest)

omit [Att] [EnvOk] in
theorem semR_congr {m m' : Nat → W} {base : Nat} {R : Rows} (hw : wfR base m R) (h : ∀ i, i < base → m' i = m i) : semR m' R = semR m R := by
  induction R with
  | nil => rfl
  | dflt e => exact semE_congr hw h
  | row c v rest ih =>
    simp only [semR]; rw [trQ_congr hw.1 h]
    cases hc : trQ m c
    · simp only [Bool.false_eq_true, ite_false]; exact ih (hw.2.2 hc)
    · simp only [ite_true]; exact semE_congr (hw.2.1 hc) h
omit [Att] [EnvOk] in
theorem wfR_congr {m m' : Nat → W} {base : Nat} {R : Rows} (hw : wfR base m R) (h : ∀ i, i < base → m' i = m i) : wfR base m' R := by
  induction R with
  | nil => trivial
  | dflt e => exact wfA_congr hw h
  | row c v rest ih =>
    have e := trQ_congr hw.1 h
    exact ⟨wfQ_congr hw.1 h, fun hc => wfA_congr (hw.2.1 (by rw [← e]; exact hc)) h, fun hc => ih (hw.2.2 (by rw [← e]; exact hc))⟩
omit [Att] [EnvOk] in
theorem HitR_congr {m m' : Nat → W} {base : Nat} {R : Rows} (hw : wfR base m R) (h : ∀ i, i < base → m' i = m i) (hh : HitR m' R) : HitR m R := by
  induction R with
  | nil => exact hh
  | dflt e => exact Hit_congr hw h hh
  | row c v rest ih =>
    simp only [HitR] at hh ⊢; rw [trQ_congr hw.1 h] at hh
    refine hh.imp (HitQ_congr hw.1 h) ?_
    cases hc : trQ m c
    · simp only [Bool.false_eq_true, ite_false]; exact ih (hw.2.2 hc)
    · simp only [ite_true]; exact Hit_congr (hw.2.1 hc) h

/-- **枝の意味保存**: 終わりに着けば、条件の成り立った最初の行の値(`!_` でも)が答え。罠 7 で止まるのは、読んだ所の演算の値がちょうど最小値になる時だけ -/
theorem compW_ok {base : Nat} (R : Rows) (d : Nat) (aw : Bool) (Γ : Ctx) (s : St) (hΓ : GSP base s.m Γ) (hw : wfR base s.m R) (hn : aw = false → nomR Γ R = true) :
    WP (compW base d aw Γ R) 0 s (HitR s.m R) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ RP aw (semR s.m R) (t.r 0) (t.r 17)) := by
  induction R generalizing Γ s with
  | nil =>
    cases aw
    · exact ⟨rfl, fun _ _ => rfl, by simp [RP, semR, decode, stepJ, step, St.set]⟩
    · exact ⟨rfl, fun _ _ => rfl, by simp [RP, semR, decodeP, stepJ, step, St.set]⟩
  | dflt e => exact compV_ok hΓ hw hn
  | row c v rest ih =>
    obtain ⟨wc, wv, wr⟩ := hw
    simp only [compW]
    apply WP.append
    refine WP.mono (compQ_ok c d _ s hΓ wc) Or.inl ?_
    rintro k t ⟨hk, tm⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    have nm : aw = false → nomin (cuP Γ c true) v = true ∧ nomR (cuP Γ c false) rest = true := by
      intro h; have := hn h; simpa [nomR] using this
    cases hc : trQ s.m c
    · rw [hc] at hk; simp only [Bool.false_eq_true, ite_false] at hk
      -- 外れ: 値と「終わりへ」を飛ばして、次の行
      apply WP.append
      refine WP.skip (k := 1) hk ?_
      apply WP.append
      refine WP.skip (k := 0) rfl ?_
      refine WP.mono (ih _ t ((cuP_ok c hΓ wc hc).congr tb) (wfR_congr (wr hc) tb) (fun h => (nm h).2)) (fun h => Or.inr (by rw [hc]; exact HitR_congr (wr hc) tb h)) ?_
      rintro k t' ⟨rfl, h1, h2⟩
      rw [semR_congr (wr hc) tb] at h2
      exact ⟨rfl, fun i hi => by rw [h1 i hi]; exact tm i hi, by simp only [semR, hc]; exact h2⟩
    · rw [hc] at hk; simp only [ite_true] at hk; subst hk
      apply WP.append
      refine WP.mono (compV_ok ((cuP_ok c hΓ wc hc).congr tb) (wfA_congr (wv hc) tb) (fun h => (nm h).1)) (fun h => Or.inr (by rw [hc]; exact Hit_congr (wv hc) tb h)) ?_
      rintro k t' ⟨rfl, h1, h2⟩
      rw [semE_congr (wv hc) tb] at h2
      refine WP.append (wp_b ?_)
      exact WP.skip (k := 0) (by omega) ⟨rfl, fun i hi => by rw [h1 i hi]; exact tm i hi, by simp only [semR, hc]; exact h2⟩

/-- 関数の答えとしての枝: 対で返す関数か、最小値に着きうるなら対の読み、ほかは 1 語の読み -/
theorem rootW_ok (base : Nat) (R : Rows) (s : St) (hw : wfR base s.m R) :
    WP (rootW base R) 0 s (HitR s.m R) (fun k t => k = 0 ∧ (∀ i, i < base → t.m i = s.m i) ∧
      RP (Att.me || !nomR (fun _ => none) R) (semR s.m R) (t.r 0) (t.r 17)) :=
  compW_ok R 0 _ _ s (GSP.empty base s.m) hw (by intro h; simp only [Bool.or_eq_false_iff] at h; simpa using h.2)

/-- 読む所の、どの演算の値も最小値にならなければ、必ず終わりに着いて、答えは枝の値 -/
theorem rootW_reaches (base : Nat) (R : Rows) (s : St) (hw : wfR base s.m R) (hh : ¬ HitR s.m R) :
    ∃ t, ex (rootW base R) 0 s = some (0, t) ∧ (∀ i, i < base → t.m i = s.m i) ∧ RP (Att.me || !nomR (fun _ => none) R) (semR s.m R) (t.r 0) (t.r 17) := by
  have h := rootW_ok base R s hw
  unfold WP at h
  cases he : ex (rootW base R) 0 s with
  | none => rw [he] at h; exact absurd h hh
  | some p => obtain ⟨k, t⟩ := p; rw [he] at h; obtain ⟨rfl, h1, h2⟩ := h; exact ⟨t, rfl, h1, h2⟩

end SirZP
