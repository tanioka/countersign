import SirZPE
/-!
# 既定の形(最小値を対で運ぶ)の、比べ・条件・枝の翻訳と意味保存(SirZPC、2027-01-01)

`SirZPE` の算術の式の上に、条件(比べ `< <= > >= =`・`!=`・連ねた比べ `0 <= x < 9`・`&`・`|`・式の値)と、枝(行の並び)の翻訳を、今の処理系の規則で定める。

  * `cuP`: 枝の条件が成り立った・外れた所で分かる、名前の範囲(処理系の `cond_ranges`・`side_range`)。`SirZPE` の範囲の文脈 `Γ` を絞る。
  * `compQ`: 条件。成り立てば下へ流れ、外れれば、後ろの n 命令を飛ばす(処理系の `gen_cond`・`gen_cmp`)。
  * `compW`: 枝(処理系の `gen_cases`)。条件の成り立った最初の行の値が、`!_` でも答え(2026-12-31 の決め)。行の値は、枝の入れ子でもよい。
  * `tB`: 答えに直に置いた `c & v`・`a | b`(処理系の `gen_bin_tail`)。選ばれた側も関数の最後の仕事。
  * `ckW`: 印なしで出す所と、対で出す所の末尾の呼びの検査。定理の前提は、これが通ること。
実際の `sign_asm.py` の出力(`--no-peephole --no-opt --no-range`)との照合は `test_sirzpc_lean.py`、呼びを含む物は `test_sirzpk_lean.py`。
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SirZP
open SirZT

/-! ## 条件と枝 -/

/-- 条件: 式の値(比べ 1 つは `.val (.cmp …)`)・`l != r`・連ねた比べ `l o1 e1 o2 e2 …`(処理系が通すのは、向きの揃った 3 項か `=` だけ。R119)・`&`・`|` -/
inductive Cn
  | val (e : E)
  | ne (l r : E)
  | ch (l : E) (xs : List (CmpOp × E))
  | and (a b : Cn)
  | or (a b : Cn)
/-- 枝の行の並び。行の値は、式(`.dflt e`)か、枝の入れ子 -/
inductive Rows
  | nil
  | dflt (e : E)
  | row (c : Cn) (v : Rows) (rest : Rows)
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

/-- 連ねた比べが成り立った時: 隣どうしを順に -/
def cuH (Γ : Ctx) : E → List (CmpOp × E) → Ctx
  | _, [] => Γ
  | p, (o, e) :: xs => cuH (cu1 Γ o p e true) e xs
/-- `cond_ranges` の全体 -/
def cuP (Γ : Ctx) (c : Cn) (truth : Bool) : Ctx :=
  match c, truth with
  | .val (.cmp c l r), t => cu1 Γ c l r t
  | .val _, _ => Γ
  | .ne _ _, _ => Γ
  | .ch l xs, true => cuH Γ l xs
  | .ch _ _, false => Γ
  | .and a b, true => cuP (cuP Γ a true) b true
  | .and _ _, false => Γ
  | .or a b, false => cuP (cuP Γ a false) b false
  | .or a b, true => hullC (cuP Γ a true) (cuP Γ b true)

/-! ## 翻訳 -/

/-- 比べの項: 名前・字面でなければ求めて、枠に預ける(対で受ける項は、印も隣へ) -/
def opdC (Γ : Ctx) (base d : Nat) (e : E) : List H := opdG Γ base d (imay Γ e) e
/-- 項が `!_` なら外れへ(この塊の後ろの n 命令を飛ばす) -/
abbrev unitB (Γ : Ctx) (base d reg n : Nat) (e : E) : List H := unitG Γ base d reg n (imay Γ e) e
/-- 置いてある 2 つの項の比べ -/
abbrev pairC (Γ : Ctx) (base dl dr n : Nat) (c : CmpOp) (l r : E) : List H := pairG Γ base dl dr n (imay Γ l) (imay Γ r) c l r
/-- 比べ 1 つの条件 -/
def cmpC (Γ : Ctx) (base d n : Nat) (c : CmpOp) (l r : E) : List H :=
  opdC Γ base d l ++ (opdC Γ base (d + opdM (imay Γ l) l) r ++ pairC Γ base d (d + opdM (imay Γ l) l) n c l r)
/-- 連ねた比べの、2 つ目から後ろ。前の項 `p` は枠の `dp` に置いてあり、次の項は枠の `d` から。項は 1 度だけ求める -/
def chC (Γ : Ctx) (base n : Nat) : Nat → Nat → E → List (CmpOp × E) → List H
  | _, _, _, [] => []
  | dp, d, p, (o, e) :: xs =>
      let R := chC Γ base n d (d + opdM (imay Γ e) e) e xs
      opdC Γ base d e ++ (pairC Γ base dp d (R.length + n) o p e ++ R)
/-- 項が値なら、この塊の後ろの n 命令を飛ばす -/
def presB (Γ : Ctx) (base d reg n : Nat) (e : E) : List H :=
  if imay Γ e then [h (.cmpR reg 13), h (.bc .ne (n + 3)), h (.ldr 16 (base + d + 1)), .j (.cbnz 16 (n + 1))] else [h (.cmpR reg 13), h (.bc .ne (n + 1))]
/-- 置いてある 2 つの項の `!=`: 片方だけ `!_` なら成り立ち、両方 `!_` なら外れ -/
def nePC (Γ : Ctx) (base dl dr n : Nat) (l r : E) : List H :=
  let uo := unitB Γ base dr 10 2 r
  let uf := unitB Γ base dr 10 (1 + (uo.length + (2 + n))) r
  let lk := uf.length + 1
  [h (opdL base dl 9 l), h (opdL base dr 10 r)] ++ ((if mu Γ l || mu Γ r then [h (.movz 13)] else []) ++
    ((if mu Γ l then presB Γ base dl 9 lk l ++ (uf ++ [h (.b (uo.length + 3))]) else []) ++
      (uo ++ [h (.cmpR 9 10), h (.bc .eq (n + 1))])))
def neC (Γ : Ctx) (base d n : Nat) (l r : E) : List H :=
  opdC Γ base d l ++ (opdC Γ base (d + opdM (imay Γ l) l) r ++ nePC Γ base d (d + opdM (imay Γ l) l) n l r)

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
  | n, .ne l r => neC Γ base d n l r
  | n, .ch l xs => opdC Γ base d l ++ chC Γ base n d (d + opdM (imay Γ l) l) l xs
  | n, .and a b => let B := compQ Γ base d n b; compQ Γ base d (n + B.length) a ++ B
  | n, .or a b => let B := compQ Γ base d n b; compQ Γ base d 1 a ++ ([h (.b (B.length + 1))] ++ B)

/-- 選ぶ演算(`c & v`・`a | b`)か -/
def isS : E → Bool
  | .sel _ _ | .alt _ _ => true
  | _ => false
/-- 印なしで出した値に、後から置く印(処理系の `fset_from`) -/
def mkV (Γ : Ctx) (aw : Bool) (e : E) : List H := if aw && !imay Γ e then [.j (if kd Γ e = .w1 then .mov1 17 else .mov0 17)] else []
/-- 答えに直に置いた `c & v` の、c を見る所。`q` は c に印を頼んだか -/
def selU (q a : Bool) (n : Nat) : List H :=
  (if a && !q then [.j (.mov0 17)] else []) ++ (if q then selT true a n else [h (.movz 13), h (.cmpR 0 13), h (.bc .eq (n + 1))])
/-- 答えに直に置いた `(c & v) | b` の、c を見る所。外れれば後ろの n 命令(v と終わりへの飛び)を飛ばす -/
def orS (q : Bool) (n : Nat) : List H :=
  [h (.movz 13), h (.cmpR 0 13)] ++ (if q then [h (.bc .ne 2), .j (.cbz 17 (n + 1))] else [h (.bc .eq (n + 1))])

/-- 関数の答え・行の答えに直に置いた `&`・`|`(処理系の `gen_bin_tail`)。選ばれた側も関数の最後の仕事なので、入れ子でも同じ形で出す。
`lf` はそれ以外の式の出し方(末尾の呼びの有無を、ここで入れ替える)、`n` は、この並びの後ろに残る関数の終わりまでの命令の数 -/
def tB (lf : Nat → Bool → E → List H) (Γ : Ctx) (base d : Nat) : Nat → Bool → E → List H
  | n, a, .sel c v =>
      let V := tB lf Γ base d ((mkV Γ a v).length + n) (a && imay Γ v) v ++ mkV Γ a v
      compP Γ base (imay Γ c) d c ++ ((if mu Γ c then selU (imay Γ c) a V.length else []) ++ V)
  | n, a, .alt (.sel c v) b =>
      let B := tB lf Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b
      if mu Γ v then
        let x := E.sel c v
        compP Γ base (a && imay Γ x) d x ++ (mkV Γ a x ++ (if mu Γ x then altT (a && imay Γ x) B.length ++ B else []))
      else
        let V := tB lf Γ base d ((mkV Γ a v).length + (B.length + 1 + n)) (a && imay Γ v) v ++ mkV Γ a v
        compP Γ base (imay Γ c) d c ++ ((if mu Γ c then orS (imay Γ c) (V.length + 1) else []) ++ (V ++ ([h (.b (B.length + 1))] ++ B)))
  | n, a, .alt x b =>
      let B := tB lf Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b
      compP Γ base (a && imay Γ x) d x ++ (mkV Γ a x ++ (if mu Γ x then altT (a && imay Γ x) B.length ++ B else []))
  | n, a, e => lf n a e

/-- 枝の値。`aw` は、印も置くか。頼めない(対で受けない)値には、後から印を置く(`fset_from`) -/
def compV (Γ : Ctx) (base d : Nat) (aw : Bool) (e : E) : List H :=
  tB (fun _ a e => compP Γ base a d e) Γ base d ((mkV Γ aw e).length + 0) (aw && imay Γ e) e ++ mkV Γ aw e

/-- どの枝の値も、最小値に着かないと分かるか(`vrange` の枝) -/
def nomR : Ctx → Rows → Bool
  | _, .nil => true
  | Γ, .dflt e => nomin Γ e
  | Γ, .row c v rest => nomR (cuP Γ c true) v && nomR (cuP Γ c false) rest
/-- 枝の答えが `!_` になりうるか(`maybe` の枝) -/
def muR : Ctx → Rows → Bool
  | _, .nil => true
  | Γ, .dflt e => mu Γ e
  | Γ, .row c v rest => muR (cuP Γ c true) v || muR (cuP Γ c false) rest
/-- 枝の値のどれかが、対で受ける項か、`m`(全体は `!_` になりうる)の時に最小値を持ちうる 1 語の値か(`imay`・`mmin` の枝。値は、どの行も入り口の範囲 `Γ` で見る) -/
def anyV (Γ : Ctx) : Bool → Rows → Bool
  | _, .nil => false
  | m, .dflt e => imay Γ e || (m && !mu Γ e && !nomin Γ e)
  | m, .row _ v rest =>
      (match v with
        | .dflt e => anyV Γ m (.dflt e)
        | v => (!nomR Γ v && anyV Γ (muR Γ v) v) || (m && !muR Γ v && !nomR Γ v)) || anyV Γ m rest
/-- 枝の値としての `imay` -/
def imayV (Γ : Ctx) : Rows → Bool
  | .dflt e => imay Γ e
  | v => !nomR Γ v && anyV Γ (muR Γ v) v
/-- 印を頼まずに出した値の印: 必ず値で最小値に着きうる 1 語なら 1 -/
def markV (Γ : Ctx) (v : Rows) : J := if !muR Γ v && !nomR Γ v then .mov1 17 else .mov0 17

/-- 枝(処理系の `gen_cases`)。条件は前の行までの範囲で、値は、この行の条件でも絞った範囲で翻訳する。値が枝の入れ子でも同じ規則(`rowval`) -/
def compW (base d : Nat) : Bool → Ctx → Rows → List H
  | aw, _, .nil => [h (.movz 0)] ++ ((if Att.me || aw then [.j (.mov0 17)] else []) ++ (if aw then [.j (.mov0 17)] else []))
  | aw, Γ, .dflt e => compV Γ base d aw e
  | aw, Γ, .row c v rest =>
      let Γt := cuP Γ c true
      let V := compW base d (aw && imayV Γt v) Γt v ++ (if aw && !imayV Γt v then [.j (markV Γt v)] else [])
      let R := compW base d aw (cuP Γ c false) rest
      compQ Γ base d (V.length + 1) c ++ (V ++ ([h (.b (R.length + 1))] ++ R))

/-- 対で出す値の、末尾の呼びの検査: `!_` の実引数で呼びを取り消す時、印 0 を置くのは、答えを対で返す関数の中だけ。ほかの関数では、取り消しの起こらない呼びだけ -/
def tailCk (Γ : Ctx) : E → Bool
  | .callN f as => Att.me || !imay Γ (.callN f as) || !mu Γ (.callN f as)
  | .sel _ v => tailCk Γ v
  | .alt (.sel _ v) b => (mu Γ v || tailCk Γ v) && tailCk Γ b
  | .alt _ b => tailCk Γ b
  | _ => true

/-- 印なしで出す所の検査: `m` なら niche を `!_` と読む所なので、どの値も `!_` になりうるか最小値に着かない。`m` でなければ、どの値も必ず値。
印も置く所では、末尾の呼びの検査 `tailCk` -/
def ckW : Bool → Bool → Ctx → Rows → Bool
  | aw, m, _, .nil => aw || m
  | aw, m, Γ, .dflt e => if aw then !imay Γ e || tailCk Γ e else (if m then mu Γ e || nomin Γ e else !mu Γ e) && (!isS e || !imay Γ e)
  | aw, m, Γ, .row c v rest =>
      ckW (aw && imayV (cuP Γ c true) v) (if aw then muR (cuP Γ c true) v || nomR (cuP Γ c true) v else m) (cuP Γ c true) v && ckW aw m (cuP Γ c false) rest

/-- 関数の答えとしての枝: 対で返す関数(`Att.me`)か、最小値に着きうる枝なら、印も置く -/
def rootAwR (Γ : Ctx) (R : Rows) : Bool := Att.me || !nomR Γ R
def rootW (base : Nat) (R : Rows) : List H := compW base 0 (rootAwR (fun _ => none) R) (fun _ => none) R

variable [Env] [EnvOk]

/-! ## 意味 -/

/-- `!=`: 片方だけ `!_` なら成り立つ。両方 `!_` なら外れ -/
def trN : Option Int → Option Int → Bool
  | some a, some b => decide (a ≠ b)
  | none, none => false
  | _, _ => true
/-- 連ねた比べの残り: 前の項の値は `v` -/
def trH (m : Nat → W) : Option Int → List (CmpOp × E) → Bool
  | _, [] => true
  | v, (o, e) :: xs => trC o v (semE m e) && trH m (semE m e) xs
/-- 条件が成り立つか -/
def trQ (m : Nat → W) : Cn → Bool
  | .val (.cmp c l r) => trC c (semE m l) (semE m r)
  | .val e => (semE m e).isSome
  | .ne l r => trN (semE m l) (semE m r)
  | .ch l xs => trH m (semE m l) xs
  | .and a b => trQ m a && trQ m b
  | .or a b => trQ m a || trQ m b

/-- 枝の値: 条件の成り立った最初の行の値(`!_` でも)。どの行も当たらなければ `!_` -/
def semR (m : Nat → W) : Rows → Option Int
  | .nil => none
  | .dflt e => semE m e
  | .row c v rest => if trQ m c then semR m v else semR m rest

/-- 連ねた比べの残りの項(前の比べが成り立つ時だけ読む) -/
def wfH (base : Nat) (m : Nat → W) : Option Int → List (CmpOp × E) → Prop
  | _, [] => True
  | v, (o, e) :: xs => wfA base m e ∧ (trC o v (semE m e) = true → wfH base m (semE m e) xs)
/-- 扱う条件。`&` の右は左が成り立つ時だけ、`|` の右は左が外れた時だけ読むので、その時だけ求める(呼びの約束は、読まない所では要らない) -/
def wfQ (base : Nat) (m : Nat → W) : Cn → Prop
  | .val (.cmp _ l r) => wfA base m l ∧ wfA base m r
  | .val e => wfA base m e
  | .ne l r => wfA base m l ∧ wfA base m r
  | .ch l xs => wfA base m l ∧ wfH base m (semE m l) xs
  | .and a b => wfQ base m a ∧ (trQ m a = true → wfQ base m b)
  | .or a b => wfQ base m a ∧ (trQ m a = false → wfQ base m b)
/-- 扱う枝。値は条件が成り立つ時だけ、次の行は外れた時だけ -/
def wfR (base : Nat) (m : Nat → W) : Rows → Prop
  | .nil => True
  | .dflt e => wfA base m e
  | .row c v rest => wfQ base m c ∧ (trQ m c = true → wfR base m v) ∧ (trQ m c = false → wfR base m rest)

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
theorem cuH_bd {base : Nat} (xs : List (CmpOp × E)) : ∀ {Γ : Ctx} (p : E), BdC base Γ → BdC base (cuH Γ p xs) := by
  induction xs with
  | nil => intro Γ p h; exact h
  | cons x xs ih => intro Γ p h; exact ih x.2 (cu1_bd h _ _ _ _)
theorem cuP_bd {base : Nat} (c : Cn) {Γ : Ctx} (h : BdC base Γ) (t : Bool) : BdC base (cuP Γ c t) := by
  induction c generalizing Γ t with
  | val e => cases e <;> first | exact cu1_bd h _ _ _ _ | (cases t <;> exact h)
  | ne l r => cases t <;> exact h
  | ch l xs => cases t with
    | true => exact cuH_bd xs l h
    | false => exact h
  | and a b iha ihb => cases t with
    | true => exact ihb (iha h true) true
    | false => exact h
  | or a b iha ihb => cases t with
    | true => exact hull_bd (iha h true) (ihb h true)
    | false => exact ihb (iha h false) false

theorem cuH_ok {base : Nat} {m : Nat → W} (xs : List (CmpOp × E)) : ∀ {Γ : Ctx} (p : E), GSP base m Γ → wfA base m p → wfH base m (semE m p) xs → trH m (semE m p) xs = true → GSP base m (cuH Γ p xs) := by
  induction xs with
  | nil => intro Γ p h _ _ _; exact h
  | cons x xs ih =>
    intro Γ p h hp hw ht
    obtain ⟨o, e⟩ := x
    simp only [trH, Bool.and_eq_true] at ht
    exact ih e (cu1_ok h hp hw.1 ht.1) hw.1 (hw.2 ht.1) ht.2

/-- **枝の条件で絞った範囲は正しい**: 条件が成り立った(外れた)所では、絞った範囲に名前の値がある -/
theorem cuP_ok {base : Nat} {m : Nat → W} (c : Cn) {Γ : Ctx} (h : GSP base m Γ) (hw : wfQ base m c) {t : Bool} (ht : trQ m c = t) : GSP base m (cuP Γ c t) := by
  induction c generalizing Γ t with
  | val e => cases e with
    | cmp c l r => exact cu1_ok h hw.1 hw.2 ht
    | _ => cases t <;> exact h
  | ne l r => cases t <;> exact h
  | ch l xs => cases t with
    | true => exact cuH_ok xs l h hw.1 hw.2 ht
    | false => exact h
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

/-- 条件の比べの項: 対で受けうる項には、いつも印を頼む -/
abbrev LddC (Γ : Ctx) (base d : Nat) (e : E) (v : Option Int) (m : Nat → W) : Prop := Ldd Γ base d (imay Γ e) e v m

theorem opdC_ok {Γ : Ctx} {base d : Nat} {e : E} {s : St} (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) :
    WP (opdC Γ base d e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ LddC Γ base d e (semE s.m e) t.m) :=
  opdG_ok id hw (compP_ok base e (imay Γ e) d s hΓ hw)
theorem unitB_ok {Γ : Ctx} {m : Nat → W} {base d reg n : Nat} {e : E} {s : St} {T : Prop} (hΓ : GSP base m Γ) (hw : wfA base m e) {x f : W}
    (hp : PostE Γ (imay Γ e) e (semE m e) x f) (hx : s.r reg = x) (hf : imay Γ e = true → s.m (base + d + 1) = f) (h13 : mu Γ e = true → s.r 13 = NICHE) :
    WP (unitB Γ base d reg n e) 0 s T (fun k t => k = (if (semE m e).isSome = true then 0 else n) ∧ t.m = s.m ∧ ∀ i, i ≠ 16 → t.r i = s.r i) :=
  unitG_ok hΓ hw id hp hx hf h13
theorem pairC_ok {Γ : Ctx} {base dl dr n : Nat} {c : CmpOp} {l r : E} {m : Nat → W} {t2 : St} {T : Prop} (hΓ : GSP base m Γ) (hwl : wfA base m l) (hwr : wfA base m r)
    (tl : LddC Γ base dl l (semE m l) t2.m) (tr : LddC Γ base dr r (semE m r) t2.m) :
    WP (pairC Γ base dl dr n c l r) 0 t2 T (fun k t => k = (if trC c (semE m l) (semE m r) = true then 0 else n) ∧ t.m = t2.m) :=
  pairG_ok hΓ hwl hwr id id tl tr

/-- 比べ 1 つの条件 -/
theorem cmpC_ok {Γ : Ctx} {base d n : Nat} {c : CmpOp} {l r : E} {s : St} (hΓ : GSP base s.m Γ) (hwl : wfA base s.m l) (hwr : wfA base s.m r) :
    WP (cmpC Γ base d n c l r) 0 s (Hit s.m l ∨ Hit s.m r)
      (fun k t => k = (if trC c (semE s.m l) (semE s.m r) = true then 0 else n) ∧ ∀ i, i < base + d → t.m i = s.m i) := by
  unfold cmpC
  apply WP.append
  refine WP.mono (opdC_ok hΓ hwl) Or.inl ?_
  rintro k t ⟨rfl, tm, tl⟩
  have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
  apply WP.append
  refine WP.mono (opdC_ok (hΓ.congr tb) (wfA_congr hwr tb)) (fun h => Or.inr (Hit_congr hwr tb h)) ?_
  rintro k t2 ⟨rfl, tm2, tr⟩
  rw [semE_congr hwr tb] at tr
  refine WP.mono (pairC_ok hΓ hwl hwr (tl.up (fun i hi => tm2 i (by omega))) tr) id ?_
  rintro k t3 ⟨h1, h2⟩
  exact ⟨h1, fun i hi => by rw [h2, tm2 i (by omega)]; exact tm i hi⟩

/-- 連ねた比べの残りで、途中の値がちょうど最小値になる -/
def HitH (m : Nat → W) : Option Int → List (CmpOp × E) → Prop
  | _, [] => False
  | v, (o, e) :: xs => Hit m e ∨ (trC o v (semE m e) = true ∧ HitH m (semE m e) xs)

theorem chC_ok {Γ : Ctx} {base n : Nat} {m : Nat → W} (hΓ : GSP base m Γ) (xs : List (CmpOp × E)) : ∀ (dp d : Nat) (p : E) (s : St), (∀ i, i < base → s.m i = m i) → wfA base m p → wfH base m (semE m p) xs →
    dp + opdM (imay Γ p) p ≤ d → LddC Γ base dp p (semE m p) s.m →
    WP (chC Γ base n dp d p xs) 0 s (HitH m (semE m p) xs) (fun k t => k = (if trH m (semE m p) xs = true then 0 else n) ∧ ∀ i, i < base + d → t.m i = s.m i) := by
  induction xs with
  | nil => intro dp d p s _ _ _ _ _; exact ⟨rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    intro dp d p s hs hp hw hd hl
    obtain ⟨o, e⟩ := x
    simp only [chC]
    apply WP.append
    refine WP.mono (opdC_ok (hΓ.congr hs) (wfA_congr hw.1 hs)) (fun h => Or.inl (Hit_congr hw.1 hs h)) ?_
    rintro k t ⟨rfl, tm, tr⟩
    rw [semE_congr hw.1 hs] at tr
    apply WP.append
    refine WP.mono (pairC_ok hΓ hp hw.1 (hl.up (fun i hi => tm i (by omega))) tr) False.elim ?_
    rintro k t2 ⟨hk, hm⟩
    cases hc : trC o (semE m p) (semE m e)
    · rw [hc] at hk; simp only [Bool.false_eq_true, ite_false] at hk
      exact WP.skip (k := n) hk ⟨by simp [trH, hc], fun i hi => by rw [hm]; exact tm i hi⟩
    · rw [hc] at hk; simp only [ite_true] at hk; subst hk
      refine WP.mono (ih d (d + opdM (imay Γ e) e) e t2 (fun i hi => by rw [hm, tm i (by omega)]; exact hs i hi) hw.1 (hw.2 hc) (Nat.le_refl _) (by rw [hm]; exact tr)) (fun h => Or.inr ⟨hc, h⟩) ?_
      rintro k t3 ⟨h1, h2⟩
      exact ⟨by simp only [trH, hc, Bool.true_and]; exact h1, fun i hi => by rw [h2 i (by omega), hm]; exact tm i hi⟩

theorem presB_ok {Γ : Ctx} {m : Nat → W} {base d reg n : Nat} {e : E} {s : St} {T : Prop} (hΓ : GSP base m Γ) (hw : wfA base m e) {x f : W} (hm : mu Γ e = true)
    (hp : PostE Γ (imay Γ e) e (semE m e) x f) (hx : s.r reg = x) (hf : imay Γ e = true → s.m (base + d + 1) = f) (h13 : s.r 13 = NICHE) :
    WP (presB Γ base d reg n e) 0 s T (fun k t => k = (if (semE m e).isSome = true then n else 0) ∧ t.m = s.m ∧ ∀ i, i ≠ 16 → t.r i = s.r i) := by
  obtain ⟨-, u3, u4, -⟩ := unit_read hΓ hw hp
  unfold presB
  cases hi : imay Γ e
  · simp only [Bool.false_eq_true, ite_false]
    rw [u3 hm hi]
    by_cases hn : x = NICHE
    · have hc : (s.r reg = s.r 13) = True := by rw [hx, h13, hn]; simp
      simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, Cond.holds, hc, hn]
    · have hc : (s.r reg = s.r 13) = False := by rw [hx, h13]; simp [hn]
      simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, Cond.holds, hc, hn]
  · simp only [ite_true]
    rw [u4 hi]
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

/-- 置いてある 2 つの項の `!=` -/
theorem nePC_ok {Γ : Ctx} {base dl dr n : Nat} {l r : E} {m : Nat → W} {t2 : St} {T : Prop} (hΓ : GSP base m Γ) (hwl : wfA base m l) (hwr : wfA base m r)
    (tl : LddC Γ base dl l (semE m l) t2.m) (tr : LddC Γ base dr r (semE m r) t2.m) :
    WP (nePC Γ base dl dr n l r) 0 t2 T (fun k t => k = (if trN (semE m l) (semE m r) = true then 0 else n) ∧ t.m = t2.m) := by
  unfold nePC; simp only
  obtain ⟨x, fx, u1, a1, a2, a3, a4, a5, a6⟩ := tl t2 9 (fun i hi => rfl)
  obtain ⟨y, fy, u2, b1, b2, b3, b4, b5, b6⟩ := tr u1 10 (fun i hi => by rw [a2])
  have hload : WP [h (opdL base dl 9 l), h (opdL base dr 10 r)] 0 t2 T (fun k t => k = 0 ∧ t = u2) := by
    simp only [WP, ex, a1, b1]; exact ⟨trivial, trivial⟩
  apply WP.append
  refine WP.mono hload id ?_
  rintro k t' ⟨rfl, rfl⟩
  have h9 : t'.r 9 = x := by rw [b4 9 (by omega)]; exact a3
  have hm : t'.m = t2.m := by rw [b2, a2]
  apply WP.append
  have h13 : WP (if (mu Γ l || mu Γ r) = true then [h (.movz 13)] else []) 0 t' T
      (fun k t => k = 0 ∧ t.m = t'.m ∧ t.r 9 = x ∧ t.r 10 = y ∧ ((mu Γ l || mu Γ r) = true → t.r 13 = NICHE)) := by
    cases hu : (mu Γ l || mu Γ r)
    · exact ⟨rfl, rfl, h9, b3, fun h => by cases h⟩
    · refine wp_act rfl ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp [stepJ, step, St.set, h9, b3]
  refine WP.mono h13 id ?_
  rintro k t3 ⟨rfl, m3, r9, r10, r13⟩
  have sl := (unit_read hΓ hwl a5).2.2.2
  have sr := (unit_read hΓ hwr b5).2.2.2
  generalize hUO : unitB Γ base dr 10 2 r = UO
  -- 左が値の時の、右の見分けと比べ
  have right : ∀ t : St, (semE m l).isSome = true → t.m = t3.m → t.r 9 = x → t.r 10 = y → t.r 13 = t3.r 13 →
      WP (UO ++ [h (.cmpR 9 10), h (.bc .eq (n + 1))]) 0 t T (fun k t => k = (if trN (semE m l) (semE m r) = true then 0 else n) ∧ t.m = t2.m) := by
    intro t hls e1 e2 e3 e4
    obtain ⟨zl, hvl⟩ := Option.isSome_iff_exists.1 hls
    have hxl : x.toInt = zl := by have := sl hls; rw [hvl] at this; cases this; rfl
    rw [← hUO]; apply WP.append
    refine WP.mono (unitB_ok hΓ hwr b5 (s := t) (T := T) e3 (fun hi => by rw [e1, m3, b2, ← b6 hi]) (fun hu => by rw [e4]; exact r13 (by simp [hu]))) id ?_
    rintro k t5 ⟨rfl, m5, e5⟩
    have fr : t5.m = t2.m := by rw [m5, e1, m3, hm]
    cases hvr : semE m r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      refine WP.skip (k := 0) rfl ⟨by rw [hvl]; simp [trN], fr⟩
    | some zr =>
      have hyr : y.toInt = zr := by have := sr (by rw [hvr]; rfl); rw [hvr] at this; cases this; rfl
      simp only [Option.isSome_some, ite_true]
      have q9 : t5.r 9 = x := by rw [e5 9 (by omega)]; exact e2
      have q10 : t5.r 10 = y := by rw [e5 10 (by omega)]; exact e3
      simp only [WP, actH, actJ, stepJ, step, q9, q10]
      rw [hvl]; simp only [trN]; rw [← hxl, ← hyr]
      have e : Cond.eq.holds (St.flagsSub { t5 with pc := t5.pc + 1 } x y) = decide (x.toInt = y.toInt) := by
        simp only [Cond.holds, St.flagsSub]; exact decide_eq_decide.2 (eq_iff x y)
      rw [e]
      refine ⟨?_, fr⟩
      by_cases hxy : x.toInt = y.toInt <;> simp [hxy]
  cases hml : mu Γ l
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    exact right t3 (by obtain ⟨z, hz⟩ := (an_ok hΓ hwl).2 hml; rw [hz]; rfl) rfl r9 r10 rfl
  · simp only [ite_true]
    have r13' := r13 (by simp [hml])
    apply WP.append; apply WP.append
    refine WP.mono (presB_ok hΓ hwl (s := t3) (T := T) hml a5 r9 (fun hi => by rw [m3, hm, ← a6 hi]) r13') id ?_
    rintro k t4 ⟨rfl, m4, e4⟩
    cases hvl : semE m l with
    | some zl =>
      simp only [Option.isSome_some, ite_true]
      refine WP.skip (k := 0) (by simp) ?_
      rw [← hvl]
      exact right t4 (by rw [hvl]; rfl) m4 (by rw [e4 9 (by omega)]; exact r9) (by rw [e4 10 (by omega)]; exact r10) (e4 13 (by omega))
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      have fr : t4.m = t2.m := by rw [m4, m3, hm]
      apply WP.append
      refine WP.mono (unitB_ok hΓ hwr b5 (s := t4) (T := T) (by rw [e4 10 (by omega)]; exact r10) (fun hi => by rw [m4, m3, b2, ← b6 hi]) (fun hu => by rw [e4 13 (by omega)]; exact r13')) id ?_
      rintro k t5 ⟨rfl, m5, -⟩
      cases hvr : semE m r with
      | some zr =>
        simp only [Option.isSome_some, ite_true]
        refine wp_b ?_
        exact WP.skip (k := 0) (by simp) ⟨by simp [trN], by rw [m5, fr]⟩
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        refine WP.skip (k := UO.length + (2 + n)) (by simp) ?_
        exact WP.skip (k := n) (by simp; omega) ⟨by simp [trN], by rw [m5, fr]⟩

theorem neC_ok {Γ : Ctx} {base d n : Nat} {l r : E} {s : St} (hΓ : GSP base s.m Γ) (hwl : wfA base s.m l) (hwr : wfA base s.m r) :
    WP (neC Γ base d n l r) 0 s (Hit s.m l ∨ Hit s.m r)
      (fun k t => k = (if trN (semE s.m l) (semE s.m r) = true then 0 else n) ∧ ∀ i, i < base + d → t.m i = s.m i) := by
  unfold neC
  apply WP.append
  refine WP.mono (opdC_ok hΓ hwl) Or.inl ?_
  rintro k t ⟨rfl, tm, tl⟩
  have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
  apply WP.append
  refine WP.mono (opdC_ok (hΓ.congr tb) (wfA_congr hwr tb)) (fun h => Or.inr (Hit_congr hwr tb h)) ?_
  rintro k t2 ⟨rfl, tm2, tr⟩
  rw [semE_congr hwr tb] at tr
  refine WP.mono (nePC_ok hΓ hwl hwr (tl.up (fun i hi => tm2 i (by omega))) tr) False.elim ?_
  rintro k t3 ⟨h1, h2⟩
  exact ⟨h1, fun i hi => by rw [h2, tm2 i (by omega)]; exact tm i hi⟩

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
  | .ne l r => Hit m l ∨ Hit m r
  | .ch l xs => Hit m l ∨ HitH m (semE m l) xs
  | .and a b => HitQ m a ∨ (trQ m a = true ∧ HitQ m b)
  | .or a b => HitQ m a ∨ (trQ m a = false ∧ HitQ m b)

omit [Att] [EnvOk] in
theorem chH_congr {m m' : Nat → W} {base : Nat} (h : ∀ i, i < base → m' i = m i) (xs : List (CmpOp × E)) : ∀ v, wfH base m v xs → trH m' v xs = trH m v xs ∧ wfH base m' v xs ∧ (HitH m' v xs → HitH m v xs) := by
  induction xs with
  | nil => intro v _; exact ⟨rfl, trivial, id⟩
  | cons x xs ih =>
    intro v hw
    obtain ⟨o, e⟩ := x
    have he := semE_congr hw.1 h
    cases hc : trC o v (semE m e)
    · refine ⟨by simp only [trH, he, hc, Bool.false_and], ⟨wfA_congr hw.1 h, fun h' => by rw [he, hc] at h'; cases h'⟩, ?_⟩
      intro hh; exact hh.imp (Hit_congr hw.1 h) (fun p => by rw [he, hc] at p; cases p.1)
    · obtain ⟨a, b, c⟩ := ih (semE m e) (hw.2 hc)
      refine ⟨by simp only [trH, he, a], ⟨wfA_congr hw.1 h, fun _ => by rw [he]; exact b⟩, ?_⟩
      intro hh; exact hh.imp (Hit_congr hw.1 h) (fun p => ⟨hc, by rw [he] at p; exact c p.2⟩)
omit [Att] [EnvOk] in
theorem trQ_congr {m m' : Nat → W} {base : Nat} {c : Cn} (hw : wfQ base m c) (h : ∀ i, i < base → m' i = m i) : trQ m' c = trQ m c := by
  induction c with
  | val e =>
    have key : wfA base m e → (semE m' e).isSome = (semE m e).isSome := fun hw => by rw [semE_congr hw h]
    cases e with
    | cmp c l r => simp only [trQ]; rw [semE_congr hw.1 h, semE_congr hw.2 h]
    | _ => exact key hw
  | ne l r => simp only [trQ]; rw [semE_congr hw.1 h, semE_congr hw.2 h]
  | ch l xs => simp only [trQ]; rw [semE_congr hw.1 h]; exact (chH_congr h xs _ hw.2).1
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
  | ne l r => exact ⟨wfA_congr hw.1 h, wfA_congr hw.2 h⟩
  | ch l xs => exact ⟨wfA_congr hw.1 h, by rw [semE_congr hw.1 h]; exact (chH_congr h xs _ hw.2).2.1⟩
  | and a b iha ihb => exact ⟨iha hw.1, fun ha => ihb (hw.2 (by rw [← trQ_congr hw.1 h]; exact ha))⟩
  | or a b iha ihb => exact ⟨iha hw.1, fun ha => ihb (hw.2 (by rw [← trQ_congr hw.1 h]; exact ha))⟩
omit [Att] [EnvOk] in
theorem HitQ_congr {m m' : Nat → W} {base : Nat} {c : Cn} (hw : wfQ base m c) (h : ∀ i, i < base → m' i = m i) (hh : HitQ m' c) : HitQ m c := by
  induction c with
  | val e => cases e with
    | cmp c l r => exact hh.imp (Hit_congr hw.1 h) (Hit_congr hw.2 h)
    | _ => exact Hit_congr hw h hh
  | ne l r => exact hh.imp (Hit_congr hw.1 h) (Hit_congr hw.2 h)
  | ch l xs => exact hh.imp (Hit_congr hw.1 h) (fun p => (chH_congr h xs _ hw.2).2.2 (by rw [← semE_congr hw.1 h]; exact p))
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
  | ne l r => exact neC_ok hΓ hw.1 hw.2
  | ch l xs =>
    simp only [compQ]
    apply WP.append
    refine WP.mono (opdC_ok hΓ hw.1) Or.inl ?_
    rintro k t ⟨rfl, tm, tl⟩
    refine WP.mono (chC_ok hΓ xs d (d + opdM (imay Γ l) l) l t (fun i hi => tm i (by omega)) hw.1 hw.2 (Nat.le_refl _) tl) Or.inr ?_
    rintro k t' ⟨h1, h2⟩
    exact ⟨h1, fun i hi => by rw [h2 i (by omega)]; exact tm i hi⟩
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

/-! ### 答えに直に置いた選ぶ演算 -/

omit [Env] [EnvOk] in
theorem imay_nomin {Γ : Ctx} {e : E} (h : nomin Γ e = true) : imay Γ e = false := by
  cases e with
  | sel c v => have h2 : nomin Γ v = true := h; simp [imay, h2]
  | _ => simp [imay, h]

omit [Env] [EnvOk] in
theorem mkV_tail (Γ : Ctx) (aw : Bool) (e : E) : mkV Γ aw e = tailV Γ aw false e := by
  unfold mkV tailV markE kd
  cases aw <;> cases imay Γ e <;> cases mu Γ e <;> cases nomin Γ e <;> rfl

omit [Att] [Env] [EnvOk] in
theorem un_nomin {a b : Option (Int × Int)} (h : nominR (un a b) = true) : nominR a = true ∧ nominR b = true := by
  cases a <;> cases b <;> simp only [un, nominR, decide_eq_true_eq] at h ⊢ <;> refine ⟨?_, ?_⟩ <;> first | trivial | omega

omit [Att] [EnvOk] in
theorem selU_ok {q a : Bool} {n : Nat} {v : Option Int} {s : St} {T : Prop} (h1 : q = false → v.isSome = decide (s.r 0 ≠ NICHE)) (h2 : q = true → v.isSome = (decide (s.r 0 ≠ NICHE) || decide (s.r 17 ≠ 0))) :
    WP (selU q a n) 0 s T (fun k t => t.m = s.m ∧ ((v.isSome = true ∧ k = 0) ∨ (v.isSome = false ∧ k = n ∧ t.r 0 = NICHE ∧ (a = true → t.r 17 = 0#64)))) := by
  cases q
  · by_cases hn : s.r 0 = NICHE
    · have hv : v.isSome = false := by rw [h1 rfl]; simp [hn]
      cases a <;> simp [WP, selU, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]
    · have hv : v.isSome = true := by rw [h1 rfl]; simp [hn]
      cases a <;> simp [WP, selU, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]
  · have := selT_ok (T := T) (q := true) (aw := a) (n := n) h1 h2
    simpa [selU] using this

omit [Att] [EnvOk] in
theorem orS_ok {q : Bool} {n : Nat} {v : Option Int} {s : St} {T : Prop} (h1 : q = false → v.isSome = decide (s.r 0 ≠ NICHE)) (h2 : q = true → v.isSome = (decide (s.r 0 ≠ NICHE) || decide (s.r 17 ≠ 0))) :
    WP (orS q n) 0 s T (fun k t => t.m = s.m ∧ k = if v.isSome = true then 0 else n) := by
  by_cases hn : s.r 0 = NICHE
  · cases q
    · have hv : v.isSome = false := by rw [h1 rfl]; simp [hn]
      simp [WP, orS, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]
    · by_cases hf : s.r 17 = 0#64
      · have hv : v.isSome = false := by rw [h2 rfl]; simp [hn, hf]
        simp [WP, orS, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv, hf]
      · have hv : v.isSome = true := by rw [h2 rfl]; simp [hf]
        simp [WP, orS, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv, hf]
  · have hv : v.isSome = true := by
      cases q
      · rw [h1 rfl]; simp [hn]
      · rw [h2 rfl]; simp [hn]
    cases q <;> simp [WP, orS, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]

/-- 印を合わせても、値の語は変わらない -/
theorem mkV_ok {Γ : Ctx} {m : Nat → W} {base : Nat} {aw : Bool} {e : E} {s : St} {T : Prop} (hΓ : GSP base m Γ) (hw : wfA base m e)
    (hp : PostE Γ (aw && imay Γ e) e (semE m e) (s.r 0) (s.r 17)) :
    WP (mkV Γ aw e) 0 s T (fun k t => k = 0 ∧ t.m = s.m ∧ t.r 0 = s.r 0 ∧ PostV Γ aw false e (semE m e) (t.r 0) (t.r 17)) := by
  have h := tailV_ok (g := false) (T := False) (m := m) hΓ hw rfl hp
  rw [← mkV_tail] at h
  unfold mkV at h ⊢
  cases hc : (aw && !imay Γ e)
  · rw [hc] at h; exact ⟨h.1, h.2.1, rfl, h.2.2⟩
  · rw [hc] at h; simp only [ite_true] at h ⊢
    by_cases hk : kd Γ e = .w1
    · simp only [hk, ite_true] at h ⊢
      have h' : 0 = 0 ∧ (stepJ (.mov1 17) s).m = s.m ∧ PostV Γ aw false e (semE m e) ((stepJ (.mov1 17) s).r 0) ((stepJ (.mov1 17) s).r 17) := h
      exact wp_act (t := stepJ (.mov1 17) s) rfl ⟨rfl, rfl, by simp [stepJ, St.set], h'.2.2⟩
    · simp only [hk, ite_false] at h ⊢
      have h' : 0 = 0 ∧ (stepJ (.mov0 17) s).m = s.m ∧ PostV Γ aw false e (semE m e) ((stepJ (.mov0 17) s).r 0) ((stepJ (.mov0 17) s).r 17) := h
      exact wp_act (t := stepJ (.mov0 17) s) rfl ⟨rfl, rfl, by simp [stepJ, St.set], h'.2.2⟩

/-- 出し終わり: 関数の終わりへ飛んだ(k = n。答えの約束は `G`)か、並びの後ろへ流れた(k = 0) -/
def QT (G : Option Int → W → W → Prop) (fr : Prop) (P : W → W → Prop) (b n : Nat) (m : Nat → W) (v : Option Int) (k : Nat) (t : St) : Prop :=
  (k = n ∧ G v (t.r 0) (t.r 17)) ∨ (k = 0 ∧ (fr → ∀ i, i < b → t.m i = m i) ∧ P (t.r 0) (t.r 17))

section Tail
variable {lf : Nat → Bool → E → List H} {Γ : Ctx} {base d : Nat} {C : Bool → E → Prop} {G : Option Int → W → W → Prop} {fr : Prop}

/-- 選ばれた側: 出して、印を合わせる -/
theorem side_ok {e : E} {n : Nat} {a : Bool} {s : St} (hΓ : GSP base s.m Γ) (hw : wfA base s.m e)
    (ih : WP (tB lf Γ base d ((mkV Γ a e).length + n) (a && imay Γ e) e) 0 s (Hit s.m e) (QT G fr (PostE Γ (a && imay Γ e) e (semE s.m e)) (base + d) ((mkV Γ a e).length + n) s.m (semE s.m e))) :
    WP (tB lf Γ base d ((mkV Γ a e).length + n) (a && imay Γ e) e ++ mkV Γ a e) 0 s (Hit s.m e) (QT G fr (PostV Γ a false e (semE s.m e)) (base + d) n s.m (semE s.m e)) := by
  apply WP.append
  refine WP.mono ih id ?_
  rintro k t (⟨rfl, hg⟩ | ⟨rfl, tm, tp⟩)
  · exact WP.skip rfl (Or.inl ⟨rfl, hg⟩)
  · rw [mkV_tail]
    refine WP.mono (tailV_ok (g := false) (T := Hit s.m e) (m := s.m) hΓ hw rfl tp) (fun h => h.elim (fun h => by cases h.1) id) ?_
    rintro k u ⟨rfl, um, up⟩
    exact Or.inr ⟨rfl, fun hf i hi => by rw [um]; exact tm hf i hi, up⟩

/-- 並びの後ろの部分へ移った時の、始まりの読み替え -/
theorem side_to {e : E} {n : Nat} {P : W → W → Prop} {m m' : Nat → W} {v : Option Int} {k : Nat} {t : St} {b : Nat} (hm : ∀ i, i < b → m' i = m i) (h : QT G fr P b n m' v k t) : QT G fr P b n m v k t :=
  h.imp id (fun h => ⟨h.1, fun hf i hi => by rw [h.2.1 hf i hi]; exact hm i hi, h.2.2⟩)

/-- 選ばれた側の読みは、全体の読みになる -/
theorem post_sel {c v : E} {a : Bool} {m : Nat → W} {x f : W} (hΓ : GSP base m Γ) (hw : wfA base m v) (hi : a = false → imay Γ (.sel c v) = false)
    (hp : PostV Γ a false v (semE m v) x f) : PostE Γ a (.sel c v) (semE m v) x f := by
  unfold PostV at hp; simp only [PostE]
  cases a
  · simp only [Bool.false_eq_true, ite_false] at hp ⊢
    cases hmv : mu Γ v
    · have hx := hp.2.1 hmv
      cases hmm : mu Γ (.sel c v)
      · exact hx
      · have hn : nomin Γ v = true := by have := hi rfl; simpa [imay, hmm, hmv] using this
        have hne : x ≠ NICHE := fun hh => nomin_ok hΓ hw hn hx (by rw [hh, toInt_niche]; rfl)
        rw [hx]; simp only [ite_true, decode]; exact ite_eq_right hne
    · have hmm : mu Γ (.sel c v) = true := by show (mu Γ c || mu Γ v) = true; rw [hmv, Bool.or_true]
      rw [hmm]; exact hp.1 hmv
  · exact hp

theorem imay_selv {c v : E} (h : imay Γ (.sel c v) = false) : imay Γ v = false := by
  cases hn : nomin Γ v
  · simp only [imay, hn, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at h; exact h.1
  · exact imay_nomin hn
theorem imay_altb {x b : E} (h : imay Γ (.alt x b) = false) : imay Γ x = false ∧ (mu Γ x = true → imay Γ b = false) := by
  cases hn : nomin Γ (.alt x b)
  · simp only [imay, hn, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at h
    exact ⟨h.1, fun hm => by have := h.2; rw [hm] at this; simpa using this⟩
  · obtain ⟨h1, h2⟩ := un_nomin (show nominR (un (an Γ x).1 (an Γ b).1) = true from hn)
    exact ⟨imay_nomin h1, fun _ => imay_nomin h2⟩

/-- `a | b` の b を読んだ時 -/
theorem post_altb {x b : E} {a : Bool} {z : Option Int} {y f : W} (hm : mu Γ x = true) (hp : PostV Γ a false b z y f) : PostE Γ a (.alt x b) z y f := by
  unfold PostV at hp; simp only [PostE]
  have hmm : mu Γ (.alt x b) = mu Γ b := by show (mu Γ x && mu Γ b) = mu Γ b; rw [hm, Bool.true_and]
  rw [hmm]
  cases a
  · simp only [Bool.false_eq_true, ite_false] at hp ⊢
    cases hb : mu Γ b
    · exact hp.2.1 hb
    · exact hp.1 hb
  · exact hp

/-- `a | b` の a が値の時 -/
theorem post_alta {x b : E} {a : Bool} {z : Option Int} {y f : W} (hs : z.isSome = true) (hp : PostV Γ a false x z y f) : PostE Γ a (.alt x b) z y f := by
  unfold PostV at hp; simp only [PostE]
  cases a
  · simp only [Bool.false_eq_true, ite_false] at hp ⊢
    have hmm : mu Γ (.alt x b) = (mu Γ x && mu Γ b) := rfl
    rw [hmm]
    cases hx : mu Γ x
    · exact hp.2.1 hx
    · have h := hp.1 hx
      cases mu Γ b
      · rw [← h] at hs ⊢; unfold decode at hs ⊢; split at hs
        · cases hs
        · rename_i hn; simp only [hn]; rfl
      · exact h
  · exact hp

variable (hlf : ∀ n a e s, isS e = false → GSP base s.m Γ → wfA base s.m e → C a e → WP (lf n a e) 0 s (Hit s.m e) (QT G fr (PostE Γ a e (semE s.m e)) (base + d) n s.m (semE s.m e)))
include hlf

/-- `a | b` のふつうの形 -/
theorem altG_ok {x b : E} {n : Nat} {a : Bool} {s : St} (hΓ : GSP base s.m Γ) (hw : wfA base s.m (.alt x b))
    (ihb : ∀ u : St, GSP base u.m Γ → wfA base u.m b → mu Γ x = true →
      WP (tB lf Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b) 0 u (Hit u.m b) (QT G fr (PostE Γ (a && imay Γ b) b (semE u.m b)) (base + d) ((mkV Γ a b).length + n) u.m (semE u.m b))) :
    WP (compP Γ base (a && imay Γ x) d x ++ (mkV Γ a x ++ (if mu Γ x then altT (a && imay Γ x) (tB lf Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b).length ++
        (tB lf Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b) else []))) 0 s (Hit s.m (.alt x b))
      (QT G fr (PostE Γ a (.alt x b) (semE s.m (.alt x b))) (base + d) n s.m (semE s.m (.alt x b))) := by
  obtain ⟨hwx, -, hwb⟩ := hw
  apply WP.append
  refine WP.mono (compP_ok base x _ d s hΓ hwx) Or.inl ?_
  rintro k t ⟨rfl, tm, tp⟩
  have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
  apply WP.append
  refine WP.mono (mkV_ok (T := False) (m := s.m) hΓ hwx tp) False.elim ?_
  rintro k t1 ⟨rfl, t1m, h1, t1p⟩
  have t1m' : ∀ i, i < base + d → t1.m i = s.m i := fun i hi => by rw [t1m]; exact tm i hi
  cases hm : mu Γ x
  · simp only [Bool.false_eq_true, ite_false]
    have hs := (read_g hΓ hwx (fun h => (Bool.and_eq_true _ _ ▸ h).2) tp).1 hm
    have he : semE s.m (.alt x b) = semE s.m x := by simp only [semE, hs, ite_true]
    rw [he]
    exact Or.inr ⟨rfl, fun _ => t1m', post_alta hs t1p⟩
  · simp only [ite_true]
    generalize hB : tB lf Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b = B
    apply WP.append
    -- x を見る所は、合わせた後の印でも同じ読み
    have r1 : (a && imay Γ x) = false → (semE s.m x).isSome = decide (t1.r 0 ≠ NICHE) := by
      intro hq
      unfold PostV at t1p
      cases a
      · simp only [Bool.false_eq_true, ite_false] at t1p
        rw [← t1p.1 hm]; unfold decode; by_cases hx : t1.r 0 = NICHE <;> simp [hx]
      · simp only [Bool.true_and] at hq
        rw [hq] at tp; simp only [Bool.and_false] at tp
        have h0 := (post_word hΓ hwx tp).1 hm
        rw [h1, ← h0]; unfold decode; by_cases hx : t.r 0 = NICHE <;> simp [hx]
    have r2 : (a && imay Γ x) = true → (semE s.m x).isSome = (decide (t1.r 0 ≠ NICHE) || decide (t1.r 17 ≠ 0)) := by
      intro hq
      have ha : a = true := (Bool.and_eq_true _ _ ▸ hq).1
      subst ha
      unfold PostV at t1p; simp only [ite_true] at t1p
      rw [← t1p]; unfold decodeP
      by_cases hx : t1.r 0 = NICHE
      · by_cases hf : t1.r 17 = 0#64 <;> simp [hx, hf]
      · simp [hx]
    refine WP.mono (altT_ok (T := Hit s.m (.alt x b)) r1 r2) id ?_
    rintro k u ⟨um, u0, u17, rfl⟩
    have um' : ∀ i, i < base + d → u.m i = s.m i := fun i hi => by rw [um]; exact t1m' i hi
    cases hx : (semE s.m x).isSome
    · simp only [Bool.false_eq_true, ite_false]
      have hb := hwb hx
      have ub : ∀ i, i < base → u.m i = s.m i := fun i hi => um' i (by omega)
      have he : semE s.m (.alt x b) = semE s.m b := by simp only [semE, hx]; rfl
      rw [← hB, he]
      refine WP.mono (side_ok (hΓ.congr ub) (wfA_congr hb ub) (ihb u (hΓ.congr ub) (wfA_congr hb ub) hm)) (fun h => Or.inr ⟨hx, Or.inr (Hit_congr hb ub h)⟩) ?_
      intro k w hw
      rw [semE_congr hb ub] at hw
      exact (side_to (e := b) um' hw).imp id (fun h => ⟨h.1, h.2.1, post_altb hm h.2.2⟩)
    · simp only [ite_true]
      have he : semE s.m (.alt x b) = semE s.m x := by simp only [semE, hx, ite_true]
      refine WP.skip (k := 0) rfl (Or.inr ⟨rfl, fun _ => um', ?_⟩)
      rw [he, u0, u17]; exact post_alta hx t1p

theorem tB_ok (hCv : ∀ (a : Bool) (c v : E), C a (.sel c v) → C (a && imay Γ v) v) (hCb : ∀ (a : Bool) (x b : E), C a (.alt x b) → C (a && imay Γ b) b)
    (hCw : ∀ (a : Bool) (c v b : E), mu Γ v = false → C a (.alt (.sel c v) b) → C (a && imay Γ v) v) : ∀ (e : E) (n : Nat) (a : Bool) (s : St), GSP base s.m Γ → wfA base s.m e → C a e → (a = false → isS e = true → imay Γ e = false) →
    WP (tB lf Γ base d n a e) 0 s (Hit s.m e) (QT G fr (PostE Γ a e (semE s.m e)) (base + d) n s.m (semE s.m e))
  | .sel c v, n, a, s, hΓ, hw, hC, hi => by
    obtain ⟨hwc, -, hwv⟩ := hw
    have hi' : a = false → imay Γ (.sel c v) = false := fun h => hi h rfl
    have ihv := fun (u : St) (h1 : GSP base u.m Γ) (h2 : wfA base u.m v) => tB_ok hCv hCb hCw v ((mkV Γ a v).length + n) (a && imay Γ v) u h1 h2 (hCv _ _ _ hC)
      (fun h _ => by cases a with | false => exact imay_selv (hi' rfl) | true => simpa using h)
    simp only [tB]
    generalize hV : tB lf Γ base d ((mkV Γ a v).length + n) (a && imay Γ v) v ++ mkV Γ a v = V
    apply WP.append
    refine WP.mono (compP_ok base c (imay Γ c) d s hΓ hwc) Or.inl ?_
    rintro k t ⟨rfl, tm, tp⟩
    obtain ⟨r1, r2, r3, -⟩ := read_g hΓ hwc id tp
    have body : (semE s.m c).isSome = true → ∀ u : St, (∀ i, i < base + d → u.m i = s.m i) →
        WP V 0 u (Hit s.m (.sel c v)) (QT G fr (PostE Γ a (.sel c v) (semE s.m (.sel c v))) (base + d) n s.m (semE s.m (.sel c v))) := by
      intro hc u um
      have ub : ∀ i, i < base → u.m i = s.m i := fun i hi => um i (by omega)
      have hv := hwv hc
      have he : semE s.m (.sel c v) = semE s.m v := by simp only [semE, hc, ite_true]
      rw [← hV, he]
      refine WP.mono (side_ok (hΓ.congr ub) (wfA_congr hv ub) (ihv u (hΓ.congr ub) (wfA_congr hv ub))) (fun h => Or.inr ⟨hc, Or.inr (Hit_congr hv ub h)⟩) ?_
      intro k w hw
      rw [semE_congr hv ub] at hw
      exact (side_to (e := v) um hw).imp id (fun h => ⟨h.1, h.2.1, post_sel hΓ hv hi' h.2.2⟩)
    cases hm : mu Γ c
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]; exact body (r1 hm) t tm
    · simp only [ite_true]
      apply WP.append
      refine WP.mono (selU_ok (v := semE s.m c) (r2 hm) r3) id ?_
      rintro k u ⟨um, ⟨hc, rfl⟩ | ⟨hc, rfl, u0, u17⟩⟩
      · exact body hc u (fun i hi => by rw [um]; exact tm i hi)
      · refine WP.skip (k := 0) rfl (Or.inr ⟨rfl, fun _ i hi => by rw [um]; exact tm i hi, ?_⟩)
        have he : semE s.m (.sel c v) = none := by simp only [semE, hc]; rfl
        have hmm : mu Γ (.sel c v) = true := by show (mu Γ c || mu Γ v) = true; rw [hm]; rfl
        rw [he]; simp only [PostE, hmm]
        cases a
        · simp [decode, u0]
        · simp [decodeP, u0, u17 rfl]
  | .alt x b, n, a, s, hΓ, hw, hC, hi => by
    have hi' : a = false → imay Γ (.alt x b) = false := fun h => hi h rfl
    have ihb := fun (u : St) (h1 : GSP base u.m Γ) (h2 : wfA base u.m b) (hm : mu Γ x = true) => tB_ok hCv hCb hCw b ((mkV Γ a b).length + n) (a && imay Γ b) u h1 h2 (hCb _ _ _ hC)
      (fun h _ => by cases a with | false => exact (imay_altb (hi' rfl)).2 hm | true => simpa using h)
    have gen := altG_ok hlf (n := n) (a := a) hΓ hw ihb
    cases x with
    | sel c v =>
      simp only [tB]
      cases hmv : mu Γ v
      · simp only [Bool.false_eq_true, ite_false]
        obtain ⟨⟨hwc, -, hwv⟩, -, hwb⟩ := hw
        generalize hB : tB lf Γ base d ((mkV Γ a b).length + n) (a && imay Γ b) b ++ mkV Γ a b = B
        have ihv := fun (u : St) (h1 : GSP base u.m Γ) (h2 : wfA base u.m v) => tB_ok hCv hCb hCw v ((mkV Γ a v).length + (B.length + 1 + n)) (a && imay Γ v) u h1 h2 (hCw _ _ _ _ hmv hC)
          (fun h _ => by cases a with | false => exact imay_selv (imay_altb (hi' rfl)).1 | true => simpa using h)
        generalize hV : tB lf Γ base d ((mkV Γ a v).length + (B.length + 1 + n)) (a && imay Γ v) v ++ mkV Γ a v = V
        apply WP.append
        refine WP.mono (compP_ok base c (imay Γ c) d s hΓ hwc) (fun h => Or.inl (Or.inl h)) ?_
        rintro k t ⟨rfl, tm, tp⟩
        obtain ⟨r1, r2, r3, -⟩ := read_g hΓ hwc id tp
        have hmx : mu Γ (.sel c v) = mu Γ c := by show (mu Γ c || mu Γ v) = mu Γ c; rw [hmv, Bool.or_false]
        -- c が値: v が答え
        have body : (semE s.m c).isSome = true → ∀ u : St, (∀ i, i < base + d → u.m i = s.m i) →
            WP (V ++ ([h (.b (B.length + 1))] ++ B)) 0 u (Hit s.m (.alt (.sel c v) b)) (QT G fr (PostE Γ a (.alt (.sel c v) b) (semE s.m (.alt (.sel c v) b))) (base + d) n s.m (semE s.m (.alt (.sel c v) b))) := by
          intro hc u um
          have ub : ∀ i, i < base → u.m i = s.m i := fun i hi => um i (by omega)
          have hv := hwv hc
          have hsv : (semE s.m v).isSome = true := by obtain ⟨z, hz⟩ := (an_ok hΓ hv).2 hmv; rw [hz]; rfl
          have he : semE s.m (.alt (.sel c v) b) = semE s.m v := by simp only [semE, hc, ite_true, hsv]
          rw [← hV, he]
          apply WP.append
          refine WP.mono (side_ok (hΓ.congr ub) (wfA_congr hv ub) (ihv u (hΓ.congr ub) (wfA_congr hv ub))) (fun h => Or.inl (Or.inr ⟨hc, Or.inr (Hit_congr hv ub h)⟩)) ?_
          intro k w hw
          rw [semE_congr hv ub] at hw
          rcases side_to (e := v) um hw with ⟨rfl, hg⟩ | ⟨rfl, wm, wp⟩
          · exact WP.skip (k := n) (by simp) (Or.inl ⟨rfl, hg⟩)
          · refine WP.append (wp_b ?_)
            refine WP.skip (k := 0) (by omega) (Or.inr ⟨rfl, wm, ?_⟩)
            -- v は必ず値なので、全体の読みでも同じ
            have hpv : PostV Γ a false (.sel c v) (semE s.m v) (w.r 0) (w.r 17) := by
              have h1 := post_sel (c := c) hΓ hv (fun h => (imay_altb (hi' h)).1) wp
              unfold PostV; simp only [PostE] at h1
              cases a
              · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
                exact ⟨fun h => by rw [h] at h1; exact h1, fun h => by rw [h] at h1; exact h1, fun h => by cases h⟩
              · exact h1
            exact post_alta hsv hpv
        cases hm : mu Γ c
        · simp only [Bool.false_eq_true, ite_false, List.nil_append]; exact body (r1 hm) t tm
        · simp only [ite_true]
          apply WP.append
          refine WP.mono (orS_ok (v := semE s.m c) (r2 hm) r3) id ?_
          rintro k u ⟨um, rfl⟩
          have um' : ∀ i, i < base + d → u.m i = s.m i := fun i hi => by rw [um]; exact tm i hi
          cases hc : (semE s.m c).isSome
          · simp only [Bool.false_eq_true, ite_false]
            have hx : (semE s.m (.sel c v)).isSome = false := by simp only [semE, hc]; rfl
            have hb := hwb hx
            have ub : ∀ i, i < base → u.m i = s.m i := fun i hi => um' i (by omega)
            have he : semE s.m (.alt (.sel c v) b) = semE s.m b := by
              show (if (semE s.m (.sel c v)).isSome = true then _ else _) = _; rw [hx]; rfl
            apply WP.append
            refine WP.skip (k := 1) rfl ?_
            apply WP.append
            refine WP.skip (k := 0) rfl ?_
            rw [← hB, he]
            refine WP.mono (side_ok (hΓ.congr ub) (wfA_congr hb ub) (ihb u (hΓ.congr ub) (wfA_congr hb ub) (by rw [hmx, hm]))) (fun h => Or.inr ⟨hx, Or.inr (Hit_congr hb ub h)⟩) ?_
            intro k w hw
            rw [semE_congr hb ub] at hw
            exact (side_to (e := b) um' hw).imp id (fun h => ⟨h.1, h.2.1, post_altb (by rw [hmx, hm]) h.2.2⟩)
          · simp only [ite_true]; exact body hc u um'
      · simp only [ite_true]; exact gen
    | _ => exact gen
  | .lit k, n, a, s, hΓ, hw, hC, _ => hlf n a _ s rfl hΓ hw hC
  | .var k, n, a, s, hΓ, hw, hC, _ => hlf n a _ s rfl hΓ hw hC
  | .neg e, n, a, s, hΓ, hw, hC, _ => hlf n a _ s rfl hΓ hw hC
  | .op o l r, n, a, s, hΓ, hw, hC, _ => hlf n a _ s rfl hΓ hw hC
  | .cmp c l r, n, a, s, hΓ, hw, hC, _ => hlf n a _ s rfl hΓ hw hC
  | .callN f as, n, a, s, hΓ, hw, hC, _ => hlf n a _ s rfl hΓ hw hC
  | .anil, n, a, s, hΓ, hw, hC, _ => hlf n a _ s rfl hΓ hw hC
  | .acons e r, n, a, s, hΓ, hw, hC, _ => hlf n a _ s rfl hΓ hw hC
end Tail

/-- 答えに着くまでに読む条件と値の、途中の演算の値がちょうど最小値になる -/
def HitR (m : Nat → W) : Rows → Prop
  | .nil => False
  | .dflt e => Hit m e
  | .row c v rest => HitQ m c ∨ (if trQ m c = true then HitR m v else HitR m rest)

omit [Att] [EnvOk] in
theorem semR_congr {m m' : Nat → W} {base : Nat} {R : Rows} (hw : wfR base m R) (h : ∀ i, i < base → m' i = m i) : semR m' R = semR m R := by
  induction R with
  | nil => rfl
  | dflt e => exact semE_congr hw h
  | row c v rest iv ih =>
    simp only [semR]; rw [trQ_congr hw.1 h]
    cases hc : trQ m c
    · simp only [Bool.false_eq_true, ite_false]; exact ih (hw.2.2 hc)
    · simp only [ite_true]; exact iv (hw.2.1 hc)
omit [Att] [EnvOk] in
theorem wfR_congr {m m' : Nat → W} {base : Nat} {R : Rows} (hw : wfR base m R) (h : ∀ i, i < base → m' i = m i) : wfR base m' R := by
  induction R with
  | nil => trivial
  | dflt e => exact wfA_congr hw h
  | row c v rest iv ih =>
    have e := trQ_congr hw.1 h
    exact ⟨wfQ_congr hw.1 h, fun hc => iv (hw.2.1 (by rw [← e]; exact hc)), fun hc => ih (hw.2.2 (by rw [← e]; exact hc))⟩
omit [Att] [EnvOk] in
theorem HitR_congr {m m' : Nat → W} {base : Nat} {R : Rows} (hw : wfR base m R) (h : ∀ i, i < base → m' i = m i) (hh : HitR m' R) : HitR m R := by
  induction R with
  | nil => exact hh
  | dflt e => exact Hit_congr hw h hh
  | row c v rest iv ih =>
    simp only [HitR] at hh ⊢; rw [trQ_congr hw.1 h] at hh
    refine hh.imp (HitQ_congr hw.1 h) ?_
    cases hc : trQ m c
    · simp only [Bool.false_eq_true, ite_false]; exact ih (hw.2.2 hc)
    · simp only [ite_true]; exact iv (hw.2.1 hc)

/-- 枝の答えの読み。`aw`: 値の語と印の対。印なしで `m`: niche は `!_`。印なしで `m` でない: どのビット列も値 -/
def PW (aw m : Bool) (v : Option Int) (x f : W) : Prop := if aw then decodeP x f = v else if m then decode x = v else v = some x.toInt

omit [Env] [EnvOk] in
/-- 印を合わせた読みから、枝の答えの読みへ -/
theorem pv_pw {Γ : Ctx} {aw m : Bool} {e : E} {m0 : Nat → W} {base : Nat} [Env] [EnvOk] {x f : W} (hΓ : GSP base m0 Γ) (hw : wfA base m0 e) (hk : ckW aw m Γ (.dflt e) = true)
    (hp : PostV Γ aw false e (semE m0 e) x f) : PW aw m (semE m0 e) x f := by
  unfold PostV at hp; unfold PW
  cases aw
  · simp only [Bool.false_eq_true, ite_false] at hp ⊢
    simp only [ckW, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hk
    cases hm : mu Γ e
    · have hv := hp.2.1 hm
      cases m
      · exact hv
      · have hn : nomin Γ e = true := by simpa [hm] using hk.1
        have hne : x ≠ NICHE := fun hx => (nomin_ok hΓ hw hn hv) (by rw [hx, toInt_niche]; rfl)
        rw [hv]; simp only [ite_true, decode]; exact ite_eq_right hne
    · cases m
      · simp [hm] at hk
      · exact hp.1 hm
  · exact hp

/-- 枝の値(1 つの式) -/
theorem compV_ok {Γ : Ctx} {base d : Nat} {aw m : Bool} {e : E} {s : St} (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) (hk : ckW aw m Γ (.dflt e) = true) :
    WP (compV Γ base d aw e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ PW aw m (semE s.m e) (t.r 0) (t.r 17)) := by
  have h := side_ok (G := fun _ _ _ => False) (fr := True) (n := 0) (a := aw) hΓ hw
    (tB_ok (C := fun _ _ => True) (lf := fun _ a e => compP Γ base a d e)
      (fun n a e s _ h1 h2 _ => WP.mono (compP_ok base e a d s h1 h2) id (fun k t h => Or.inr ⟨h.1, fun _ => h.2.1, h.2.2⟩))
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) e ((mkV Γ aw e).length + 0) (aw && imay Γ e) s hΓ hw trivial
      (fun h hs => by
        cases aw
        · have h1 : ((if m then mu Γ e || nomin Γ e else !mu Γ e) && (!isS e || !imay Γ e)) = true := hk
          have this : isS e = false ∨ imay Γ e = false := by
            have := (Bool.and_eq_true _ _ ▸ h1).2
            simpa using this
          rcases this with h | h
          · rw [hs] at h; cases h
          · exact h
        · simpa using h))
  unfold compV; refine WP.mono h id ?_
  rintro k t (⟨_, h⟩ | ⟨rfl, h1, h2⟩)
  · exact h.elim
  · exact ⟨rfl, h1 trivial, pv_pw hΓ hw hk h2⟩

omit [EnvOk] in
theorem mark_act (Γ : Ctx) (v : Rows) (t : St) : actH (.j (markV Γ v)) t = some (0, stepJ (markV Γ v) t) := by unfold markV; split <;> rfl
omit [EnvOk] [Env] in
theorem mark_m (Γ : Ctx) (v : Rows) (t : St) : (stepJ (markV Γ v) t).m = t.m := by unfold markV; split <;> rfl
/-- 印なしで出した値に、後から印を付ける -/
theorem mark_ok {Γ : Ctx} {m : Bool} {v : Rows} {z : Option Int} {t : St} (h2 : PW false (muR Γ v || nomR Γ v) z (t.r 0) (t.r 17)) :
    PW true m z ((stepJ (markV Γ v) t).r 0) ((stepJ (markV Γ v) t).r 17) := by
  cases hm : muR Γ v <;> cases hn' : nomR Γ v <;> simp only [markV, hm, hn', Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and, Bool.or_self, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_eq_true, ite_true, ite_false, PW] at h2 ⊢
  all_goals
    first | rw [h2] | rw [← h2]
    by_cases hx : t.r 0 = NICHE
    · simp [stepJ, St.set, decodeP, decode, hx]; try rw [toInt_niche]; rfl
    · simp [stepJ, St.set, decodeP, decode, hx]

/-- **枝の意味保存**: 終わりに着けば、条件の成り立った最初の行の値(`!_` でも。値は枝の入れ子でもよい)が答え。罠 7 で止まるのは、読んだ所の演算の値がちょうど最小値になる時だけ -/
theorem compW_ok {base : Nat} (R : Rows) (d : Nat) (aw m : Bool) (Γ : Ctx) (s : St) (hΓ : GSP base s.m Γ) (hw : wfR base s.m R) (hn : ckW aw m Γ R = true) :
    WP (compW base d aw Γ R) 0 s (HitR s.m R) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ PW aw m (semR s.m R) (t.r 0) (t.r 17)) := by
  induction R generalizing Γ s aw m with
  | nil =>
    cases aw
    · have hm : m = true := by simpa [ckW] using hn
      subst hm; cases hme : Att.me <;> simp only [compW, hme] <;> exact ⟨rfl, fun _ _ => rfl, by simp [PW, semR, decode, stepJ, step, St.set]⟩
    · have e0 : compW base d true Γ .nil = [h (.movz 0), .j (.mov0 17), .j (.mov0 17)] := by simp [compW]
      rw [e0]; exact ⟨rfl, fun _ _ => rfl, by simp [PW, semR, decodeP, stepJ, step, St.set]⟩
  | dflt e =>
    exact compV_ok hΓ hw hn
  | row c v rest iv ih =>
    obtain ⟨wc, wv, wr⟩ := hw
    simp only [ckW, Bool.and_eq_true] at hn
    obtain ⟨nv, nr⟩ := hn
    simp only [compW]
    apply WP.append
    refine WP.mono (compQ_ok c d _ s hΓ wc) Or.inl ?_
    rintro k t ⟨hk, tm⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    cases hc : trQ s.m c
    · rw [hc] at hk; simp only [Bool.false_eq_true, ite_false] at hk
      -- 外れ: 値と「終わりへ」を飛ばして、次の行
      apply WP.append
      refine WP.skip (k := 1) hk ?_
      apply WP.append
      refine WP.skip (k := 0) rfl ?_
      refine WP.mono (ih aw m _ t ((cuP_ok c hΓ wc hc).congr tb) (wfR_congr (wr hc) tb) nr) (fun h => Or.inr (by rw [hc]; exact HitR_congr (wr hc) tb h)) ?_
      rintro k t' ⟨rfl, h1, h2⟩
      rw [semR_congr (wr hc) tb] at h2
      exact ⟨rfl, fun i hi => by rw [h1 i hi]; exact tm i hi, by simp only [semR, hc]; exact h2⟩
    · rw [hc] at hk; simp only [ite_true] at hk; subst hk
      have fin : ∀ t' : St, (∀ i, i < base + d → t'.m i = s.m i) → PW aw m (semR s.m v) (t'.r 0) (t'.r 17) →
          WP ([h (.b ((compW base d aw (cuP Γ c false) rest).length + 1))] ++ compW base d aw (cuP Γ c false) rest) 0 t' (HitR s.m (.row c v rest))
            (fun k u => k = 0 ∧ (∀ i, i < base + d → u.m i = s.m i) ∧ PW aw m (semR s.m (.row c v rest)) (u.r 0) (u.r 17)) := by
        intro t' h1 h2
        refine WP.append (wp_b ?_)
        exact WP.skip (k := 0) (by omega) ⟨rfl, h1, by simp only [semR, hc]; exact h2⟩
      apply WP.append
      apply WP.append
      refine WP.mono (iv _ _ _ t ((cuP_ok c hΓ wc hc).congr tb) (wfR_congr (wv hc) tb) nv) (fun h => Or.inr (by rw [hc]; exact HitR_congr (wv hc) tb h)) ?_
      rintro k t' ⟨rfl, h1, h2⟩
      rw [semR_congr (wv hc) tb] at h2
      have h1' : ∀ i, i < base + d → t'.m i = s.m i := fun i hi => by rw [h1 i hi]; exact tm i hi
      cases aw
      · simp only [Bool.false_and, Bool.false_eq_true, ite_false] at h2 ⊢
        exact fin t' h1' h2
      · cases hi : imayV (cuP Γ c true) v
        · simp only [hi, Bool.and_false, ite_true, Bool.not_false, Bool.and_self] at h2 ⊢
          exact wp_act (mark_act _ _ _) (fin _ (by rw [mark_m]; exact h1') (mark_ok h2))
        · simp only [hi, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at h2 ⊢
          exact fin t' h1' h2

/-- 関数の答えとしての枝: 対で返す関数か、最小値に着きうるなら対の読み、ほかは 1 語の読み -/
theorem rootW_ok (base : Nat) (R : Rows) (s : St) (hw : wfR base s.m R) (hk : ckW (rootAwR (fun _ => none) R) true (fun _ => none) R = true) :
    WP (rootW base R) 0 s (HitR s.m R) (fun k t => k = 0 ∧ (∀ i, i < base → t.m i = s.m i) ∧ RP (rootAwR (fun _ => none) R) (semR s.m R) (t.r 0) (t.r 17)) :=
  compW_ok R 0 _ true _ s (GSP.empty base s.m) hw hk

/-- 読む所の、どの演算の値も最小値にならなければ、必ず終わりに着いて、答えは枝の値 -/
theorem rootW_reaches (base : Nat) (R : Rows) (s : St) (hw : wfR base s.m R) (hk : ckW (rootAwR (fun _ => none) R) true (fun _ => none) R = true) (hh : ¬ HitR s.m R) :
    ∃ t, ex (rootW base R) 0 s = some (0, t) ∧ (∀ i, i < base → t.m i = s.m i) ∧ RP (rootAwR (fun _ => none) R) (semR s.m R) (t.r 0) (t.r 17) := by
  have h := (rootW_ok base R s hw hk).sound
  cases he : ex (rootW base R) 0 s with
  | none => rw [he] at h; exact absurd h hh
  | some p => obtain ⟨k, t⟩ := p; rw [he] at h; obtain ⟨rfl, h1, h2⟩ := h; exact ⟨t, rfl, h1, h2⟩

end SirZP
