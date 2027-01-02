import SirZP
/-!
# 既定の形(最小値を対で運ぶ)の、算術の式の翻訳と意味保存(SirZPE、2027-01-01)

`SirZP` は演算 1 つの命令列を扱う。ここでは、式の木(名前・字面・符号・`+ - * / %`・比べの値(`!=` と 3 項の連なりも)・選ぶ演算 `c & v`・`a | b`・ほかの関数への呼び)全体の翻訳 `compP` を、今の処理系の規則で定める。

  * `an`: 式の値の範囲(処理系の `vrange`)と、`!_` になりうるか(`maybe`)。
  * `kd`: 項の種類。最小値にも `!_` にもなりうる項だけを、値の語と印の対で受ける(`imay`)。
  * 選ぶ演算: 読まない側は計算しない。関数・行の答えに直に置いた物は、処理系が別の並びで出す(`SirZPC` の `tB`)。
  * 冷たい道(溢れ・最小値)は、模型では `b.vs` の 1 歩 `H.cold` で進む。実際に関数の後ろに置かれる列は `coldCode` で、
    それが 1 歩と同じ所に着くことを `cold_ok` で示す。
  * 共通部分式(`sh`・`rf`): 初めに求めた所で枠に預け、後の所で読む。読む前に必ず置いてあることは、命令の並びの検査 `chkD` で示す(`WP.lift`)。
  * 呼び(`callP`・`compA`): 呼び先の性質は表 `Att`(処理系が決めた物)、意味と実行は `Env` で受け取り、呼び先が約束どおりに答えること(`EnvOk`)を前提に、
    呼ぶ側の正しさを示す。約束がどの関数でも成り立つこと(関数の表と再帰)は、まだ示していない。
実際の `sign_asm.py` の出力(`--no-peephole --no-opt --no-range`)との照合は `test_sirzpe_lean.py`、呼びを含む物は `test_sirzpk_lean.py`。
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SirZP
open SirZT

/-- 式。`SirZT.E` に、選ぶ演算(`c & v`・`a | b`)を足した自前の型 -/
inductive E
  | lit (n : Int)
  | var (k : Nat)
  | op (o : AOp) (l r : E)
  | neg (e : E)
  | cmp (c : CmpOp) (l r : E)          -- 比べの値
  | neV (l r : E)                      -- `l != r` の値: 片方だけ `!_` なら有る方、違う 2 つなら左
  | ch3 (c1 c2 : CmpOp) (a b e : E)    -- 連ねた比べ `a c1 b c2 e` の値: 成り立てば b
  | sel (c v : E)                      -- `c & v`: c が `!_` なら `!_`、値なら v
  | alt (a b : E)                      -- `a | b`: a が値なら a、`!_` なら b
  | anil                               -- 実引数の鎖の終わり(`callN` の中だけで使う)
  | acons (a rest : E)                 -- 実引数の鎖(`callN` の中だけで使う)
  | callN (f : Nat) (args : E)         -- 呼び(引数 n 個。`args` は `acons`/`anil` の鎖)
  | sh (k : Nat) (q : Bool) (e : E)    -- 共通部分式: e を求めて、預け場所 k にも置く。`q` は、印も隣に預けるか
  | rf (k : Nat) (q : Bool) (e : E)    -- 共通部分式: 預け場所 k から e の値を読む(意味は e と同じ)
  deriving DecidableEq

/-- 共通部分式の印を全部外した式(預け場所の添え書きに使う。同じ式かを、印の付き方に依らずに見る) -/
def bareE : E → E
  | .lit n => .lit n
  | .var k => .var k
  | .op o l r => .op o (bareE l) (bareE r)
  | .neg e => .neg (bareE e)
  | .sh _ _ e | .rf _ _ e => bareE e
  | e => e

/-! ## 呼び先の性質

呼びの翻訳は、呼び先について処理系が決めた性質で変わる。ここでは表として受け取り、正しさ(`EnvOk`)は前提に置く。 -/

class Att where
  pr : Nat → Bool                          -- 答えを値の語と印の対で返す(`iflagfns`)
  rm : Nat → Bool                          -- 答えが `!_` になりうる(`ret_maybe`)
  w1 : Nat → Bool                          -- 答えを 1 語の値で返す。印のビット列は最小値(`_w1ret`)
  rg : Nat → Option (Int × Int)            -- 答えの範囲(`vfret`。値が無ければ none)
  sf : Nat → Nat → Bool                    -- 最小値を 1 語の値として渡してよい口(`w1safe`)
  slf : Nat                                -- 今の関数
  me : Bool                                -- 今の関数が、答えを対で返すか

/-! ## 式の解析 -/

/-- 字面(符号つきを含む)なら、その数 -/
def cint : E → Option Int
  | .lit n => some n
  | .neg (.lit n) => some (-n)
  | _ => none

def cl (lo hi : Int) : Option (Int × Int) := if lo ≤ M ∧ MINI ≤ hi ∧ lo ≤ hi then some (max lo MINI, min hi M) else none
def un : Option (Int × Int) → Option (Int × Int) → Option (Int × Int)
  | none, b => b
  | a, none => a
  | some a, some b => some (min a.1 b.1, max a.2 b.2)

def mn4 (f : Int → Int → Int) (a b : Int × Int) : Int := min (min (f a.1 b.1) (f a.1 b.2)) (min (f a.2 b.1) (f a.2 b.2))
def mx4 (f : Int → Int → Int) (a b : Int × Int) : Int := max (max (f a.1 b.1) (f a.1 b.2)) (max (f a.2 b.1) (f a.2 b.2))

/-- 両方が値の時の答えの範囲(処理系の `vr_arith`。`--no-range` の時の商の広い見積もり) -/
def vrA (o : AOp) (a b : Int × Int) : Option (Int × Int) :=
  match o with
  | .add => cl (a.1 + b.1) (a.2 + b.2)
  | .sub => cl (a.1 - b.2) (a.2 - b.1)
  | .mul => cl (mn4 (· * ·) a b) (mx4 (· * ·) a b)
  | .div =>
      if b.1 = 0 ∧ b.2 = 0 then none else
        let m : Int := max a.1.natAbs a.2.natAbs
        some (if a.1 = MINI ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 then MINI else -(min m M), min m M)
  | .mod =>
      if b.1 = 0 ∧ b.2 = 0 then none else
        let bm : Int := (max b.1.natAbs b.2.natAbs : Nat) - 1
        some (if 0 ≤ a.1 then 0 else max a.1 (-bm), if a.2 ≤ 0 then 0 else min a.2 bm)

def nominR : Option (Int × Int) → Bool
  | none => true
  | some r => decide (MINI < r.1)

def fit (lo hi : Int) : Option (Int × Int) := if MINI ≤ lo ∧ hi ≤ M then some (lo, hi) else none
/-- 同じ名前の 2 乗か(処理系の `range_of` は、2 乗を負にならないと見る) -/
def sqV : E → E → Bool
  | .var j, .var k => j = k
  | _, _ => false
def mulLo (sq : Bool) (a b : Int × Int) : Int :=
  if sq then (if a.1 ≤ 0 ∧ 0 ≤ a.2 then 0 else min (a.1 * a.1) (a.2 * a.2)) else mn4 (· * ·) a b

def rngNeg : Option (Int × Int) → Option (Int × Int)
  | some r => if MINI < r.1 then some (-r.2, -r.1) else none
  | none => none
/-- 演算の、溢れないと分かる範囲。`sq` は同じ名前の 2 乗か -/
def rngOp (o : AOp) (sq : Bool) (x y : Option (Int × Int)) : Option (Int × Int) :=
  match x, y with
  | some a, some b => match o with
    | .add => fit (a.1 + b.1) (a.2 + b.2)
    | .sub => fit (a.1 - b.2) (a.2 - b.1)
    | .mul => fit (mulLo sq a b) (mx4 (· * ·) a b)
    | .div => if b.1 ≤ 0 ∧ 0 ≤ b.2 then none else if a.1 ≤ MINI ∧ b.1 ≤ -1 ∧ -1 ≤ b.2 then none else
        let lo := mn4 Int.tdiv a b; let hi := mx4 Int.tdiv a b
        if a.1 < 0 ∧ 0 < a.2 then fit (min lo 0) (max hi 0) else fit lo hi
    | .mod => if b.1 ≤ 0 ∧ 0 ≤ b.2 then none else
        let m : Int := (max b.1.natAbs b.2.natAbs : Nat) - 1
        some (if a.1 < 0 then max (-m) a.1 else 0, if 0 < a.2 then min m a.2 else 0)
  | _, _ => none
/-- `a | b` の範囲: a が必ず値(`m = false`)なら a だけ -/
def altR (m : Bool) (a b : Option (Int × Int)) : Option (Int × Int) := if m then un a b else a
/-- 呼び・選ぶ演算の範囲: 必ず値で、値域全部より絞れている時だけ -/
def rngCall : Bool → Option (Int × Int) → Option (Int × Int)
  | false, some r => if r = (MINI, M) ∨ r.2 < r.1 then none else some r
  | _, _ => none

mutual
/-- 溢れないと分かる範囲(処理系の `range_of`。名前は、枝の条件で絞った範囲 `Γ` があればそれ)。答えがあれば、その式は必ず値 -/
def rng [Att] (Γ : Ctx) : E → Option (Int × Int)
  | .lit n => some (n, n)
  | .var k => Γ k
  | .neg a => rngNeg (rng Γ a)
  | .op o l r => rngOp o (sqV l r) (rng Γ l) (rng Γ r)
  | .callN f as => rngCall (Att.rm f || (an Γ as).2) (Att.rg f)
  | .sh _ _ e | .rf _ _ e => rng Γ e
  | .sel c v => rngCall ((an Γ c).2 || (an Γ v).2) (an Γ v).1
  | .alt a b => rngCall ((an Γ a).2 && (an Γ b).2) (altR (an Γ a).2 (an Γ a).1 (an Γ b).1)
  | _ => none

/-- 値の範囲と、`!_` になりうるか。実引数の鎖(`acons`・`anil`)では、どれかが `!_` になりうるか -/
def an [Att] (Γ : Ctx) : E → Option (Int × Int) × Bool
  | .lit n => (some (n, n), false)
  | .var k => (some ((Γ k).getD (MINI, M)), false)
  | .neg a =>
      let (r, m) := an Γ a
      ((match r with | none => none | some r => if r.2 = MINI then none else some (-r.2, -(max r.1 (-M)))),
        m || (!(match a with | .lit _ => true | _ => false) && !nominR r))
  | .op o l r =>
      let (rl, ml) := an Γ l
      let (rr, mr) := an Γ r
      let c := cint r
      let g := (rngOp o (sqV l r) (rng Γ l) (rng Γ r)).isSome
      let v := match rl, rr with
        | none, b => b
        | a, none => a
        | some a, some b => (fun v => if ml then un v rr else v) ((fun v => if mr then un v rl else v) (vrA o a b))
      (v, match o with
        | .add | .sub | .mul => !g || (ml && mr)
        | .div => !g && ((ml && mr) || !(c.isSome && c != some 0) || !(c.isSome && c != some (-1)))
        | .mod => !g && ((ml && mr) || !(c.isSome && c != some 0)))
  | .callN f as => (Att.rg f, Att.rm f || (an Γ as).2)
  | .sh _ _ e | .rf _ _ e => an Γ e
  | .cmp _ l _ => ((an Γ l).1, true)
  | .neV l r => (un (an Γ l).1 (an Γ r).1, true)
  | .ch3 _ _ a b e => (un (un (an Γ a).1 (an Γ b).1) (an Γ e).1, true)
  | .sel c v => ((an Γ v).1, (an Γ c).2 || (an Γ v).2)
  | .alt a b => (altR (an Γ a).2 (an Γ a).1 (an Γ b).1, (an Γ a).2 && (an Γ b).2)
  | .acons a r => (none, (an Γ a).2 || (an Γ r).2)
  | .anil => (none, false)
end

def mu [Att] (Γ : Ctx) (e : E) : Bool := (an Γ e).2
def nomin [Att] (Γ : Ctx) (e : E) : Bool := nominR (an Γ e).1
/-- 最小値にも `!_` にもなりうる項(対で受ける) -/
def imay [Att] (Γ : Ctx) : E → Bool
  | .op o l r => !nomin Γ (.op o l r) && mu Γ (.op o l r)
  | .callN f as => !nomin Γ (.callN f as) && (Att.pr f || (Att.w1 f && f != Att.slf && mu Γ (.callN f as)))
  | .cmp c l r => !nomin Γ (.cmp c l r)
  | .neV l r => !nomin Γ (.neV l r)
  | .ch3 c1 c2 a b e => !nomin Γ (.ch3 c1 c2 a b e)
  | .sel c v => !nomin Γ v && (imay Γ v || (mu Γ (.sel c v) && !mu Γ v))
  | .alt a b => !nomin Γ (.alt a b) && (imay Γ a || (mu Γ a && imay Γ b))
  | .sh _ q _ | .rf _ q _ => q                         -- 印のスロットがあるか(処理系の `cse_f`。預け場所を取る時に 1 度だけ決まる)
  | _ => false

def kd [Att] (Γ : Ctx) (e : E) : K := if imay Γ e then .pair else if mu Γ e then .may else if nomin Γ e then .val else .w1

/-! ## 冷たい道 -/

/-- 見張りの形(処理系の `min_guard_cold` の場合分け) -/
inductive G
  | none                       -- 見張り無し(字面の符号から、最小値には着かない)
  | dbl                        -- 片方が字面の和・差: 答えが最小値かだけを見る
  | mulLit                     -- 片方が字面の積: 上の語も見る
  | exact                      -- `× 1`: 答えだけを見る
  | gen (o : AOp) (lw rw : Bool)
  deriving DecidableEq

def isK (k : K) : Bool := k = .w1 || k = .pair
def guardOf (o : AOp) (lc rc : Option Int) (lw rw : Bool) : G :=
  let r0 := rc = some 0; let l0 := lc = some 0
  let ge (c : Option Int) : Bool := match c with | some c => decide (0 ≤ c) | _ => false
  let le (c : Option Int) : Bool := match c with | some c => decide (c ≤ 0) | _ => false
  let u1 (c : Option Int) : Bool := c = some 1 || c = some 0 || c = some (-1)
  match o with
  | .add => if ge rc || ge lc then (if (r0 && lw) || (l0 && rw) then .dbl else .none)
            else if rc.isSome || lc.isSome then .dbl else .gen .add lw rw
  | .sub => if le rc then (if r0 && lw then .dbl else .none)
            else if ge lc then .none
            else if rc.isSome || lc.isSome then .dbl else .gen .sub lw rw
  | _ => if u1 rc || u1 lc then (if (rc = some 1 && lw) || (lc = some 1 && rw) then .exact else .none)
         else if rc.isSome || lc.isSome then .mulLit else .gen .mul lw rw

def ovfTail (aw : Bool) : List J := [.i .adrpI, .mov1 13, .i .strF] ++ (if aw then [.mov0 17] else []) ++ [.i (.movz 0), .done]
/-- 「最小値に着いた」の行き先まで: `cbz x12`。`aw`(受ける所が印を読む)なら下の塊へ、そうでなければ罠 7 -/
def cbzMin (aw : Bool) : J := if aw then .cbz 12 7 else .cbzT 12
def dblT (aw : Bool) : List J := [.addR 12 9 9, cbzMin aw]
def exactT (o : AOp) (aw : Bool) : List J := [.i (.movz 13), .subR 12 (match o with | .mul => 11 | _ => 9) 13, cbzMin aw]
def guardCode : G → Bool → List J
  | .none, _ => []
  | .dbl, aw => dblT aw
  | .exact, aw => exactT .mul aw
  | .mulLit, aw => [.i (.smulh 12 9 10), .addI1 12 12, .cbnz 12 4] ++ exactT .mul aw
  | .gen .add lw rw, aw =>
      let t := if lw || rw then exactT .add aw else dblT aw
      let rx : List J := if rw then [] else [.addR 12 10 10, .cbz 12 (t.length + 1)]
      (if lw then [.tbnz 10 3, .cbnz 10 (rx.length + t.length + 2), .i (.b (rx.length + 1))] else [.tbz 10 (rx.length + t.length + 1)]) ++ rx ++ t
  | .gen .sub lw _, aw => (if lw then [.tbnz 10 3] else [.tbnz 10 4, .cbz 10 3]) ++ dblT aw
  | .gen _ lw rw, aw =>
      let a : List J := if rw then [] else [.subI1 12 9, .cbz 12 (if lw then 4 else 6)]
      let b : List J := if lw then [] else [.subI1 12 10, .cbz 12 4]
      [.i (.smulh 12 9 10), .addI1 12 12, .cbnz 12 (a.length + b.length + 4)] ++ a ++ b ++ exactT .mul aw
def coldCode (g : G) (aw : Bool) : Array J :=
  (guardCode g aw ++ ovfTail aw ++ (if aw then [J.mov1 17, J.i (.movz 0), J.done] else [])).toArray

/-! ## 命令列 -/

inductive H
  | j (x : J)
  | trapEq                                            -- b.eq .Ltrap_intmin
  | cold (o : AOp) (g : G) (aw : Bool)                -- b.vs 冷たい道(次の 1 命令を飛ばした所へ戻る)
  | trapNz (r : Nat)                                  -- cbnz xr, .Ltrap_intmin
  | call (f : Nat)                                    -- bl f
  | tail (f n : Nat)                                  -- フレームを戻して b f(末尾の呼び)。n は、この後ろに残る命令の数(関数の終わりまで。命令には無い、模型の添え書き)
  | stC (k : Nat) (q : Bool) (e : E)                  -- 共通部分式の預けの終わり: `q` なら印 x17 を、でなければ値 x0 を、預け場所 k へ置く。e は、何の値かの添え書き(命令には無い)
  | ldC (k : Nat) (q : Bool) (e : E)                  -- ldr x0, 預け場所 k の値。e は同じ
  | loop (n : Nat)                                    -- b 本体の頭(自分への末尾の呼び。仮引数の枠は書き換え済み)。n は同じ

abbrev h (x : I) : H := .j (.i x)

/-- 共通部分式の預け場所 k の番地(値。印はその隣)。模型では、一時の枠(`base` から上)とぶつからない遠くの番地に置く。
実際の枠では、仮引数と一時の枠の間にある(`base` は、仮引数と預け場所の数の和)。番地の付け替えだけの違い -/
def CB : Nat := 1000
def cv (k : Nat) : Nat := CB + 2 * k
/-- 印を頼まずに置いた値に、求めに応じて付ける印 -/
def cseM (aw : Bool) (m : J) : List H := if aw then [.j m] else []

/-- 片方の項が `!_` で、残った項(種類 `k`、印は `f`)が答えになる時の印の始末(処理系の `pass_flag`) -/
def passF (aw : Bool) (k : K) (left : Bool) : List H :=
  if aw then (match k with | .pair => (if left then [h (.mov 17 16)] else []) | .w1 => [.j (.mov1 17)] | _ => [.j (.mov0 17)])
  else (match k with
    | .pair => [.j (.cbz (if left then 16 else 17) 4), h (.movz 13), h (.cmpR 0 13), .trapEq]
    | .w1 => [h (.movz 13), h (.cmpR 0 13), .trapEq]
    | _ => [])
def isU (k : K) : Bool := k = .may || k = .pair

/-- 演算そのもの(両方の項が値の時)。字面で割る時の見分け: `nz` は 0 でない、`nm` は -1 でない、`big` は大きさが 2 以上 -/
def core (o : AOp) (kl : K) (aw nz nm big : Bool) (g : G) : List H :=
  let mz : List H := if aw then [.j (.mov0 17)] else []
  match o with
  | .add => [h (.adds 9 9 10), h (.ccmpVc 9), .cold .add g aw, h (.mov 0 9)]
  | .sub => [h (.subs 9 9 10), h (.ccmpVc 9), .cold .sub g aw, h (.mov 0 9)]
  | .mul => [h (.mul 11 9 10), h (.smulh 12 9 10), h (.cmpAsr 12 11 63), h (.ccmpEq 11), .cold .mul g aw, h (.mov 0 11)]
  | .div =>
      let gd : List H := if isK kl && !big then (if aw then [h (.movz 13), h (.cmpR 0 13), .j (.csetEq 17)] else [h (.movz 13), h (.cmpR 0 13), .trapEq]) else []
      let sp : List H := if isK kl && !(nz && nm) then
        [.j (.cmn1 10), h (.bc .ne 9), h (.movz 13), h (.cmpR 9 13), h (.bc .ne 6), h .adrpI, .j (.mov1 14), .j .strF14, h (.mov 0 13), h (.b (gd.length + 2))] else []
      mz ++ (if nz then [] else [h (.cmpI 10 0), h (.bc .ne 3), h (.movz 0), h (.b (sp.length + gd.length + 2))]) ++ sp ++ [h (.sdiv 0 9 10)] ++ gd
  | .mod => mz ++ (if nz then [] else [h (.cmpI 10 0), h (.bc .ne 3), h (.movz 0), h (.b 3)]) ++ [h (.sdiv 11 9 10), h (.msub 0 11 10 9)]

/-- 項 `src`(印 `fl`)が `!_` なら、残った項 `oth` を答えにして(`p` は印の始末)、尾の終わりへ飛ぶ(この塊の後ろに n 命令) -/
def blk (src oth fl : Nat) (pr : Bool) (p : List H) (n : Nat) : List H :=
  [h (.cmpR src 13), h (.bc .ne ((if pr then 1 else 0) + p.length + 3))] ++ ((if pr then [.j (.cbnz fl (p.length + 3))] else []) ++ ([h (.mov 0 oth)] ++ (p ++ [h (.b (n + 1))])))

/-- 演算の尾(左 x9・印 x16、右 x10・印 x17 から、答えを x0・印 x17 へ。処理系の `bin_tail`)。`ul`・`ur` は、左・右が `!_` になりうるか(対で受けても、`(x + y) | 7` のように必ず値なら、見分けは要らない) -/
def tailP (o : AOp) (kl kr : K) (ul ur : Bool) (aw nz nm big : Bool) (g : G) : List H :=
  let c := core o kl aw nz nm big g
  let R : List H := if ur then blk 10 9 17 (kr = .pair) (passF aw kl true) c.length else []
  let L : List H := if ul then blk 9 10 16 (kl = .pair) (passF aw kr false) (R.length + c.length) else []
  (if ul || ur then [h (.movz 13)] else []) ++ (L ++ (R ++ c))

/-- 符号の尾 -/
def negP (m nm : Bool) : List H :=
  let t : List H := [h (.neg 0 0)] ++ (if nm then [] else [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 4), h .adrpI, .j (.mov1 14), .j .strF14])
  (if m then [h (.movz 13), h (.cmpR 0 13), h (.bc .eq (t.length + 1))] else []) ++ t

/-- 符号の尾(項が、対で受けた比べの値の時): 印 0 の niche は `!_` のまま、印 1(最小値)は、符号を反すと溢れるので `!_` -/
def negQ : List H :=
  [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 6), .j (.cbz 17 12), h .adrpI, .j (.mov1 14), .j .strF14, h (.b 8),
   h (.neg 0 0), h (.movz 13), h (.cmpR 0 13), h (.bc .ne 4), h .adrpI, .j (.mov1 14), .j .strF14]
/-- 符号の項に、印を頼むか(処理系の `mreq`) -/
def mreq [Att] (Γ : Ctx) : E → Bool
  | .cmp c l r => imay Γ (.cmp c l r)
  | .neV l r => imay Γ (.neV l r)
  | .ch3 c1 c2 a b e => imay Γ (.ch3 c1 c2 a b e)
  | .sel c v => imay Γ (.sel c v)
  | .alt a b => imay Γ (.alt a b)
  | _ => false

def loadP (r : Nat) : E → I
  | .lit n => .movi r n
  | .neg (.lit n) => .movi r (-n)
  | .var k => .ldr r k
  | _ => .movi r 0
def simpleP : E → Bool
  | .lit _ | .var _ | .neg (.lit _) => true
  | _ => false
def asOp : AOp → Bool
  | .add | .sub | .mul => true
  | _ => false

/-- 大きさが 2 以上の字面か(そういう数で割った商は、最小値にならない) -/
def bigL : Option Int → Bool
  | some c => decide (2 ≤ c.natAbs)
  | none => false

/-- 評価しても x16 を書かない式か(処理系の `flagfree`): 左の項を対で受ける演算を含まない -/
def ff [Att] (Γ : Ctx) : E → Bool
  | .neg a => ff Γ a
  | .op _ l r => ff Γ l && ff Γ r && !imay Γ l
  | .callN _ _ => false
  | .cmp _ _ _ | .neV _ _ | .ch3 _ _ _ _ _ | .sel _ _ | .alt _ _ | .sh _ _ _ | .rf _ _ _ => false
  | _ => true

/-! ### 呼び -/

/-- 字面の実引数は、呼ぶ直前にレジスタへ直に入れる -/
def litA : E → Bool
  | .lit _ => true
  | _ => false
/-- 後でまとめて `!_` を見る実引数か -/
def lateU [Att] (Γ : Ctx) (f i : Nat) (a : E) : Bool := mu Γ a && !(Att.sf f i && imay Γ a)
def anyL [Att] (Γ : Ctx) (f : Nat) : Nat → E → Bool
  | i, .acons a r => lateU Γ f i a || anyL Γ f (i + 1) r
  | _, _ => false
/-- どれかの実引数で「呼び全体が `!_`」へ飛びうるか -/
def anyU [Att] (Γ : Ctx) (f : Nat) : Nat → E → Bool
  | i, .acons a r => mu Γ a || (Att.sf f i && imay Γ a) || anyU Γ f (i + 1) r
  | _, _ => false
def chkA [Att] (Γ : Ctx) (base f : Nat) : Nat → Nat → Nat → E → List H
  | i, d, n, .acons a r =>
      let R := chkA Γ base f (i + 1) (d + 1) n r
      (if lateU Γ f i a then [h (.ldr 9 (base + d)), h (.cmpR 9 13), h (.bc .eq (R.length + n + 1))] else []) ++ R
  | _, _, _, _ => []
/-- 実引数をレジスタ `x_i` へ -/
def loadA (base : Nat) : Nat → Nat → E → List H
  | i, d, .acons a r => h (match a with | .lit n => .movi i n | _ => .ldr i (base + d)) :: loadA base (i + 1) (d + 1) r
  | _, _, _ => []
/-- 呼んだ後: 答えを、受ける所の読み方に合わせる -/
def postC [Att] (aw : Bool) (f : Nat) (mc : Bool) : List H :=
  if Att.pr f then (if aw then [] else [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 2), .trapNz 17])
  else if Att.w1 f && mc then (if aw && f != Att.slf then [.j (.mov1 17)] else [h (.movz 13), h (.cmpR 0 13), .trapEq])
  else []
/-- 呼び全体が `!_` の時の答え -/
def unitC [Att] (aw : Bool) (f : Nat) (mc : Bool) : List H :=
  [h (.movz 0)] ++ ((if Att.me || aw then [.j (.mov0 17)] else []) ++ (if aw && (Att.pr f || (Att.w1 f && f != Att.slf && mc)) then [.j (.mov0 17)] else []))
/-- 実引数を求めた後の並びの、「呼び全体が `!_`」の所までの数 -/
def finC [Att] (Γ : Ctx) (aw : Bool) (f : Nat) (as : E) : List H :=
  let mc := Att.rm f || mu Γ as
  [.call f] ++ (postC aw f mc ++ (if anyU Γ f 0 as then [h (.b ((unitC aw f mc).length + 1))] ++ unitC aw f mc else []))
def preC [Att] (Γ : Ctx) (base : Nat) (aw : Bool) (d f : Nat) (as : E) : List H :=
  let L := loadA base 0 d as
  (if anyL Γ f 0 as then [h (.movz 13)] else []) ++ (chkA Γ base f 0 d (L.length + ((postC aw f (Att.rm f || mu Γ as)).length + 2)) as ++ L)
def callN1 [Att] (Γ : Ctx) (base : Nat) (aw : Bool) (d f : Nat) (as : E) : Nat := (preC Γ base aw d f as).length + ((postC aw f (Att.rm f || mu Γ as)).length + 2)
/-- 呼びの全体: 実引数を求める並び `A`・`!_` の見張り・レジスタへ・`bl`・答えの始末 -/
def callP [Att] (Γ : Ctx) (base : Nat) (aw : Bool) (d f : Nat) (as : E) (A : List H) : List H := A ++ (preC Γ base aw d f as ++ finC Γ aw f as)

/-! ### 比べの部品(条件の比べと、比べの値で使う)。`q` は、項に印を頼んだか -/

/-- 成り立たない時の条件 -/
def invC : CmpOp → Cond
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne
def stG (base d : Nat) (q : Bool) : List H := [h (.str 0 (base + d))] ++ (if q then [h (.str 17 (base + d + 1))] else [])
def opdM (q : Bool) (e : E) : Nat := if simpleP e then 0 else if q then 2 else 1
def opdL (base d reg : Nat) (e : E) : I := if simpleP e then loadP reg e else .ldr reg (base + d)
/-- 項が `!_` なら外れへ(この塊の後ろの n 命令を飛ばす) -/
def unitG [Att] (Γ : Ctx) (base d reg n : Nat) (q : Bool) (e : E) : List H :=
  if mu Γ e then
    (if q then [h (.cmpR reg 13), h (.bc .ne 3), h (.ldr 16 (base + d + 1)), .j (.cbz 16 (n + 1))] else [h (.cmpR reg 13), h (.bc .eq (n + 1))])
  else []
/-- 置いてある 2 つの項の比べ: `l` は枠の `dl`、`r` は `dr`。どちらかが `!_` か、成り立たなければ外れへ -/
def pairG [Att] (Γ : Ctx) (base dl dr n : Nat) (ql qr : Bool) (c : CmpOp) (l r : E) : List H :=
  let ur := unitG Γ base dr 10 (n + 2) qr r
  [h (opdL base dl 9 l), h (opdL base dr 10 r)] ++
    ((if mu Γ l || mu Γ r then [h (.movz 13)] else []) ++ (unitG Γ base dl 9 (ur.length + (n + 2)) ql l ++ (ur ++ [h (.cmpR 9 10), h (.bc (invC c) (n + 1))])))
/-- 比べの値の、項を預けた後: 成り立てば左の項、外れれば `!_`。右の項は外へ出ないので、対で受けうるなら、いつも印を頼む。印を読まない所(`aw` でない)では、左の項(必ず値の 1 語)の最小値は `!_` と見分けられないので止まる -/
def valCmp [Att] (Γ : Ctx) (base d dr : Nat) (aw ql qr : Bool) (c : CmpOp) (l r : E) : List H :=
  let U : List H := [h (.movz 0)] ++ (if aw then [.j (.mov0 17)] else [])
  let V : List H := [h (opdL base d 0 l)] ++ ((if aw then [.j (.mov1 17)] else if !mu Γ l && !nomin Γ l then [h (.movz 13), h (.cmpR 0 13), .trapEq] else []) ++ [h (.b (U.length + 1))])
  pairG Γ base d dr V.length ql qr c l r ++ (V ++ U)

/-- 項が値なら、この塊の後ろの n 命令を飛ばす -/
def presG (base d reg n : Nat) (q : Bool) : List H :=
  if q then [h (.cmpR reg 13), h (.bc .ne (n + 3)), h (.ldr 16 (base + d + 1)), .j (.cbnz 16 (n + 1))] else [h (.cmpR reg 13), h (.bc .ne (n + 1))]
/-- 置いてある 2 つの項の `!=`: 片方だけ `!_` なら成り立ち、両方 `!_` なら外れ -/
def nePG [Att] (Γ : Ctx) (base dl dr n : Nat) (ql qr : Bool) (l r : E) : List H :=
  let uo := unitG Γ base dr 10 2 qr r
  let uf := unitG Γ base dr 10 (1 + (uo.length + (2 + n))) qr r
  let lk := uf.length + 1
  [h (opdL base dl 9 l), h (opdL base dr 10 r)] ++ ((if mu Γ l || mu Γ r then [h (.movz 13)] else []) ++
    ((if mu Γ l then presG base dl 9 lk ql ++ (uf ++ [h (.b (uo.length + 3))]) else []) ++
      (uo ++ [h (.cmpR 9 10), h (.bc .eq (n + 1))])))
/-- `l != r` の値の、項を預けた後: 有る方(両方有れば左)、外れれば `!_`。`x10` には右の項が残っている -/
def valNe [Att] (Γ : Ctx) (base d dr : Nat) (aw ql qr : Bool) (l r : E) : List H :=
  let U : List H := [h (.movz 0)] ++ (if aw then [.j (.mov0 17)] else [])
  let P : List H := if mu Γ l then (if ql then [h (.cmpR 0 13), h (.bc .ne 4), h (.ldr 16 (base + d + 1)), .j (.cbnz 16 2), h (.mov 0 10)] else [h (.cmpR 0 13), h (.csel 0 10 0 .eq)]) else []
  let G : List H := if aw then [.j (.mov1 17)] else if (!mu Γ l && !nomin Γ l) || (!mu Γ r && !nomin Γ r) then [h (.movz 13), h (.cmpR 0 13), .trapEq] else []
  let V : List H := [h (opdL base d 0 l)] ++ (P ++ (G ++ [h (.b (U.length + 1))]))
  nePG Γ base d dr V.length ql qr l r ++ (V ++ U)

/-! ### 選ぶ演算(`c & v`・`a | b`)の部品 -/

/-- 印を頼まずに出した値 `e` に、後から付ける印: 必ず値で最小値に着きうる 1 語なら 1(処理系の `fset_from`) -/
def markE [Att] (Γ : Ctx) (e : E) : J := if !mu Γ e && !nomin Γ e then .mov1 17 else .mov0 17
/-- 選ばれた値 `e` を置いた後: 印を読む所(`aw`)では印を合わせる。読まない所では、全体が `!_` になりうる(`g`)なら、必ず値の 1 語の最小値で止まる(`merge_guard`) -/
def tailV [Att] (Γ : Ctx) (aw g : Bool) (e : E) : List H :=
  if aw then (if imay Γ e then [] else [.j (markE Γ e)]) else if g && !mu Γ e && !nomin Γ e then [h (.movz 13), h (.cmpR 0 13), .trapEq] else []
/-- `c & v` の、c を見る所。`q` は c に印を頼んだか。c が `!_` なら、後ろの n 命令(v)を飛ばす -/
def selT (q aw : Bool) (n : Nat) : List H :=
  [h (.movz 13), h (.cmpR 0 13), h (.bc .ne ((if q then 1 else 0) + (if aw then 1 else 0) + 2))] ++ ((if q then [.j (.cbnz 17 ((if aw then 1 else 0) + 2))] else []) ++
    ((if aw then [.j (.mov0 17)] else []) ++ [h (.b (n + 1))]))
/-- `a | b` の、a を見る所。a が値なら、後ろの n 命令(b)を飛ばす -/
def altT (q : Bool) (n : Nat) : List H :=
  [h (.movz 13), h (.cmpR 0 13), h (.bc .ne ((if q then 1 else 0) + n + 1))] ++ (if q then [.j (.cbnz 17 (n + 1))] else [])

mutual
/-- 式の翻訳。`aw` は、受ける所が印を読むか(読むなら最小値を印 1 の対で出し、読まないなら最小値で罠 7 に止まる)。`d` は途中の値の枠の深さ -/
def compP [Att] (Γ : Ctx) (base : Nat) : Bool → Nat → E → List H
  | _, _, .lit n => [h (.movi 0 n)]
  | _, _, .var k => [h (.ldr 0 k)]
  | _, _, .neg (.lit n) => [h (.movi 0 (-n))]
  | _, d, .neg a => compP Γ base (mreq Γ a) d a ++ (if mreq Γ a && mu Γ a then negQ else negP (mu Γ a) (nomin Γ a))
  | aw, d, .op o l r =>
      let lf := imay Γ l; let rf := imay Γ r; let c := cint r; let keep := !rf && ff Γ r
      let t := tailP o (kd Γ l) (kd Γ r) (mu Γ l) (mu Γ r) aw (c.isSome && c != some 0) (c.isSome && c != some (-1)) (bigL c)
        (guardOf o (cint l) c (isK (kd Γ l)) (isK (kd Γ r)))
      if simpleP r && !lf && (!aw || asOp o) then compP Γ base false d l ++ [h (.mov 9 0), h (loadP 10 r)] ++ t
      else compP Γ base lf d l ++ [h (.str 0 (base + d))] ++ (if lf then (if keep then [h (.mov 16 17)] else [h (.str 17 (base + d + 1))]) else [])
        ++ compP Γ base rf (if lf && !keep then d + 2 else d + 1) r ++ [h (.mov 10 0), h (.ldr 9 (base + d))]
        ++ (if lf && !keep then [h (.ldr 16 (base + d + 1))] else []) ++ t
  | aw, d, .callN f as => callP Γ base aw d f as (compA Γ base f 0 d (callN1 Γ base aw d f as) as)
  | aw, d, .cmp c l r =>
      let ql := aw && imay Γ l; let qr := imay Γ r; let dr := d + opdM ql l
      (if simpleP l then [] else compP Γ base ql d l ++ stG base d ql) ++ ((if simpleP r then [] else compP Γ base qr dr r ++ stG base dr qr) ++ valCmp Γ base d dr aw ql qr c l r)
  | aw, d, .neV l r =>
      let ql := aw && imay Γ l; let qr := aw && imay Γ r; let dr := d + opdM ql l
      (if simpleP l then [] else compP Γ base ql d l ++ stG base d ql) ++ ((if simpleP r then [] else compP Γ base qr dr r ++ stG base dr qr) ++ valNe Γ base d dr aw ql qr l r)
  | aw, d, .ch3 c1 c2 a b e =>
      let qa := imay Γ a; let qb := aw && imay Γ b; let qe := imay Γ e; let d1 := d + opdM qa a; let d2 := d1 + opdM qb b
      let X : List H := if simpleP e then [] else compP Γ base qe d2 e ++ stG base d2 qe
      let Y := valCmp Γ base d1 d2 aw qb qe c2 b e
      (if simpleP a then [] else compP Γ base qa d a ++ stG base d qa) ++ ((if simpleP b then [] else compP Γ base qb d1 b ++ stG base d1 qb) ++
        (pairG Γ base d d1 (X.length + (Y.length - (if aw then 2 else 1))) qa qb c1 a b ++ (X ++ Y)))
  | aw, d, .sel c v =>
      let V := compP Γ base (aw && imay Γ v) d v ++ tailV Γ aw (mu Γ c) v
      compP Γ base (imay Γ c) d c ++ ((if mu Γ c then selT (imay Γ c) aw V.length else []) ++ V)
  | aw, d, .alt a b =>
      let B := compP Γ base (aw && imay Γ b) d b ++ tailV Γ aw false b
      compP Γ base (aw && imay Γ a) d a ++ (if mu Γ a then altT (aw && imay Γ a) B.length ++ B else tailV Γ aw false a)
  | aw, d, .sh k q e =>
      if CB < base + d then compP Γ base aw d e else            -- 一時の枠が預け場所に届く深さ(起こらない)では、預けない
      compP Γ base q d e ++ (if q then [h (.str 0 (cv k)), .stC k true (bareE e)] ++ (if aw then [] else [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 2), .trapNz 17])
        else [.stC k false (bareE e)] ++ cseM aw (markE Γ e))
  | aw, _, .rf k q e =>
      if q then [.ldC k true (bareE e)] ++ (if aw then [h (.ldr 17 (cv k + 1))] else [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 3), h (.ldr 14 (cv k + 1)), .trapNz 14])
      else [.ldC k false (bareE e)] ++ cseM aw (markE Γ e)
  | _, _, _ => []

/-- 実引数の翻訳: 左から順に求めて枠に置く。最小値を渡してよい口の、対で受ける項は、`!_` ならその場で「呼び全体が `!_`」(この並びの後ろの n 命令の先)へ -/
def compA [Att] (Γ : Ctx) (base f : Nat) : Nat → Nat → Nat → E → List H
  | i, d, n, .acons a r =>
      let R := compA Γ base f (i + 1) (d + 1) n r
      (if litA a then [] else
        compP Γ base (Att.sf f i && imay Γ a) d a ++ ([h (.str 0 (base + d))] ++
          (if Att.sf f i && imay Γ a then [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 2), .j (.cbz 17 (R.length + n + 1))] else []))) ++ R
  | _, _, _, _ => []
end

/-- 比べの項: 名前・字面でなければ求めて、枠に預ける(印を頼んだ項は、印も隣へ) -/
def opdG [Att] (Γ : Ctx) (base d : Nat) (q : Bool) (e : E) : List H := if simpleP e then [] else compP Γ base q d e ++ stG base d q

/-- 関数の答えとしての式: 対で返すか、最小値を持ちうる 1 語の値(印 1 を添える)なら印を読む -/
def rootAw [Att] (Γ : Ctx) (e : E) : Bool := imay Γ e || (!mu Γ e && !nomin Γ e)
def rootP [Att] (Γ : Ctx) (base : Nat) (e : E) : List H :=
  compP Γ base (rootAw Γ e) 0 e ++ (match e with | .var _ => [.j (.mov1 17)] | _ => [])



/-! ## 機械: 前へだけ飛ぶ命令の並び

飛び先はどれも前向きなので、命令の並びの上の再帰で、燃料なしに実行を定める。1 命令の意味は `SirZP.stepJ` のまま。
`actJ` は「次に飛ばす命令の数と、次の状態」。`none` は罠 7。 -/

/-- 呼び先の意味と、呼びの実行。`K f s` は、実引数を `x0`・`x1`… に置いた状態から呼んで戻った状態(罠で止まれば none) -/
class Env where
  Φ : Nat → List Int → Option Int          -- 答え
  Dom : Nat → List Int → Prop              -- 約束の成り立つ実引数(止まる・範囲の中、など)
  Bad : Nat → List Int → Prop              -- 呼び先の中で、罠で止まりうる実引数
  K : Nat → St → Option St
  L : St → Option St                       -- 今の関数の本体の頭へ、今の枠のまま戻って、関数の終わりまで走った状態
  LD : List Int → Prop := fun _ => False   -- 今の関数の、約束の成り立つ実引数(輪の約束)

section Calls
variable [Att] [Env]

/-! ### 式の意味 -/

/-- 符号の意味: 最小値の符号を変えると値域の外(`!_`) -/
def negD : Option Int → Option Int
  | none => none
  | some z => clampD (-z)

/-- 比べが成り立つか(どちらかが `!_` なら外れ) -/
def trC (c : CmpOp) : Option Int → Option Int → Bool
  | some a, some b => c.holds a b
  | _, _ => false

/-- `!=`: 片方だけ `!_` なら成り立つ。両方 `!_` なら外れ -/
def trN : Option Int → Option Int → Bool
  | some a, some b => decide (a ≠ b)
  | none, none => false
  | _, _ => true

mutual
/-- 式の意味(値域 `[-2^63, M]`。`!_` は算術の単位元)。名前の値は、枠の語をそのまま読んだ数(どのビット列も値)。呼びは、`!_` の実引数があれば呼び全体が `!_` -/
def semE (m : Nat → W) : E → Option Int
  | .lit n => some n
  | .var k => some (m k).toInt
  | .neg a => negD (semE m a)
  | .op o l r => arithD o (semE m l) (semE m r)
  | .callN f as => match semA m as with | some vs => Env.Φ f vs | none => none
  | .cmp c l r => if trC c (semE m l) (semE m r) then semE m l else none
  | .neV l r => if trN (semE m l) (semE m r) then (if (semE m l).isSome then semE m l else semE m r) else none
  | .ch3 c1 c2 a b e => if trC c1 (semE m a) (semE m b) && trC c2 (semE m b) (semE m e) then semE m b else none
  | .sel c v => if (semE m c).isSome then semE m v else none
  | .alt a b => if (semE m a).isSome then semE m a else semE m b
  | .sh _ _ e | .rf _ _ e => semE m e
  | _ => none
/-- 実引数の並び: 全部が値なら、その並び -/
def semA (m : Nat → W) : E → Option (List Int)
  | .acons a r => match semE m a, semA m r with | some x, some xs => some (x :: xs) | _, _ => none
  | .anil => some []
  | _ => none
end

/-- 答えの読み: 受ける所が印を読むなら対の読み、読まないなら 1 語の読み(`NICHE` は `!_`。最小値はそこへ出ない) -/
def RP (aw : Bool) (v : Option Int) (x f : W) : Prop := if aw then decodeP x f = v else decode x = v

omit [Att] in
theorem bareE_sem (m : Nat → W) (e : E) : semE m (bareE e) = semE m e := by
  induction e with
  | op o l r ihl ihr => simp only [bareE, semE, ihl, ihr]
  | neg a ih => simp only [bareE, semE, ih]
  | sh k q e ih => simp only [bareE, semE, ih]
  | rf k q e ih => simp only [bareE, semE, ih]
  | _ => rfl

/-- 共通部分式の預け場所 k に、e の値が(`q` なら対の読みで、でなければ 1 語の読みで)入っている -/
def CellOk (k : Nat) (q : Bool) (e : E) (s : St) : Prop := RP q (semE s.m e) (s.m (cv k)) (s.m (cv k + 1))
/-- 預けの終わりの 1 命令 -/
def putC (k : Nat) (q : Bool) (s : St) : St := { s with m := fun i => if i = (if q then cv k + 1 else cv k) then s.r (if q then 17 else 0) else s.m i }

/-! ### 1 命令の意味 -/


def actJ (j : J) (s : St) : Option (Nat × St) :=
  match j with
  | .i (.b t) => some (t - 1, s)
  | .i (.bc c t) => some (if c.holds s then t - 1 else 0, s)
  | .tbnz a t => some (if (s.r a).msb then t - 1 else 0, s)
  | .tbz a t => some (if (s.r a).msb then 0 else t - 1, s)
  | .cbz a t => some (if s.r a = 0 then t - 1 else 0, s)
  | .cbnz a t => some (if s.r a = 0 then 0 else t - 1, s)
  | .cbzT a => if s.r a = 0 then none else some (0, s)
  | j => some (0, stepJ j s)

/-- 冷たい道の実行: `done`(合流点へ戻る)で終わる -/
def exC : List J → Nat → St → Option St
  | [], _, s => some s
  | _ :: c, k + 1, s => exC c k s
  | .done :: _, 0, s => some s
  | j :: c, 0, s => match actJ j s with | none => none | some (k, t) => exC c k t

/-- `b.vs 冷たい道` は、V が立っていれば冷たい道の列を実行し、次の 1 命令(`mov x0, …`)を飛ばした所へ戻る -/
def actH (i : H) (s : St) : Option (Nat × St) :=
  match i with
  | .j x => actJ x s
  | .trapEq => if s.z then none else some (0, s)
  | .trapNz r => if s.r r = 0 then some (0, s) else none
  | .call f => match Env.K f s with | none => none | some t => some (0, t)
  | .tail f n => match Env.K f s with | none => none | some t => some (n, t)
  | .loop n => match Env.L s with | none => none | some t => some (n, t)
  | .stC k q _ => some (0, putC k q s)
  | .ldC k _ _ => some (0, s.set 0 (s.m (cv k)))
  | .cold _ g aw => if s.v then (match exC (coldCode g aw).toList 0 s with | none => none | some t => some (1, t)) else some (0, s)

/-- 本体の実行: 初めの k 命令を飛ばして始め、終わりを越えて飛ぶ残りの数も返す -/
def ex : List H → Nat → St → Option (Nat × St)
  | [], k, s => some (k, s)
  | _ :: c, k + 1, s => ex c k s
  | i :: c, 0, s => match actH i s with | none => none | some (k, t) => ex c k t

omit [Att] in
theorem ex_append (a b : List H) (k : Nat) (s : St) :
    ex (a ++ b) k s = match ex a k s with | none => none | some (k', t) => ex b k' t := by
  induction a generalizing k s with
  | nil => rfl
  | cons i a ih =>
    cases k with
    | succ k => exact ih k s
    | zero =>
      simp only [List.cons_append, ex]
      cases actH i s with
      | none => rfl
      | some p => exact ih p.1 p.2

omit [Att] in
theorem ex_skip (a : List H) (k : Nat) (s : St) : ex a (a.length + k) s = some (k, s) := by
  induction a with
  | nil => simp [ex]
  | cons i a ih => rw [show (i :: a).length + k = (a.length + k) + 1 by simp; omega]; exact ih

/-- 約束の中の呼びか: レジスタに、約束の成り立つ実引数がある -/
def Leg (f : Nat) (s : St) : Prop := ∃ vs, Env.Dom f vs ∧ ∀ i (h : i < vs.length), (s.r i).toInt = vs[i]
/-- 約束の中の輪か: 仮引数の枠に、約束の成り立つ実引数がある -/
def LegL (s : St) : Prop := ∃ vs, Env.LD vs ∧ ∀ i (h : i < vs.length), (s.m i).toInt = vs[i]

/-- `c` を、初めの k 命令を飛ばして走らせると、止まるなら `T`、着くなら `Q`。通る呼びは、どれも約束の中。
共通部分式の預け場所は、置く所では正しい値を置くことまで言い、読む所では正しい値が入っていることを仮定してよい。
仮定は、命令の並びの検査 `chkD`(どの道を通っても、読む前に置いてある)で外す(`WP.lift`) -/
def WP : List H → Nat → St → Prop → (Nat → St → Prop) → Prop
  | [], k, s, _, Q => Q k s
  | _ :: c, k + 1, s, T, Q => WP c k s T Q
  | i :: c, 0, s, T, Q => match i with
      | .call f => Leg f s ∧ match Env.K f s with | none => T | some t => WP c 0 t T Q
      | .tail f n => Leg f s ∧ match Env.K f s with | none => T | some t => WP c n t T Q
      | .loop n => LegL s ∧ match Env.L s with | none => T | some t => WP c n t T Q
      | .stC k q e => CellOk k q e (putC k q s) ∧ WP c 0 (putC k q s) T Q
      | .ldC k q e => CellOk k q e s → WP c 0 (s.set 0 (s.m (cv k))) T Q
      | i => match actH i s with | none => T | some (k, t) => WP c k t T Q

/-- 呼び・末尾の呼び・輪か -/
def isCtl : H → Bool
  | .call _ | .tail _ _ | .loop _ | .stC _ _ _ | .ldC _ _ _ => true
  | _ => false

omit [Att] in
theorem WP.cons {i : H} (hi : isCtl i = false) (c : List H) (s : St) (T : Prop) (Q : Nat → St → Prop) :
    WP (i :: c) 0 s T Q = match actH i s with | none => T | some (k, t) => WP c k t T Q := by
  cases i <;> first | rfl | cases hi

omit [Att] in
/-- 呼びを含まない並びは、走らせた結果で見てよい -/
theorem WP.ofEx {c : List H} {k : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (hc : c.all (fun i => !isCtl i) = true)
    (h : match ex c k s with | none => T | some (k', t) => Q k' t) : WP c k s T Q := by
  induction c generalizing k s with
  | nil => exact h
  | cons i c ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases k with
    | succ k => exact ih hc.2 h
    | zero =>
      rw [WP.cons hc.1]; simp only [ex] at h
      cases ha : actH i s with
      | none => rw [ha] at h; exact h
      | some p => rw [ha] at h; exact ih hc.2 h

omit [Att] in
/-- 約束の中の呼び 1 つ -/
theorem WP.call {f : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (hl : Leg f s) (h : match Env.K f s with | none => T | some t => Q 0 t) :
    WP [.call f] 0 s T Q := ⟨hl, by cases hk : Env.K f s with | none => rw [hk] at h; exact h | some t => rw [hk] at h; exact h⟩

omit [Att] in
theorem WP.append {a b : List H} {k : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop}
    (h : WP a k s T (fun k' t => WP b k' t T Q)) : WP (a ++ b) k s T Q := by
  induction a generalizing k s with
  | nil => exact h
  | cons i a ih =>
    cases k with
    | succ k => exact ih h
    | zero =>
      rw [List.cons_append]
      by_cases hi : isCtl i = false
      · rw [WP.cons hi] at h ⊢
        cases ha : actH i s with
        | none => rw [ha] at h; exact h
        | some p => rw [ha] at h; exact ih h
      · cases i <;> first | exact absurd rfl hi | skip
        case stC => exact ⟨h.1, ih h.2⟩
        case ldC => exact fun hc => ih (h hc)
        all_goals
          refine ⟨h.1, ?_⟩; have h := h.2
          split at h <;> first | exact h | exact ih h

omit [Att] in
/-- 走り終えた結果 `ex` のことまで言ってよい。通る呼びが約束の中であることは残る -/
theorem WP.self {c : List H} {k : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (h : WP c k s T Q) :
    WP c k s (ex c k s = none ∧ T) (fun k' t => ex c k s = some (k', t) ∧ Q k' t) := by
  induction c generalizing k s with
  | nil => exact ⟨rfl, h⟩
  | cons i c ih =>
    cases k with
    | succ k => exact ih h
    | zero =>
      by_cases hi : isCtl i = false
      · rw [WP.cons hi] at h ⊢; simp only [ex]
        cases ha : actH i s with
        | none => rw [ha] at h; exact ⟨rfl, h⟩
        | some p => rw [ha] at h; exact ih h
      · cases i <;> first | exact absurd rfl hi | skip
        case stC => exact ⟨h.1, ih h.2⟩
        case ldC => exact fun hc => ih (h hc)
        all_goals
          refine ⟨h.1, ?_⟩; have h := h.2; simp only [ex, actH]
          split at h <;> rename_i hk <;> simp only [hk]
          · exact ⟨trivial, h⟩
          · exact ih h

omit [Att] in
theorem WP.mono {c : List H} {k : Nat} {s : St} {T T' : Prop} {Q Q' : Nat → St → Prop}
    (h : WP c k s T Q) (ht : T → T') (hq : ∀ k t, Q k t → Q' k t) : WP c k s T' Q' := by
  induction c generalizing k s with
  | nil => exact hq _ _ h
  | cons i c ih =>
    cases k with
    | succ k => exact ih h
    | zero =>
      by_cases hi : isCtl i = false
      · rw [WP.cons hi] at h ⊢
        cases ha : actH i s with
        | none => rw [ha] at h; exact ht h
        | some p => rw [ha] at h; exact ih h
      · cases i <;> first | exact absurd rfl hi | skip
        case stC => exact ⟨h.1, ih h.2⟩
        case ldC => exact fun hc => ih (h hc)
        all_goals
          refine ⟨h.1, ?_⟩; have h := h.2
          split at h <;> first | exact ht h | exact ih h

omit [Att] in
theorem WP.skip {c : List H} {k n : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (hn : n = c.length + k) (h : Q k s) : WP c n s T Q := by
  subst hn
  induction c with
  | nil => simpa [WP] using h
  | cons i c ih => rw [show (i :: c).length + k = (c.length + k) + 1 by simp; omega]; exact ih

/-! ## 語の見張りを、Int の言葉へ -/

omit [Att] [Env] in
theorem eq_iff (a b : W) : a = b ↔ a.toInt = b.toInt := ⟨fun h => by rw [h], BitVec.eq_of_toInt_eq⟩
omit [Att] [Env] in
theorem niche_iff (a : W) : a = NICHE ↔ a.toInt = -(2 ^ 63) := by rw [eq_iff, toInt_niche]
omit [Att] [Env] in
theorem zero_iff (a : W) : a = 0#64 ↔ a.toInt = 0 := by rw [eq_iff]; simp
omit [Att] [Env] in
theorem dbl_iff (a : W) : a + a = 0#64 ↔ a.toInt = 0 ∨ a.toInt = -(2 ^ 63) := by
  have h := toInt_bounds a
  rw [zero_iff, BitVec.toInt_add]; simp only [Int.bmod_def]; omega
omit [Att] [Env] in
theorem subn_iff (a : W) : a - NICHE = 0#64 ↔ a.toInt = -(2 ^ 63) := by
  have h := toInt_bounds a
  rw [zero_iff, BitVec.toInt_sub, toInt_niche]; simp only [Int.bmod_def]; omega
omit [Att] [Env] in
theorem p1_iff (a : W) : a + 1#64 = 0#64 ↔ a.toInt = -1 := by
  have h := toInt_bounds a
  rw [zero_iff, BitVec.toInt_add, show (1#64).toInt = 1 by decide]; simp only [Int.bmod_def]; omega
omit [Att] [Env] in
theorem m1_iff (a : W) : a - 1#64 = 0#64 ↔ a.toInt = 1 := by
  have h := toInt_bounds a
  rw [zero_iff, BitVec.toInt_sub, show (1#64).toInt = 1 by decide]; simp only [Int.bmod_def]; omega
omit [Att] [Env] in
theorem msb_iff (a : W) : a.msb = true ↔ a.toInt < 0 := by rw [BitVec.msb_eq_toInt]; simp

/-- 冷たい道の後: 頼まれていれば、ちょうど最小値なら印 1・溢れなら印 0 で `NICHE`。頼まれていなければ、最小値で罠 7、溢れなら `NICHE` -/
def ColdPost (aw : Bool) (isMin : Prop) (s : St) (o : Option St) : Prop :=
  match o with
  | none => aw = false ∧ isMin
  | some t => t.m = s.m ∧ t.r 0 = NICHE ∧ (aw = true → (isMin → t.r 17 = 1) ∧ (¬ isMin → t.r 17 = 0)) ∧ (aw = false → ¬ isMin)

omit [Att] [Env] in
/-- 64 ビットで切った和 -/
theorem wrap_add (x y : W) : ((x + y).toInt = x.toInt + y.toInt ∧ -(2 ^ 63) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ 63) ∨
    ((x + y).toInt = x.toInt + y.toInt + 2 ^ 64 ∧ x.toInt + y.toInt < -(2 ^ 63)) ∨ ((x + y).toInt = x.toInt + y.toInt - 2 ^ 64 ∧ 2 ^ 63 ≤ x.toInt + y.toInt) := by
  have hx := toInt_bounds x; have hy := toInt_bounds y
  rw [BitVec.toInt_add]; simp only [Int.bmod_def]; omega
omit [Att] [Env] in
theorem wrap_sub (x y : W) : ((x - y).toInt = x.toInt - y.toInt ∧ -(2 ^ 63) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ 63) ∨
    ((x - y).toInt = x.toInt - y.toInt + 2 ^ 64 ∧ x.toInt - y.toInt < -(2 ^ 63)) ∨ ((x - y).toInt = x.toInt - y.toInt - 2 ^ 64 ∧ 2 ^ 63 ≤ x.toInt - y.toInt) := by
  have hx := toInt_bounds x; have hy := toInt_bounds y
  rw [BitVec.toInt_sub]; simp only [Int.bmod_def]; omega

omit [Att] [Env] in
theorem msb_f (a : W) : a.msb = false ↔ 0 ≤ a.toInt := by
  have := msb_iff a; cases h : a.msb <;> simp [h] at this ⊢ <;> omega

omit [Att] [Env] in
/-- 和の見張り -/
theorem cold_add (g : G) (aw : Bool) (lw rw : Bool) (x y w : W) (s : St) (hw : w = x + y)
    (hg : (g = .none ∧ x.toInt + y.toInt ≠ -(2 ^ 63)) ∨ (g = .dbl ∧ -(2 ^ 64) < x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ 63) ∨
      (g = .gen .add lw rw ∧ (lw = false → x.toInt ≠ -(2 ^ 63)) ∧ (rw = false → y.toInt ≠ -(2 ^ 63))))
    (hv : x.toInt + y.toInt ≤ -(2 ^ 63) ∨ 2 ^ 63 ≤ x.toInt + y.toInt)
    (h9 : s.r 9 = w) (h10 : s.r 10 = y) :
    ColdPost aw (x.toInt + y.toInt = -(2 ^ 63)) s (exC (coldCode g aw).toList 0 s) := by
  have hx := toInt_bounds x
  have hy := toInt_bounds y
  have hs := wrap_add x y
  rw [← hw] at hs
  rcases hg with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩
  · cases aw <;> simp [coldCode, guardCode, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost] <;> omega
  · by_cases h0 : w + w = 0#64 <;> have h0' := h0 <;> rw [dbl_iff] at h0' <;> cases aw <;>
      simp [coldCode, guardCode, dblT, cbzMin, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost, h9, h0] <;> omega
  · by_cases c1 : w + w = 0#64 <;> have c1' := c1 <;> rw [dbl_iff] at c1' <;>
    by_cases c2 : w - NICHE = 0#64 <;> have c2' := c2 <;> rw [subn_iff] at c2' <;>
    by_cases c3 : y + y = 0#64 <;> have c3' := c3 <;> rw [dbl_iff] at c3' <;>
    by_cases c4 : y = 0#64 <;> have c4' := c4 <;> rw [zero_iff] at c4' <;>
    cases c5 : y.msb <;> have c5' := c5 <;> simp only [msb_f, msb_iff] at c5' <;>
    first
    | (exfalso; omega)
    | (cases lw <;> cases rw <;> cases aw <;>
      simp [coldCode, guardCode, dblT, exactT, cbzMin, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost, h9, h10, c1, c2, c3, c4, c5] <;> simp at hg <;> omega)

omit [Att] [Env] in
/-- 差の見張り -/
theorem cold_sub (g : G) (aw : Bool) (lw rw : Bool) (x y w : W) (s : St) (hw : w = x - y)
    (hg : (g = .none ∧ x.toInt - y.toInt ≠ -(2 ^ 63)) ∨ (g = .dbl ∧ x.toInt - y.toInt < 2 ^ 63) ∨
      (g = .gen .sub lw rw ∧ (lw = false → x.toInt ≠ -(2 ^ 63))))
    (hv : x.toInt - y.toInt ≤ -(2 ^ 63) ∨ 2 ^ 63 ≤ x.toInt - y.toInt)
    (h9 : s.r 9 = w) (h10 : s.r 10 = y) :
    ColdPost aw (x.toInt - y.toInt = -(2 ^ 63)) s (exC (coldCode g aw).toList 0 s) := by
  have hx := toInt_bounds x
  have hy := toInt_bounds y
  have hs := wrap_sub x y
  rw [← hw] at hs
  rcases hg with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩
  · cases aw <;> simp [coldCode, guardCode, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost] <;> omega
  · by_cases h0 : w + w = 0#64 <;> have h0' := h0 <;> rw [dbl_iff] at h0' <;> cases aw <;>
      simp [coldCode, guardCode, dblT, cbzMin, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost, h9, h0] <;> omega
  · by_cases c1 : w + w = 0#64 <;> have c1' := c1 <;> rw [dbl_iff] at c1' <;>
    by_cases c4 : y = 0#64 <;> have c4' := c4 <;> rw [zero_iff] at c4' <;>
    cases c5 : y.msb <;> have c5' := c5 <;> simp only [msb_f, msb_iff] at c5' <;>
    first
    | (exfalso; omega)
    | (cases lw <;> cases aw <;>
      simp [coldCode, guardCode, dblT, cbzMin, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost, h9, h10, c1, c4, c5] <;> simp at hg <;> omega)

omit [Att] [Env] in
/-- 積の、上と下の 64 ビット -/
theorem wrap_mul (x y : W) : (smulh x y).toInt = x.toInt * y.toInt / 2 ^ 64 ∧ (x * y).toInt = (x.toInt * y.toInt).bmod (2 ^ 64) := by
  have hb := prod_bound x y
  refine ⟨?_, BitVec.toInt_mul x y⟩
  unfold smulh; rw [BitVec.toInt_ofInt]; generalize x.toInt * y.toInt = P at *; simp only [Int.bmod_def]; omega

omit [Att] [Env] in
/-- 積の見張り。`h`・`w` は積の上と下の 64 ビット -/
theorem cold_mul (g : G) (aw : Bool) (lw rw : Bool) (x y w : W) (s : St) (hw : w = x * y)
    (hg : (g = .none ∧ x.toInt * y.toInt ≠ -(2 ^ 63)) ∨ (g = .exact ∧ (w.toInt = -(2 ^ 63) → x.toInt * y.toInt = -(2 ^ 63))) ∨ g = .mulLit ∨
      (g = .gen .mul lw rw ∧ (lw = false → x.toInt ≠ -(2 ^ 63)) ∧ (rw = false → y.toInt ≠ -(2 ^ 63))))
    (hv : x.toInt * y.toInt ≤ -(2 ^ 63) ∨ 2 ^ 63 ≤ x.toInt * y.toInt)
    (h9 : s.r 9 = x) (h10 : s.r 10 = y) (h11 : s.r 11 = w) :
    ColdPost aw (x.toInt * y.toInt = -(2 ^ 63)) s (exC (coldCode g aw).toList 0 s) := by
  have hx := toInt_bounds x
  have hy := toInt_bounds y
  obtain ⟨hh, hl⟩ := wrap_mul x y
  have hb := prod_bound x y
  have e1 : x.toInt = 1 → x.toInt * y.toInt = y.toInt := by intro e; rw [e]; omega
  have e2 : y.toInt = 1 → x.toInt * y.toInt = x.toInt := by intro e; rw [e]; omega
  rw [← hw] at hl
  generalize hP : x.toInt * y.toInt = P at *
  generalize hH : smulh x y = h at *
  simp only [Int.bmod_def] at hl
  rcases hg with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | rfl | ⟨rfl, hg⟩
  · cases aw <;> simp [coldCode, guardCode, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost] <;> omega
  · by_cases h0 : w - NICHE = 0#64 <;> have h0' := h0 <;> rw [subn_iff] at h0' <;> cases aw <;>
      simp [coldCode, guardCode, exactT, cbzMin, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost, h11, h0] <;> omega
  · by_cases h0 : w - NICHE = 0#64 <;> have h0' := h0 <;> rw [subn_iff] at h0' <;>
    by_cases h1 : h + 1#64 = 0#64 <;> have h1' := h1 <;> rw [p1_iff] at h1' <;> cases aw <;>
      simp [coldCode, guardCode, exactT, cbzMin, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost, h9, h10, h11, hH, h0, h1] <;> omega
  · by_cases h0 : w - NICHE = 0#64 <;> have h0' := h0 <;> rw [subn_iff] at h0' <;>
    by_cases h1 : h + 1#64 = 0#64 <;> have h1' := h1 <;> rw [p1_iff] at h1' <;>
    by_cases h2 : x - 1#64 = 0#64 <;> have h2' := h2 <;> rw [m1_iff] at h2' <;>
    by_cases h3 : y - 1#64 = 0#64 <;> have h3' := h3 <;> rw [m1_iff] at h3' <;>
    first
    | (exfalso; omega)
    | (cases lw <;> cases rw <;> cases aw <;>
      simp [coldCode, guardCode, exactT, cbzMin, ovfTail, exC, actJ, stepJ, step, St.set, ColdPost, h9, h10, h11, hH, h0, h1, h2, h3] <;> simp at hg <;> omega)

/-! ## 見張りの選び方の正しさ -/

/-- 項について分かっている事: 字面ならその数、印のビット列を値として持ちえない種類なら最小値でない -/
structure Opd (c : Option Int) (w1 : Bool) (x : W) : Prop where
  lit : ∀ n, c = some n → x.toInt = n
  mag : ∀ n, c = some n → x.toInt ≠ -(2 ^ 63)
  ne : w1 = false → x.toInt ≠ -(2 ^ 63)

omit [Att] [Env] in
theorem guard_add {lc rc : Option Int} {lw rw : Bool} {x y : W} (hl : Opd lc lw x) (hr : Opd rc rw y) :
    (guardOf .add lc rc lw rw = .none ∧ x.toInt + y.toInt ≠ -(2 ^ 63)) ∨
    (guardOf .add lc rc lw rw = .dbl ∧ -(2 ^ 64) < x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ 63) ∨
    (guardOf .add lc rc lw rw = .gen .add lw rw ∧ (lw = false → x.toInt ≠ -(2 ^ 63)) ∧ (rw = false → y.toInt ≠ -(2 ^ 63))) := by
  have hx := toInt_bounds x; have hy := toInt_bounds y
  obtain ⟨l1, l3, l2⟩ := hl; obtain ⟨r1, r3, r2⟩ := hr
  cases lc with
  | none => cases rc with
    | none => right; right; exact ⟨by simp [guardOf], l2, r2⟩
    | some b =>
      have := r1 b rfl; have := r3 b rfl
      cases lw <;> cases rw <;> simp only [guardOf] <;> split <;> (try split) <;> simp_all <;> omega
  | some a =>
    have := l1 a rfl; have := l3 a rfl
    cases rc with
    | none => cases lw <;> cases rw <;> simp only [guardOf] <;> split <;> (try split) <;> simp_all <;> omega
    | some b =>
      have := r1 b rfl; have := r3 b rfl
      cases lw <;> cases rw <;> simp only [guardOf] <;> split <;> (try split) <;> simp_all <;> omega

omit [Att] [Env] in
theorem guard_sub {lc rc : Option Int} {lw rw : Bool} {x y : W} (hl : Opd lc lw x) (hr : Opd rc rw y) :
    (guardOf .sub lc rc lw rw = .none ∧ x.toInt - y.toInt ≠ -(2 ^ 63)) ∨
    (guardOf .sub lc rc lw rw = .dbl ∧ x.toInt - y.toInt < 2 ^ 63) ∨
    (guardOf .sub lc rc lw rw = .gen .sub lw rw ∧ (lw = false → x.toInt ≠ -(2 ^ 63))) := by
  have hx := toInt_bounds x; have hy := toInt_bounds y
  obtain ⟨l1, l3, l2⟩ := hl; obtain ⟨r1, r3, r2⟩ := hr
  cases lc with
  | none => cases rc with
    | none => right; right; exact ⟨by simp [guardOf], l2⟩
    | some b =>
      have := r1 b rfl; have := r3 b rfl
      cases lw <;> cases rw <;> simp only [guardOf] <;> split <;> (try split) <;> simp_all <;> omega
  | some a =>
    have := l1 a rfl; have := l3 a rfl
    cases rc with
    | none => cases lw <;> cases rw <;> simp only [guardOf] <;> split <;> (try split) <;> simp_all <;> omega
    | some b =>
      have := r1 b rfl; have := r3 b rfl
      cases lw <;> cases rw <;> simp only [guardOf] <;> split <;> (try split) <;> simp_all <;> omega

omit [Att] [Env] in
theorem guard_mul {lc rc : Option Int} {lw rw : Bool} {x y w : W} (hw : w = x * y) (hl : Opd lc lw x) (hr : Opd rc rw y) :
    (guardOf .mul lc rc lw rw = .none ∧ x.toInt * y.toInt ≠ -(2 ^ 63)) ∨
    (guardOf .mul lc rc lw rw = .exact ∧ (w.toInt = -(2 ^ 63) → x.toInt * y.toInt = -(2 ^ 63))) ∨ guardOf .mul lc rc lw rw = .mulLit ∨
    (guardOf .mul lc rc lw rw = .gen .mul lw rw ∧ (lw = false → x.toInt ≠ -(2 ^ 63)) ∧ (rw = false → y.toInt ≠ -(2 ^ 63))) := by
  have hx := toInt_bounds x; have hy := toInt_bounds y
  have hm := (wrap_mul x y).2
  rw [← hw] at hm
  replace hm : -(2 ^ 63) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < 2 ^ 63 → w.toInt = x.toInt * y.toInt := by
    intro h; rw [hm]; simp only [Int.bmod_def]; omega
  obtain ⟨l1, l3, l2⟩ := hl; obtain ⟨r1, r3, r2⟩ := hr
  have key : ∀ {c : Option Int} {a : Int}, (∀ n, c = some n → a = n) →
      (decide (c = some 1) || decide (c = some 0) || decide (c = some (-1))) = true → (c = some 1 ∧ a = 1) ∨ (c = some 0 ∧ a = 0) ∨ (c = some (-1) ∧ a = -1) := by
    intro c a h h'; simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
    rcases h' with (h' | h') | h'
    · exact Or.inl ⟨h', h _ h'⟩
    · exact Or.inr (Or.inl ⟨h', h _ h'⟩)
    · exact Or.inr (Or.inr ⟨h', h _ h'⟩)
  by_cases hc : (decide (rc = some 1) || decide (rc = some 0) || decide (rc = some (-1))) = true
  · have h3 := r3
    by_cases hlc : lc = some 1
    · have e := l1 1 hlc
      rcases key r1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, e] at hm ⊢ <;> cases lw <;> cases rw <;> simp [guardOf, h1, hlc] at l2 r2 hm ⊢ <;> omega
    · rcases key r1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hm ⊢ <;> cases lw <;> cases rw <;> simp [guardOf, h1, hlc] at l2 r2 hm ⊢ <;> omega
  · by_cases hc' : (decide (lc = some 1) || decide (lc = some 0) || decide (lc = some (-1))) = true
    · rcases key l1 hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hm ⊢ <;> (try rw [Int.one_mul] at hm ⊢) <;> (try rw [Int.zero_mul] at hm ⊢) <;>
        (try rw [Int.neg_mul, Int.one_mul] at hm ⊢) <;> cases lw <;> cases rw <;> simp_all [guardOf] <;> omega
    · right; right
      simp only [guardOf, hc, hc', Bool.false_eq_true, ite_false, Bool.or_self]
      split
      · left; rfl
      · right; exact ⟨rfl, l2, r2⟩

/-! ## 演算そのもの(両方の項が値の時) -/


omit [Att] [Env] in
theorem rp_val (aw : Bool) {x f : W} {z : Int} (h : x.toInt = z) (hn : z ≠ -(2 ^ 63)) : RP aw (some z) x f := by
  have : x ≠ NICHE := by rw [Ne, niche_iff, h]; exact hn
  cases aw <;> simp [RP, decode, decodeP, this, h]
omit [Att] [Env] in
theorem rp_unit (aw : Bool) {x f : W} (h : x = NICHE) (hf : aw = true → f = 0) : RP aw none x f := by
  cases aw
  · simp [RP, decode, h]
  · simp [RP, decodeP, h, hf rfl]
omit [Att] [Env] in
theorem rp_min {x f : W} (h : x = NICHE) (hf : f = 1) : RP true (some MINI) x f := by simp [RP, decodeP, h, hf]

omit [Att] [Env] in
theorem cmpV0 (a : W) : cmpV 0 a = decide (a.toInt = -(2 ^ 63)) := by
  rw [show (0 : W) = 0#64 from rfl, cmpV_zero]; exact decide_eq_decide.2 (niche_iff a)

omit [Att] [Env] in
/-- 冷たい道の後の答え -/
theorem cold_rp {aw : Bool} {z : Int} {s t : St} (hv : z ≤ -(2 ^ 63) ∨ 2 ^ 63 ≤ z) (h : ColdPost aw (z = -(2 ^ 63)) s (some t)) :
    t.m = s.m ∧ RP aw (clampD z) (t.r 0) (t.r 17) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_⟩
  by_cases hz : z = -(2 ^ 63)
  · cases aw
    · exact absurd hz (h4 rfl)
    · rw [clampD_some z (by omega), show z = MINI from hz]; exact rp_min h2 ((h3 rfl).1 hz)
  · rw [clampD_none z (by omega)]; exact rp_unit aw h2 (fun ha => (h3 ha).2 hz)

/-- 演算の結論の形 -/
def CoreOk (c : List H) (aw : Bool) (v : Option Int) (s : St) : Prop :=
  WP c 0 s (aw = false ∧ v = some MINI) (fun k t => k = 0 ∧ t.m = s.m ∧ RP aw v (t.r 0) (t.r 17))

omit [Att] [Env] in
theorem sadd_iff (x y : W) : x.saddOverflow y = true ↔ (x.toInt + y.toInt < -(2 ^ 63) ∨ 2 ^ 63 ≤ x.toInt + y.toInt) := by
  simp [BitVec.saddOverflow]; omega
omit [Att] [Env] in
theorem ssub_iff (x y : W) : x.ssubOverflow y = true ↔ (x.toInt - y.toInt < -(2 ^ 63) ∨ 2 ^ 63 ≤ x.toInt - y.toInt) := by
  simp [BitVec.ssubOverflow]; omega
omit [Att] [Env] in
theorem smul_iff (x y : W) : x.smulOverflow y = true ↔ (x.toInt * y.toInt < -(2 ^ 63) ∨ 2 ^ 63 ≤ x.toInt * y.toInt) := by
  simp [BitVec.smulOverflow]; omega

omit [Att] in
theorem core_add_ok (kl : K) (aw nz nm big : Bool) (lc rc : Option Int) (lw rw : Bool) (x y : W) (s : St)
    (hl : Opd lc lw x) (hr : Opd rc rw y) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    CoreOk (core .add kl aw nz nm big (guardOf .add lc rc lw rw)) aw (clampD (x.toInt + y.toInt)) s := by
  have hs := wrap_add x y
  have hc := cold_add (guardOf .add lc rc lw rw) aw lw rw x y (x + y)
  unfold CoreOk; refine WP.ofEx rfl ?_
  by_cases hv : x.saddOverflow y = true
  · have hv' := (sadd_iff x y).1 hv
    simp only [core, ex, actH, actJ, stepJ, step, St.set, h9, h10, hv, ite_true]
    generalize hS : St.mk _ _ _ _ _ _ _ _ _ _ = S
    have := hc S rfl (guard_add hl hr) (by omega) (by rw [← hS]; simp) (by rw [← hS]; simp [h10])
    cases he : exC (coldCode (guardOf .add lc rc lw rw) aw).toList 0 S with
    | none => rw [he] at this; exact ⟨this.1, by rw [this.2]; rfl⟩
    | some t => rw [he] at this; obtain ⟨a, b⟩ := cold_rp (by omega) this; exact ⟨rfl, by rw [a, ← hS], b⟩
  · have hv' := mt (sadd_iff x y).2 hv
    by_cases hm : x.toInt + y.toInt = -(2 ^ 63)
    · have e : (x + y).toInt = -(2 ^ 63) := by omega
      simp only [core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h9, h10, hv, ite_true, cmpV0, e, decide_true, Bool.false_eq_true, ite_false]
      generalize hS : St.mk _ _ _ _ _ _ _ _ _ _ = S
      have := hc S rfl (guard_add hl hr) (by omega) (by rw [← hS]; simp) (by rw [← hS]; simp [h10])
      cases he : exC (coldCode (guardOf .add lc rc lw rw) aw).toList 0 S with
      | none => rw [he] at this; exact ⟨this.1, by rw [this.2]; rfl⟩
      | some t => rw [he] at this; obtain ⟨a, b⟩ := cold_rp (by omega) this; exact ⟨rfl, by rw [a, ← hS], b⟩
    · have e : (x + y).toInt = x.toInt + y.toInt := by omega
      have e' : ¬ (x + y).toInt = -(2 ^ 63) := by omega
      simp only [core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h9, h10, hv, ite_true, cmpV0, e', decide_false, Bool.false_eq_true, ite_false]
      refine ⟨trivial, trivial, ?_⟩
      rw [clampD_some _ (by omega)]
      exact rp_val aw e hm

omit [Att] in
theorem core_sub_ok (kl : K) (aw nz nm big : Bool) (lc rc : Option Int) (lw rw : Bool) (x y : W) (s : St)
    (hl : Opd lc lw x) (hr : Opd rc rw y) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    CoreOk (core .sub kl aw nz nm big (guardOf .sub lc rc lw rw)) aw (clampD (x.toInt - y.toInt)) s := by
  have hs := wrap_sub x y
  have hc := cold_sub (guardOf .sub lc rc lw rw) aw lw rw x y (x - y)
  unfold CoreOk; refine WP.ofEx rfl ?_
  by_cases hv : x.ssubOverflow y = true
  · have hv' := (ssub_iff x y).1 hv
    simp only [core, ex, actH, actJ, stepJ, step, St.set, h9, h10, hv, ite_true]
    generalize hS : St.mk _ _ _ _ _ _ _ _ _ _ = S
    have := hc S rfl (guard_sub hl hr) (by omega) (by rw [← hS]; simp) (by rw [← hS]; simp [h10])
    cases he : exC (coldCode (guardOf .sub lc rc lw rw) aw).toList 0 S with
    | none => rw [he] at this; exact ⟨this.1, by rw [this.2]; rfl⟩
    | some t => rw [he] at this; obtain ⟨a, b⟩ := cold_rp (by omega) this; exact ⟨rfl, by rw [a, ← hS], b⟩
  · have hv' := mt (ssub_iff x y).2 hv
    by_cases hm : x.toInt - y.toInt = -(2 ^ 63)
    · have e : (x - y).toInt = -(2 ^ 63) := by omega
      simp only [core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h9, h10, hv, ite_true, cmpV0, e, decide_true, Bool.false_eq_true, ite_false]
      generalize hS : St.mk _ _ _ _ _ _ _ _ _ _ = S
      have := hc S rfl (guard_sub hl hr) (by omega) (by rw [← hS]; simp) (by rw [← hS]; simp [h10])
      cases he : exC (coldCode (guardOf .sub lc rc lw rw) aw).toList 0 S with
      | none => rw [he] at this; exact ⟨this.1, by rw [this.2]; rfl⟩
      | some t => rw [he] at this; obtain ⟨a, b⟩ := cold_rp (by omega) this; exact ⟨rfl, by rw [a, ← hS], b⟩
    · have e : (x - y).toInt = x.toInt - y.toInt := by omega
      have e' : ¬ (x - y).toInt = -(2 ^ 63) := by omega
      simp only [core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h9, h10, hv, ite_true, cmpV0, e', decide_false, Bool.false_eq_true, ite_false]
      refine ⟨trivial, trivial, ?_⟩
      rw [clampD_some _ (by omega)]
      exact rp_val aw e hm

omit [Att] in
theorem core_mul_ok (kl : K) (aw nz nm big : Bool) (lc rc : Option Int) (lw rw : Bool) (x y : W) (s : St)
    (hl : Opd lc lw x) (hr : Opd rc rw y) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    CoreOk (core .mul kl aw nz nm big (guardOf .mul lc rc lw rw)) aw (clampD (x.toInt * y.toInt)) s := by
  have hc := cold_mul (guardOf .mul lc rc lw rw) aw lw rw x y (x * y)
  have hq : (smulh x y = (x * y).sshiftRight 63) ↔ ¬ (x.toInt * y.toInt < -(2 ^ 63) ∨ 2 ^ 63 ≤ x.toInt * y.toInt) := by
    have h := smulh_eq_iff x y
    rw [← smul_iff]
    cases h1 : x.smulOverflow y <;> simp [h1] at h ⊢ <;> exact h
  have hw := (wrap_mul x y).2
  unfold CoreOk; refine WP.ofEx rfl ?_
  by_cases hv : smulh x y = (x * y).sshiftRight 63
  · have hv' := hq.1 hv
    have e : (x * y).toInt = x.toInt * y.toInt := by rw [hw]; generalize x.toInt * y.toInt = P at *; simp only [Int.bmod_def]; omega
    by_cases hm : x.toInt * y.toInt = -(2 ^ 63)
    · simp only [core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h9, h10, hv, ite_true, cmpV0, e, hm, decide_true, Nat.reduceEqDiff, ite_false]
      generalize hS : St.mk _ _ _ _ _ _ _ _ _ _ = S
      have := hc S rfl (guard_mul rfl hl hr) (by omega) (by rw [← hS]; simp [h9]) (by rw [← hS]; simp [h10]) (by rw [← hS]; simp)
      cases he : exC (coldCode (guardOf .mul lc rc lw rw) aw).toList 0 S with
      | none => rw [he] at this; exact ⟨this.1, rfl⟩
      | some t => rw [he] at this; obtain ⟨a, b⟩ := cold_rp (by omega) this; exact ⟨rfl, by rw [a, ← hS], by rw [← hm]; exact b⟩
    · simp only [core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h9, h10, hv, ite_true, cmpV0, e, hm, decide_true, decide_false, Bool.false_eq_true, Nat.reduceEqDiff, ite_false]
      refine ⟨trivial, trivial, ?_⟩
      rw [clampD_some _ (by omega)]
      exact rp_val aw e hm
  · have hv' : ¬ ¬ _ := mt hq.2 hv
    simp only [core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h9, h10, hv, ite_true, decide_false, Bool.false_eq_true, Nat.reduceEqDiff, ite_false]
    generalize hS : St.mk _ _ _ _ _ _ _ _ _ _ = S
    have := hc S rfl (guard_mul rfl hl hr) (by omega) (by rw [← hS]; simp [h9]) (by rw [← hS]; simp [h10]) (by rw [← hS]; simp)
    cases he : exC (coldCode (guardOf .mul lc rc lw rw) aw).toList 0 S with
    | none => rw [he] at this; exact ⟨this.1, by rw [this.2]; rfl⟩
    | some t => rw [he] at this; obtain ⟨a, b⟩ := cold_rp (by omega) this; exact ⟨rfl, by rw [a, ← hS], b⟩

omit [Att] [Env] in
/-- 最小値 ÷ -1 は値域の外 -/
theorem tdiv_ov : arithIntD .div (-(2 ^ 63)) (-1) = none := by
  have e : (-(2 ^ 63) : Int).tdiv (-1) = 2 ^ 63 := by decide
  simp only [arithIntD]; rw [e]; rfl

omit [Att] [Env] in
/-- 商が最小値になるのは、最小値を 1 で割る時だけ -/
theorem quot_min {a b : Int} (ha : -(2 ^ 63) ≤ a) (ha' : a < 2 ^ 63) (h : a.tdiv b = -(2 ^ 63)) : a = -(2 ^ 63) ∧ b.natAbs < 2 := by
  have hle : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv _ _
  rw [h] at hle
  have h1 := Nat.div_le_self a.natAbs b.natAbs
  refine ⟨by omega, ?_⟩
  refine Classical.byContradiction fun hb => ?_
  have h2 := Nat.div_le_div_left (a := a.natAbs) (by omega : 2 ≤ b.natAbs) (by omega : 0 < 2)
  omega

omit [Att] in
theorem div_zero_ok (kl : K) (aw nm big : Bool) (g : G) (x y : W) (s : St) (y0 : y = 0#64) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    CoreOk (core .div kl aw false nm big g) aw none s := by
  generalize hk : isK kl = kk
  cases aw <;> cases kk <;> cases nm <;> cases big <;>
    simp [CoreOk, WP, core, hk, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, immW_zero, h9, h10, y0] <;> exact rp_unit _ rfl (by simp)

omit [Att] in
theorem div_ov_ok (kl : K) (aw nz big : Bool) (g : G) (x y : W) (s : St) (hk : isK kl = true) (y0 : ¬ y = 0#64)
    (hB1 : x = NICHE) (hB2 : y + 1#64 = 0#64) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hbig : big = false) :
    CoreOk (core .div kl aw nz false big g) aw none s := by
  subst hbig
  cases aw <;> cases nz <;>
    simp [CoreOk, WP, core, hk, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, immW_zero, h9, h10, y0, hB1, hB2] <;> exact rp_unit _ rfl (by simp)

omit [Att] in
theorem div_min_ok (kl : K) (aw nz nm : Bool) (g : G) (x y q : W) (s : St) (hk : isK kl = true) (y0 : ¬ y = 0#64)
    (hyn : ¬ y + 1#64 = 0#64) (hqq : sdivW x y = q) (hN : (q = NICHE) = True) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    CoreOk (core .div kl aw nz nm false g) aw (some MINI) s := by
  cases aw <;> cases nz <;> cases nm <;>
    simp [CoreOk, WP, core, hk, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, immW_zero, h9, h10, y0, hyn, hqq, hN] <;> exact rp_min (of_eq_true hN) rfl

omit [Att] in
theorem div_val_ok (kl : K) (aw nz nm big : Bool) (g : G) (x y q : W) (s : St) (y0 : ¬ y = 0#64)
    (hB : ¬ (x = NICHE ∧ y + 1#64 = 0#64)) (hqq : sdivW x y = q) (hN : ¬ q = NICHE) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    CoreOk (core .div kl aw nz nm big g) aw (some q.toInt) s := by
  have hN' := mt (niche_iff _).2 hN
  generalize hk : isK kl = kk
  by_cases c1 : x = NICHE
  · have hyn : ¬ y + 1#64 = 0#64 := fun h => hB ⟨c1, h⟩
    subst c1
    cases aw <;> cases kk <;> cases nz <;> cases nm <;> cases big <;>
      simp [CoreOk, WP, core, hk, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, immW_zero, h9, h10, y0, hyn, hqq, hN] <;> exact rp_val _ rfl hN'
  · by_cases hyn : y + 1#64 = 0#64 <;>
      cases aw <;> cases kk <;> cases nz <;> cases nm <;> cases big <;>
      simp [CoreOk, WP, core, hk, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, immW_zero, h9, h10, y0, hyn, c1, hqq, hN] <;> exact rp_val _ rfl hN'

omit [Att] in
theorem core_div_ok (kl : K) (aw nz nm big : Bool) (g : G) (x y : W) (s : St)
    (hx : isK kl = false → x.toInt ≠ -(2 ^ 63)) (hz : nz = true → y.toInt ≠ 0) (hm : nm = true → y.toInt ≠ -1) (hb : big = true → 2 ≤ y.toInt.natAbs)
    (h9 : s.r 9 = x) (h10 : s.r 10 = y) : CoreOk (core .div kl aw nz nm big g) aw (arithIntD .div x.toInt y.toInt) s := by
  have bx := toInt_bounds x
  have hK : x.toInt = -(2 ^ 63) → isK kl = true := fun h => by
    cases hk : isK kl with | true => rfl | false => exact absurd h (hx hk)
  by_cases y0 : y = 0#64
  · have y0' := (zero_iff y).1 y0
    have hz' : nz = false := by cases nz with | false => rfl | true => exact absurd y0' (hz rfl)
    have hV : arithIntD .div x.toInt y.toInt = none := by simp only [arithIntD, y0', ite_true]
    rw [hV, hz']; exact div_zero_ok kl aw nm big g x y s y0 h9 h10
  · have y0' := mt (zero_iff y).2 y0
    by_cases hB : x = NICHE ∧ y + 1#64 = 0#64
    · have hB1' := (niche_iff x).1 hB.1
      have hB2' := (p1_iff y).1 hB.2
      have h1 : nm = false := by cases nm with | false => rfl | true => exact absurd hB2' (hm rfl)
      have h2 : big = false := by cases big with | false => rfl | true => have := hb rfl; omega
      have hV : arithIntD .div x.toInt y.toInt = none := by rw [hB1', hB2']; exact tdiv_ov
      rw [hV, h1]; exact div_ov_ok kl aw nz big g x y s (hK hB1') y0 hB.1 hB.2 h9 h10 h2
    · have hq : (sdivW x y).toInt = x.toInt.tdiv y.toInt := by
        unfold sdivW; apply BitVec.toInt_sdiv_of_ne_or_ne
        by_cases h1 : x = NICHE
        · right; intro h2; exact hB ⟨h1, (p1_iff y).2 (by rw [h2]; decide)⟩
        · left; exact h1
      have hV : arithIntD .div x.toInt y.toInt = some (sdivW x y).toInt := by
        simp only [arithIntD, y0', ite_false]; rw [← hq]; exact clampD_some _ (toInt_bounds _)
      rw [hV]
      by_cases hN : sdivW x y = NICHE
      · have hN' := (niche_iff _).1 hN
        rw [hq] at hN'
        obtain ⟨hxm, hb2⟩ := quot_min bx.1 bx.2 hN'
        have h2 : big = false := by cases big with | false => rfl | true => have := hb rfl; omega
        rw [show (sdivW x y).toInt = MINI by rw [hN]; exact toInt_niche, h2]
        exact div_min_ok kl aw nz nm g x y _ s (hK hxm) y0 (fun h => hB ⟨(niche_iff x).2 hxm, h⟩) rfl (eq_true hN) h9 h10
      · exact div_val_ok kl aw nz nm big g x y _ s y0 hB rfl hN h9 h10

omit [Att] in
theorem core_mod_ok (kl : K) (aw nz nm big : Bool) (g : G) (x y : W) (s : St)
    (hz : nz = true → y.toInt ≠ 0) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    CoreOk (core .mod kl aw nz nm big g) aw (arithIntD .mod x.toInt y.toInt) s := by
  by_cases y0 : y = 0#64
  · have y0' := (zero_iff y).1 y0
    have : nz = false := by cases nz <;> simp_all
    subst this
    rw [show arithIntD .mod x.toInt y.toInt = none by simp [arithIntD, y0']]
    cases aw <;> simp [CoreOk, WP, core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, immW_zero, h9, h10, y0] <;> exact rp_unit _ rfl (by simp)
  · have hV := core_as .mod x y
    have y0b : (y != 0) = true := by simpa using y0
    simp only [okA, y0b, ite_true, valA] at hV
    rw [hV, ← sub_sdiv_mul]
    have hN : ¬ (x - sdivW x y * y).toInt = -(2 ^ 63) := by
      rw [← niche_iff]; unfold sdivW; rw [sub_sdiv_mul, srem_eq_niche]; exact fun h => y0 h.1
    show CoreOk _ _ (some (x - sdivW x y * y).toInt) _
    generalize hw : x - sdivW x y * y = w at hN ⊢
    cases aw <;> cases nz <;>
      simp [CoreOk, WP, core, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, immW_zero, h9, h10, y0, hw] <;> exact rp_val _ rfl hN

/-! ## 片方の項が `!_` の道 -/

omit [Att] in
theorem passF_ok (aw : Bool) (k : K) (left : Bool) (x f : W) (s : St) (hp : pre k x) (h0 : s.r 0 = x)
    (hf : k = .pair → s.r (if left then 16 else 17) = f) :
    WP (passF aw k left) 0 s (aw = false ∧ decK k x f = some MINI) (fun k' t => k' = 0 ∧ t.m = s.m ∧ RP aw (decK k x f) (t.r 0) (t.r 17)) := by
  by_cases hn : x = NICHE
  · have hm : x.toInt = MINI := (niche_iff x).1 hn
    have hn' := eq_true hn
    cases k
    · exact absurd hn hp
    · have : decK .may x f = none := by simp [decK, decode, hn]
      rw [this]
      cases aw <;> cases left <;> simp [WP, passF, ex, actH, actJ, stepJ, step, St.set, h0] <;> exact rp_unit _ hn (by simp)
    · have : decK .w1 x f = some MINI := by simp [decK, hm]
      rw [this]
      cases aw <;> cases left <;> simp [WP, passF, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h0, hn'] <;> exact rp_min hn rfl
    · have hf := hf rfl
      by_cases hz : f = 0#64
      · have : decK .pair x f = none := by simp [decK, decodeP, hn, hz]
        rw [this]
        cases aw <;> cases left <;> simp at hf <;> simp [WP, passF, ex, actH, actJ, stepJ, step, St.set, h0, hf, hz] <;> exact rp_unit _ hn (by simp [hf, hz])
      · have : decK .pair x f = some MINI := by simp only [decK, decodeP]; rw [ite_eq_left hn]; exact ite_eq_right hz
        rw [this]
        cases aw <;> cases left <;> simp at hf <;> simp [WP, passF, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h0, hf, hz, hn'] <;>
          (simp only [RP, decodeP, ite_true]; rw [ite_eq_left hn, ite_eq_right (by simpa [hf] using hz)])
  · have hn' := mt (niche_iff x).2 hn
    have : decK k x f = some x.toInt := by cases k <;> simp [decK, decode, decodeP, hn]
    rw [this]
    cases k <;> cases aw <;> cases left <;> simp at hf <;>
      (try by_cases hz : f = 0#64) <;> simp [WP, passF, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h0, *] <;> exact rp_val _ rfl hn'

omit [Att] in
/-- 印だけを見て飛ぶ 1 命令・写しの 1 命令 -/
theorem wp_mov0 {oth : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (hq : ∀ t, t.r 0 = s.r oth → t.m = s.m → t.r 16 = s.r 16 → t.r 17 = s.r 17 → Q 0 t) :
    WP [h (.mov 0 oth)] 0 s T Q := by
  simp only [WP, ex, actH, actJ, stepJ, step, h]
  exact hq _ (by simp [St.set]) (by simp [St.set]) (by simp [St.set]) (by simp [St.set])
omit [Att] in
theorem wp_b {t : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (hq : Q (t - 1) s) : WP [h (.b t)] 0 s T Q := hq

omit [Att] in
theorem blk_absent {src oth fl : Nat} {pr : Bool} {p : List H} {n : Nat} {s : St} {T : Prop} {P : St → Prop}
    (h13 : s.r 13 = NICHE) (hs : s.r src = NICHE) (hf : pr = true → s.r fl = 0)
    (hp : ∀ s', s'.r 0 = s.r oth → s'.m = s.m → s'.r 16 = s.r 16 → s'.r 17 = s.r 17 → WP p 0 s' T (fun k t => k = 0 ∧ P t)) :
    WP (blk src oth fl pr p n) 0 s T (fun k t => k = n ∧ P t) := by
  unfold blk
  apply WP.append
  have e : (s.r src = s.r 13) = True := by rw [hs, h13]; simp
  simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, Cond.holds, e]
  generalize hS : St.mk _ _ _ _ _ _ _ _ _ _ = S
  have hr : S.r = s.r := by rw [← hS]
  have hm : S.m = s.m := by rw [← hS]
  apply WP.append
  have : WP (if pr = true then [H.j (J.cbnz fl (p.length + 3))] else []) 0 S T (fun k t => k = 0 ∧ t = S) := by
    cases pr
    · simp [WP, ex]
    · simp [WP, ex, actH, actJ, hr, hf rfl]
  refine WP.mono this id ?_
  rintro k t ⟨rfl, rfl⟩
  refine WP.append (a := [h (.mov 0 oth)]) ?_
  refine wp_mov0 fun t h0 hm' h16 h17 => ?_
  apply WP.append
  refine WP.mono (hp t (by rw [h0, hr]) (by rw [hm', hm]) (by rw [h16, hr]) (by rw [h17, hr])) id ?_
  rintro k t ⟨rfl, ht⟩
  exact wp_b ⟨by omega, ht⟩

omit [Att] in
theorem blk_present {src oth fl : Nat} {pr : Bool} {p : List H} {n : Nat} {s : St} {T : Prop}
    (h13 : s.r 13 = NICHE) (hs : s.r src ≠ NICHE ∨ (pr = true ∧ s.r fl ≠ 0)) :
    WP (blk src oth fl pr p n) 0 s T (fun k t => k = 0 ∧ t.r = s.r ∧ t.m = s.m) := by
  unfold blk
  apply WP.append
  by_cases e : s.r src = NICHE
  · obtain ⟨rfl, h2⟩ : pr = true ∧ s.r fl ≠ 0 := by rcases hs with h | h; exact absurd e h; exact h
    have e' : (s.r src = s.r 13) = True := by rw [e, h13]; simp
    simp only [ite_true]
    simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, Cond.holds, e']
    rw [ite_eq_right (show ¬ s.r fl = 0#64 from h2)]
    exact WP.skip (by simp) ⟨rfl, rfl, rfl⟩
  · have e' : (s.r src = s.r 13) = False := by rw [h13]; simp [e]
    simp [WP, ex, actH, actJ, stepJ, step, St.flagsSub, Cond.holds, e']
    exact WP.skip (by cases pr <;> simp <;> omega) ⟨rfl, rfl, rfl⟩

/-! ## 演算の尾 -/

omit [Att] in
/-- 演算の前提: 値である項について、`core` が正しい -/
theorem tail_ok (o : AOp) (kl kr : K) (ul ur : Bool) (aw nz nm big : Bool) (g : G) (x fx y fy : W) (s : St)
    (ul1 : ul = true → isU kl = true) (ur1 : ur = true → isU kr = true) (ul0 : ul = false → present kl x fx = true) (ur0 : ur = false → present kr y fy = true)
    (pl : pre kl x) (pr : pre kr y) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (h16 : kl = .pair → s.r 16 = fx) (h17 : kr = .pair → s.r 17 = fy)
    (hc : present kl x fx = true → present kr y fy = true → ∀ s', s'.r 9 = x → s'.r 10 = y →
      CoreOk (core o kl aw nz nm big g) aw (arithIntD o x.toInt y.toInt) s') :
    CoreOk (tailP o kl kr ul ur aw nz nm big g) aw (arithD o (decK kl x fx) (decK kr y fy)) s := by
  unfold tailP CoreOk
  generalize hC : core o kl aw nz nm big g = C at hc ⊢
  simp only []
  -- 頭の `movz x13`
  apply WP.append
  have h0 : WP (if (ul || ur) = true then [h (.movz 13)] else []) 0 s (aw = false ∧ arithD o (decK kl x fx) (decK kr y fy) = some MINI)
      (fun k t => k = 0 ∧ t.m = s.m ∧ t.r 9 = x ∧ t.r 10 = y ∧ t.r 16 = s.r 16 ∧ t.r 17 = s.r 17 ∧ ((ul || ur) = true → t.r 13 = NICHE)) := by
    cases hu : (ul || ur)
    · simp [WP, ex, h9, h10]
    · simp [WP, ex, actH, actJ, stepJ, step, St.set, h9, h10]
  refine WP.mono h0 id ?_
  rintro k t ⟨rfl, tm, t9, t10, t16, t17, t13⟩
  apply WP.append
  have absK : ∀ {k : K} {x f : W}, pre k x → present k x f = false → isU k = true ∧ x = NICHE ∧ (k = .pair → f = 0) := by
    intro k x f hp ha
    cases k <;> simp [present, pre, isU] at hp ha ⊢ <;> exact ha
  have preK : ∀ {k : K} {x f : W}, pre k x → present k x f = true → x ≠ NICHE ∨ (decide (k = .pair) = true ∧ f ≠ 0) ∨ isU k = false := by
    intro k x f hp ha
    cases k <;> simp [present, pre, isU] at hp ha ⊢ <;> exact ha
  cases hpl : present kl x fx
  · -- 左が無い
    obtain ⟨-, xn, fz⟩ := absK pl hpl
    have ut : ul = true := by cases hq : ul with | true => rfl | false => rw [ul0 hq] at hpl; cases hpl
    have hV : arithD o (decK kl x fx) (decK kr y fy) = decK kr y fy := by
      rw [decK_eq kl x fx pl, hpl]; simp only [Bool.false_eq_true, ite_false]; cases decK kr y fy <;> rfl
    rw [hV]
    subst ut; simp only [ite_true]
    refine WP.mono (blk_absent (P := fun t' => t'.m = s.m ∧ RP aw (decK kr y fy) (t'.r 0) (t'.r 17)) (t13 (by simp [*])) (by rw [t9, xn]) ?_ ?_) id ?_
    · intro hp; have hp := of_decide_eq_true hp; rw [t16, h16 hp]; exact fz hp
    · intro s' e0 em e16 e17
      refine WP.mono (passF_ok aw kr false y fy s' pr (by rw [e0, t10]) (fun hk => by simp; rw [e17, t17]; exact h17 hk)) id ?_
      rintro k t' ⟨rfl, a, b⟩; exact ⟨rfl, by rw [a, em, tm], b⟩
    · rintro k t' ⟨rfl, a, b⟩
      exact WP.skip (k := 0) (by simp) ⟨rfl, a, b⟩
  · -- 左は在る
    have hL : WP (if ul = true then blk 9 10 16 (decide (kl = .pair)) (passF aw kr false)
          ((if ur = true then blk 10 9 17 (decide (kr = .pair)) (passF aw kl true) C.length else []).length + C.length) else []) 0 t
        (aw = false ∧ arithD o (decK kl x fx) (decK kr y fy) = some MINI) (fun k t' => k = 0 ∧ t'.r = t.r ∧ t'.m = t.m) := by
      cases ul
      · simp [WP, ex]
      · simp only [ite_true]
        refine blk_present (t13 (by simp [*])) ?_
        rcases preK pl hpl with h | ⟨h1, h2⟩ | h
        · left; rw [t9]; exact h
        · right; exact ⟨h1, by rw [t16, h16 (of_decide_eq_true h1)]; exact h2⟩
        · rw [ul1 rfl] at h; cases h
    refine WP.mono hL id ?_
    rintro k t' ⟨rfl, er, em⟩
    apply WP.append
    cases hpr : present kr y fy
    · obtain ⟨-, yn, fz⟩ := absK pr hpr
      have ut : ur = true := by cases hq : ur with | true => rfl | false => rw [ur0 hq] at hpr; cases hpr
      have hV : arithD o (decK kl x fx) (decK kr y fy) = decK kl x fx := by
        rw [decK_eq kr y fy pr, hpr]; simp only [Bool.false_eq_true, ite_false]; cases decK kl x fx <;> rfl
      rw [hV]; subst ut; simp only [ite_true]
      refine WP.mono (blk_absent (P := fun t' => t'.m = s.m ∧ RP aw (decK kl x fx) (t'.r 0) (t'.r 17)) (by rw [er]; exact t13 (by simp [*])) (by rw [er, t10, yn]) ?_ ?_) id ?_
      · intro hp; have hp := of_decide_eq_true hp; rw [er, t17, h17 hp]; exact fz hp
      · intro s' e0 em' e16 e17
        refine WP.mono (passF_ok aw kl true x fx s' pl (by rw [e0, er, t9]) (fun hk => by simp; rw [e16, er, t16]; exact h16 hk)) id ?_
        rintro k t'' ⟨rfl, a, b⟩; exact ⟨rfl, by rw [a, em', em, tm], b⟩
      · rintro k t'' ⟨rfl, a, b⟩
        exact WP.skip (k := 0) (by simp) ⟨rfl, a, b⟩
    · have hR : WP (if ur = true then blk 10 9 17 (decide (kr = .pair)) (passF aw kl true) C.length else []) 0 t'
          (aw = false ∧ arithD o (decK kl x fx) (decK kr y fy) = some MINI) (fun k t'' => k = 0 ∧ t''.r = t'.r ∧ t''.m = t'.m) := by
        cases ur
        · simp [WP, ex]
        · simp only [ite_true]
          refine blk_present (by rw [er]; exact t13 (by simp [*])) ?_
          rcases preK pr hpr with h | ⟨h1, h2⟩ | h
          · left; rw [er, t10]; exact h
          · right; exact ⟨h1, by rw [er, t17, h17 (of_decide_eq_true h1)]; exact h2⟩
          · rw [ur1 rfl] at h; cases h
      refine WP.mono hR id ?_
      rintro k t'' ⟨rfl, er', em'⟩
      have hV : arithD o (decK kl x fx) (decK kr y fy) = arithIntD o x.toInt y.toInt := by
        rw [decK_eq kl x fx pl, decK_eq kr y fy pr, hpl, hpr]; rfl
      rw [hV]
      refine WP.mono (hc hpl hpr t'' (by rw [er', er, t9]) (by rw [er', er, t10])) id ?_
      rintro k u ⟨rfl, a, b⟩; exact ⟨rfl, by rw [a, em', em, tm], b⟩

/-! ## 式の意味と、範囲の見積もりの正しさ -/

/-- 演算か(共通部分式として預けるのは、演算だけ) -/
def isOp : E → Bool
  | .op _ _ _ => true
  | _ => false

/-- 実引数の数 -/
def lenA : E → Nat
  | .acons _ r => lenA r + 1
  | _ => 0

/-- 読む読まないに依らない整い: 字面は 0 以上で値域の中、名前は枠 `base` より前 -/
def stA (base : Nat) : E → Prop
  | .lit n => 0 ≤ n ∧ n ≤ M
  | .var k => k < base
  | .neg a => stA base a
  | .op _ l r | .cmp _ l r | .neV l r | .sel l r | .alt l r | .acons l r => stA base l ∧ stA base r
  | .ch3 _ _ a b e => stA base a ∧ stA base b ∧ stA base e
  | .callN _ as => stA base as
  | .sh _ _ e | .rf _ _ e => stA base e
  | .anil => True

mutual
/-- 扱う式(字面は 0 以上で値域の中、名前は枠 `base` より前、呼びは実引数 8 個までで、約束の中) -/
def wfA (base : Nat) (m : Nat → W) : E → Prop
  | .lit n => 0 ≤ n ∧ n ≤ M
  | .var k => k < base
  | .neg a => wfA base m a
  | .op _ l r => wfA base m l ∧ wfA base m r
  | .callN f as => wfL base m as ∧ lenA as ≤ 8 ∧ ∀ vs, semA m as = some vs → Env.Dom f vs
  | .cmp _ l r | .neV l r => wfA base m l ∧ wfA base m r
  | .ch3 _ _ a b e => wfA base m a ∧ wfA base m b ∧ wfA base m e
  | .sel c v => wfA base m c ∧ stA base v ∧ ((semE m c).isSome = true → wfA base m v)
  | .alt a b => wfA base m a ∧ stA base b ∧ ((semE m a).isSome = false → wfA base m b)
  | .sh _ _ e | .rf _ _ e => isOp e = true ∧ wfA base m e
  | _ => False
def wfL (base : Nat) (m : Nat → W) : E → Prop
  | .acons a r => wfA base m a ∧ wfL base m r
  | .anil => True
  | _ => False
end

/-- 呼び先の答えの読み: 対で返す関数は対、1 語で返して `!_` にならない関数は印のビット列も最小値、ほかは `NICHE` が `!_` -/
def AnsK (f : Nat) (v : Option Int) (x fl : W) : Prop :=
  if Att.pr f then decodeP x fl = v else if Att.w1 f then v = some x.toInt else decode x = v

/-- 呼び先の約束: 性質の表が正しく、呼びは約束どおりに答える(呼ぶ側の枠を壊さない。罠で止まるのは `Bad` の時だけ) -/
class EnvOk : Prop where
  rm : ∀ f vs, Env.Dom f vs → Att.rm f = false → ∃ z, Env.Φ f vs = some z
  rg : ∀ f vs z, Env.Dom f vs → Env.Φ f vs = some z → ∃ r, Att.rg f = some r ∧ r.1 ≤ z ∧ z ≤ r.2
  bd : ∀ f r, Att.rg f = some r → MINI ≤ r.1 ∧ r.1 ≤ M ∧ MINI ≤ r.2 ∧ r.2 ≤ M
  call : ∀ f vs (s : St), Env.Dom f vs → (∀ i (h : i < vs.length), (s.r i).toInt = vs[i]) →
    match Env.K f s with
    | none => Env.Bad f vs
    | some t => t.m = s.m ∧ AnsK f (Env.Φ f vs) (t.r 0) (t.r 17)

variable [EnvOk]

omit [Att] [Env] [EnvOk] in
theorem clampD_in {z v : Int} (h : clampD z = some v) : v = z ∧ MINI ≤ v ∧ v ≤ M := by
  unfold clampD at h; split at h
  · cases h; rename_i h; exact ⟨rfl, h⟩
  · cases h
omit [Att] [Env] [EnvOk] in
theorem clampD_eq {z : Int} (h : MINI ≤ z ∧ z ≤ M) : clampD z = some z := by unfold clampD; exact ite_eq_left h

omit [Att] [Env] [EnvOk] in
theorem arithIntD_in {o : AOp} {a b v : Int} (h : arithIntD o a b = some v) : MINI ≤ v ∧ v ≤ M := by
  cases o <;> simp only [arithIntD] at h
  · exact (clampD_in h).2
  · exact (clampD_in h).2
  · exact (clampD_in h).2
  · split at h; cases h; exact (clampD_in h).2
  · split at h; cases h; exact (clampD_in h).2

/-- 範囲の文脈が、枠の名前の値と合う -/
def GSP (base : Nat) (m : Nat → W) (Γ : Ctx) : Prop :=
  ∀ k, k < base → ∀ r, Γ k = some r → MINI ≤ r.1 ∧ r.1 ≤ (m k).toInt ∧ (m k).toInt ≤ r.2 ∧ r.2 ≤ M
omit [Att] [Env] [EnvOk] in
theorem GSP.congr {base : Nat} {m m' : Nat → W} {Γ : Ctx} (hΓ : GSP base m Γ) (h : ∀ i, i < base → m' i = m i) : GSP base m' Γ := by
  intro k hk r hr; rw [h k hk]; exact hΓ k hk r hr
omit [Att] [Env] [EnvOk] in
theorem GSP.empty (base : Nat) (m : Nat → W) : GSP base m (fun _ => none) := by intro k _ r h; cases h

theorem semE_in {m : Nat → W} {base : Nat} {e : E} (hw : wfA base m e) {z : Int} (h : semE m e = some z) : MINI ≤ z ∧ z ≤ M := by
  induction e generalizing z with
  | lit n => simp only [semE] at h; cases h; have := hw.1; have := hw.2; unfold MINI; omega
  | var k => simp only [semE] at h; cases h; have := toInt_bounds (m k); unfold MINI M; omega
  | neg a ih =>
    simp only [semE] at h; cases ha : semE m a with
    | none => rw [ha] at h; cases h
    | some y => rw [ha] at h; exact (clampD_in h).2
  | op o l r ihl ihr =>
    simp only [semE] at h
    cases hl : semE m l with
    | none => cases hr : semE m r with
      | none => rw [hl, hr] at h; cases h
      | some b => rw [hl, hr] at h; cases h; exact ihr hw.2 hr
    | some a => cases hr : semE m r with
      | none => rw [hl, hr] at h; cases h; exact ihl hw.1 hl
      | some b => rw [hl, hr] at h; exact arithIntD_in h
  | callN f as _ =>
    simp only [semE] at h
    cases ha : semA m as with
    | none => rw [ha] at h; cases h
    | some vs =>
      rw [ha] at h
      obtain ⟨r, hr, h1, h2⟩ := EnvOk.rg f vs z (hw.2.2 vs ha) h
      have := EnvOk.bd f r hr; omega
  | cmp c l r ihl _ =>
    simp only [semE] at h; split at h
    · exact ihl hw.1 h
    · cases h
  | neV l r ihl ihr =>
    simp only [semE] at h; split at h
    · split at h
      · exact ihl hw.1 h
      · exact ihr hw.2 h
    · cases h
  | ch3 c1 c2 a b e _ ihb _ =>
    simp only [semE] at h; split at h
    · exact ihb hw.2.1 h
    · cases h
  | sel c v _ ihv =>
    simp only [semE] at h; split at h
    · rename_i hc; exact ihv (hw.2.2 hc) h
    · cases h
  | alt a b iha ihb =>
    simp only [semE] at h; split at h
    · exact iha hw.1 h
    · rename_i ha; exact ihb (hw.2.2 (by simpa using ha)) h
  | sh k q e ih => exact ih hw.2 h
  | rf k q e ih => exact ih hw.2 h
  | _ => exact absurd hw (by simp [wfA])

/-! 積と商は、範囲の 4 つの角の間 -/

omit [Att] [Env] [EnvOk] in
theorem mul_corner {a b : Int × Int} {x y : Int} (hx : a.1 ≤ x ∧ x ≤ a.2) (hy : b.1 ≤ y ∧ y ≤ b.2) :
    mn4 (· * ·) a b ≤ x * y ∧ x * y ≤ mx4 (· * ·) a b := by
  have one : ∀ {p q u v : Int}, p ≤ u → u ≤ q → min (p * v) (q * v) ≤ u * v ∧ u * v ≤ max (p * v) (q * v) := by
    intro p q u v h1 h2
    rcases Int.le_total 0 v with hv | hv
    · have := Int.mul_le_mul_of_nonneg_right h1 hv; have := Int.mul_le_mul_of_nonneg_right h2 hv; omega
    · have := Int.mul_le_mul_of_nonpos_right h1 hv; have := Int.mul_le_mul_of_nonpos_right h2 hv; omega
  have h1 := one (v := y) hx.1 hx.2
  have h2 := one (v := a.1) hy.1 hy.2
  have h3 := one (v := a.2) hy.1 hy.2
  rw [Int.mul_comm b.1, Int.mul_comm b.2, Int.mul_comm y] at h2 h3
  simp only [mn4, mx4]; omega

omit [Att] [Env] [EnvOk] in
theorem tdiv_nat (a b : Nat) : (a : Int).tdiv (b : Int) = ((a / b : Nat) : Int) := rfl

omit [Att] [Env] [EnvOk] in
/-- 割る数の符号が決まっていれば、割る数について単調(割られる数の符号ごと) -/
theorem tdiv_between_r {x p q y : Int} (h1 : p ≤ y) (h2 : y ≤ q) (h0 : ¬ (p ≤ 0 ∧ 0 ≤ q)) :
    min (x.tdiv p) (x.tdiv q) ≤ x.tdiv y ∧ x.tdiv y ≤ max (x.tdiv p) (x.tdiv q) := by
  have pos : ∀ {n s t : Nat}, 0 < s → s ≤ t → ((n / t : Nat) : Int) ≤ ((n / s : Nat) : Int) := by
    intro n s t hs hst; exact Int.ofNat_le.2 (Nat.div_le_div_left hst hs)
  have dec : ∀ z : Int, ∃ n : Nat, z = n ∨ z = -(n : Int) := fun z => ⟨z.natAbs, by omega⟩
  obtain ⟨n, hn⟩ := dec x
  rcases Int.lt_or_lt_of_ne (show p ≠ 0 by omega) with hp | hp
  · obtain ⟨p', rfl⟩ : ∃ n : Nat, p = -(n : Int) := ⟨p.natAbs, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ n : Nat, y = -(n : Int) := ⟨y.natAbs, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ n : Nat, q = -(n : Int) := ⟨q.natAbs, by omega⟩
    have a1 := pos (n := n) (s := y') (t := p') (by omega) (by omega)
    have a2 := pos (n := n) (s := q') (t := y') (by omega) (by omega)
    rcases hn with rfl | rfl <;> simp only [Int.tdiv_neg, Int.neg_tdiv, tdiv_nat] <;> omega
  · obtain ⟨p', rfl⟩ : ∃ n : Nat, p = (n : Int) := ⟨p.natAbs, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ n : Nat, y = (n : Int) := ⟨y.natAbs, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ n : Nat, q = (n : Int) := ⟨q.natAbs, by omega⟩
    have a1 := pos (n := n) (s := y') (t := q') (by omega) (by omega)
    have a2 := pos (n := n) (s := p') (t := y') (by omega) (by omega)
    rcases hn with rfl | rfl <;> simp only [Int.neg_tdiv, tdiv_nat] <;> omega

omit [Att] [Env] [EnvOk] in
theorem tdiv_mono {c a b : Int} (hc : 0 < c) (h : a ≤ b) : a.tdiv c ≤ b.tdiv c := Int.tdiv_le_tdiv hc h

omit [Att] [Env] [EnvOk] in
theorem tdiv_corner {a b : Int × Int} {x y : Int} (hx : a.1 ≤ x ∧ x ≤ a.2) (hy : b.1 ≤ y ∧ y ≤ b.2) (h0 : ¬ (b.1 ≤ 0 ∧ 0 ≤ b.2)) :
    mn4 Int.tdiv a b ≤ x.tdiv y ∧ x.tdiv y ≤ mx4 Int.tdiv a b := by
  have h2 := tdiv_between_r (x := a.1) hy.1 hy.2 h0
  have h3 := tdiv_between_r (x := a.2) hy.1 hy.2 h0
  have h1 : min (a.1.tdiv y) (a.2.tdiv y) ≤ x.tdiv y ∧ x.tdiv y ≤ max (a.1.tdiv y) (a.2.tdiv y) := by
    rcases Int.lt_or_lt_of_ne (show y ≠ 0 by omega) with hv | hv
    · have e : ∀ z : Int, z.tdiv y = -(z.tdiv (-y)) := fun z => by rw [Int.tdiv_neg]; omega
      have := tdiv_mono (c := -y) (by omega) hx.1; have := tdiv_mono (c := -y) (by omega) hx.2
      rw [e x, e a.1, e a.2]; omega
    · have := tdiv_mono hv hx.1; have := tdiv_mono hv hx.2; omega
  simp only [mn4, mx4]; omega

omit [Att] [Env] [EnvOk] in
/-- 余りの大きさと符号 -/
theorem tmod_facts (x y : Int) (h : y ≠ 0) : ∃ r : Int, x - x.tdiv y * y = r ∧ r.natAbs < y.natAbs ∧ r.natAbs ≤ x.natAbs ∧ (0 ≤ x → 0 ≤ r) ∧ (x ≤ 0 → r ≤ 0) := by
  refine ⟨x.tmod y, by rw [Int.tmod_def, Int.mul_comm], ?_, ?_, ?_, ?_⟩
  · rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
  · rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  · exact fun hx => Int.tmod_nonneg _ hx
  · intro hx
    have := Int.tmod_nonneg y (show 0 ≤ -x by omega)
    rw [Int.neg_tmod] at this; omega

omit [Att] [Env] [EnvOk] in
theorem sq_lo {x p q : Int} (h1 : p ≤ x) (h2 : x ≤ q) : (if p ≤ 0 ∧ 0 ≤ q then 0 else min (p * p) (q * q)) ≤ x * x := by
  split
  · rcases Int.le_total 0 x with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · rename_i hn
    by_cases hp : 0 < p
    · have := Int.mul_le_mul h1 h1 (by omega) (by omega : (0:Int) ≤ x); omega
    · have h3 : q < 0 := by omega
      have := Int.mul_le_mul (show -q ≤ -x by omega) (show -q ≤ -x by omega) (by omega) (by omega : (0:Int) ≤ -x)
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at this; omega

omit [Att] [Env] [EnvOk] in
theorem fit_some {lo hi : Int} {r : Int × Int} (h : fit lo hi = some r) : r = (lo, hi) ∧ MINI ≤ lo ∧ hi ≤ M := by
  unfold fit at h; split at h
  · cases h; rename_i h; exact ⟨rfl, h⟩
  · cases h

omit [Att] [Env] [EnvOk] in
/-- 演算の範囲 `rngOp` の正しさ -/
theorem rngOp_ok {o : AOp} {sq : Bool} {a b r : Int × Int} {x y : Int} (x1 : a.1 ≤ x) (x2 : x ≤ a.2) (y1 : b.1 ≤ y) (y2 : y ≤ b.2)
    (bx : MINI ≤ x ∧ x ≤ M) (by' : MINI ≤ y ∧ y ≤ M) (hsq : sq = true → x = y) (h : rngOp o sq (some a) (some b) = some r) :
    ∃ z, arithIntD o x y = some z ∧ r.1 ≤ z ∧ z ≤ r.2 := by
  simp only [rngOp] at h
  cases o <;> simp only at h
  · obtain ⟨rfl, f1, f2⟩ := fit_some h
    exact ⟨x + y, by simp only [arithIntD]; exact clampD_eq (by omega), by simp only; omega, by simp only; omega⟩
  · obtain ⟨rfl, f1, f2⟩ := fit_some h
    exact ⟨x - y, by simp only [arithIntD]; exact clampD_eq (by omega), by simp only; omega, by simp only; omega⟩
  · obtain ⟨rfl, f1, f2⟩ := fit_some h
    have hc := mul_corner ⟨x1, x2⟩ ⟨y1, y2⟩
    have hlo : mulLo (sq) a b ≤ x * y := by
      unfold mulLo; cases hs : sq
      · exact hc.1
      · simp only [ite_true]
        have hxy : x = y := hsq hs
        subst hxy
        exact sq_lo x1 x2
    exact ⟨x * y, by simp only [arithIntD]; exact clampD_eq (by omega), hlo, hc.2⟩
  · split at h
    · cases h
    · rename_i h0
      split at h
      · cases h
      · have hc := tdiv_corner ⟨x1, x2⟩ ⟨y1, y2⟩ h0
        have hy0 : y ≠ 0 := by omega
        split at h
        · obtain ⟨rfl, f1, f2⟩ := fit_some h
          exact ⟨x.tdiv y, by simp only [arithIntD, hy0, ite_false]; exact clampD_eq (by omega), by simp only; omega, by simp only; omega⟩
        · obtain ⟨rfl, f1, f2⟩ := fit_some h
          exact ⟨x.tdiv y, by simp only [arithIntD, hy0, ite_false]; exact clampD_eq (by omega), by simp only; omega, by simp only; omega⟩
  · split at h
    · cases h
    · rename_i h0
      have hy0 : y ≠ 0 := by omega
      obtain ⟨q, hq, q1, q2, q3, q4⟩ := tmod_facts x y hy0
      cases h
      refine ⟨q, by simp only [arithIntD, hy0, ite_false]; rw [hq]; exact clampD_eq (by unfold MINI M at *; omega), ?_, ?_⟩
      · simp only; split <;> omega
      · simp only; split <;> omega

omit [Att] [Env] [EnvOk] in
theorem cint_ok {e : E} {c : Int} (h : cint e = some c) : e = .lit c ∨ ∃ n, e = .neg (.lit n) ∧ c = -n := by
  unfold cint at h; split at h
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr ⟨_, rfl, rfl⟩
  · cases h
omit [Att] [EnvOk] in
theorem cint_sem {m : Nat → W} {base : Nat} {e : E} {c : Int} (hw : wfA base m e) (h : cint e = some c) : semE m e = some c ∧ -M ≤ c ∧ c ≤ M := by
  rcases cint_ok h with rfl | ⟨n, rfl, rfl⟩
  · have h1 : 0 ≤ c := hw.1
    exact ⟨rfl, by unfold M; omega, hw.2⟩
  · have h1 : 0 ≤ n := hw.1; have h2 : n ≤ M := hw.2
    exact ⟨by simp only [semE, negD]; exact clampD_eq (by unfold MINI M at *; omega), by unfold M at *; omega, by unfold M at *; omega⟩

omit [Att] [Env] [EnvOk] in
theorem un_l {a b : Option (Int × Int)} {r : Int × Int} {z : Int} (ha : a = some r) (h : r.1 ≤ z ∧ z ≤ r.2) : ∃ r', un a b = some r' ∧ r'.1 ≤ z ∧ z ≤ r'.2 := by
  subst ha; cases b
  · exact ⟨r, rfl, h⟩
  · exact ⟨_, rfl, by simp only; omega, by simp only; omega⟩
omit [Att] [Env] [EnvOk] in
theorem un_r {a b : Option (Int × Int)} {r : Int × Int} {z : Int} (hb : b = some r) (h : r.1 ≤ z ∧ z ≤ r.2) : ∃ r', un a b = some r' ∧ r'.1 ≤ z ∧ z ≤ r'.2 := by
  subst hb; cases a
  · exact ⟨r, rfl, h⟩
  · exact ⟨_, rfl, by simp only; omega, by simp only; omega⟩
def Bd (a : Option (Int × Int)) : Prop := ∀ r, a = some r → MINI ≤ r.1 ∧ r.1 ≤ M ∧ MINI ≤ r.2 ∧ r.2 ≤ M
omit [Att] [Env] [EnvOk] in
theorem un_bd {a b : Option (Int × Int)} (ha : Bd a) (hb : Bd b) : Bd (un a b) := by
  intro r h
  cases a with
  | none => exact hb r h
  | some p => cases b with
    | none => exact ha r h
    | some q => cases h; have := ha p rfl; have := hb q rfl; simp only; omega

omit [Att] [Env] [EnvOk] in
/-- 両方が値の時の範囲 -/
theorem vrA_ok {o : AOp} {a b : Int × Int} {x y z : Int} (ha : Bd (some a)) (hb : Bd (some b)) (hx : a.1 ≤ x ∧ x ≤ a.2) (hy : b.1 ≤ y ∧ y ≤ b.2)
    (h : arithIntD o x y = some z) : ∃ r, vrA o a b = some r ∧ r.1 ≤ z ∧ z ≤ r.2 := by
  have hc : ∀ {lo hi : Int}, clampD z = some z → lo ≤ z ∧ z ≤ hi → ∃ r, cl lo hi = some r ∧ r.1 ≤ z ∧ z ≤ r.2 := by
    intro lo hi h1 h2
    have := (clampD_in h1).2
    refine ⟨(max lo MINI, min hi M), ?_, by simp only; omega, by simp only; omega⟩
    unfold cl; exact ite_eq_left (by omega)
  have ba := ha a rfl; have bb := hb b rfl
  cases o <;> simp only [arithIntD] at h
  · have h' := clampD_in h; exact hc (clampD_eq h'.2) (by omega)
  · have h' := clampD_in h; exact hc (clampD_eq h'.2) (by omega)
  · have h' := clampD_in h; have := mul_corner hx hy; exact hc (clampD_eq h'.2) (by omega)
  · split at h
    · cases h
    · rename_i hy0
      have h' := clampD_in h
      have hq : (x.tdiv y).natAbs = x.natAbs / y.natAbs := Int.natAbs_tdiv _ _
      have hq1 := Nat.div_le_self x.natAbs y.natAbs
      have hq2 : 2 ≤ y.natAbs → (x.tdiv y).natAbs ≤ x.natAbs / 2 := fun h2 => by rw [hq]; exact Nat.div_le_div_left h2 (by omega)
      rw [← h'.1] at hq hq2
      simp only [vrA]
      rw [ite_eq_right (show ¬ (b.1 = 0 ∧ b.2 = 0) by omega)]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only; split
        · exact h'.2.1
        · rename_i hn
          have : y.natAbs < 2 → a.1 ≠ MINI := by intro h2 h3; exact hn ⟨h3, by omega, by omega⟩
          by_cases h2 : 2 ≤ y.natAbs
          · have := hq2 h2; unfold MINI M at *; omega
          · have := this (by omega); unfold MINI M at *; omega
      · simp only; omega
  · split at h
    · cases h
    · rename_i hy0
      have h' := clampD_in h
      obtain ⟨q, hq, q1, q2, q3, q4⟩ := tmod_facts x y hy0
      rw [hq] at h'
      simp only [vrA]
      rw [ite_eq_right (show ¬ (b.1 = 0 ∧ b.2 = 0) by omega)]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only; split <;> omega
      · simp only; split <;> omega

omit [Att] [Env] [EnvOk] in
theorem vrA_bd {o : AOp} {a b : Int × Int} (ha : Bd (some a)) (hb : Bd (some b)) : Bd (vrA o a b) := by
  have ba := ha a rfl; have bb := hb b rfl
  have hc : ∀ {lo hi : Int}, Bd (cl lo hi) := by
    intro lo hi r h; unfold cl at h; split at h
    · cases h; simp only; unfold MINI M at *; omega
    · cases h
  cases o <;> simp only [vrA]
  · exact hc
  · exact hc
  · exact hc
  · split
    · intro r h; cases h
    · intro r h; cases h; simp only; split <;> unfold MINI M at * <;> omega
  · split
    · intro r h; cases h
    · intro r h; cases h; simp only; split <;> split <;> unfold MINI M at * <;> omega

omit [Att] [EnvOk] in
theorem wf_st {m : Nat → W} {base : Nat} (e : E) : (wfA base m e → stA base e) ∧ (wfL base m e → stA base e) := by
  induction e with
  | lit n => exact ⟨id, fun h => h.elim⟩
  | var k => exact ⟨id, fun h => h.elim⟩
  | neg a ih => exact ⟨ih.1, fun h => h.elim⟩
  | op o l r ihl ihr => exact ⟨fun h => ⟨ihl.1 h.1, ihr.1 h.2⟩, fun h => h.elim⟩
  | cmp c l r ihl ihr => exact ⟨fun h => ⟨ihl.1 h.1, ihr.1 h.2⟩, fun h => h.elim⟩
  | neV l r ihl ihr => exact ⟨fun h => ⟨ihl.1 h.1, ihr.1 h.2⟩, fun h => h.elim⟩
  | ch3 c1 c2 a b e iha ihb ihe => exact ⟨fun h => ⟨iha.1 h.1, ihb.1 h.2.1, ihe.1 h.2.2⟩, fun h => h.elim⟩
  | sel c v ihc _ => exact ⟨fun h => ⟨ihc.1 h.1, h.2.1⟩, fun h => h.elim⟩
  | alt a b iha _ => exact ⟨fun h => ⟨iha.1 h.1, h.2.1⟩, fun h => h.elim⟩
  | callN f as ih => exact ⟨fun h => ih.2 h.1, fun h => h.elim⟩
  | acons a r iha ihr => exact ⟨fun h => h.elim, fun h => ⟨iha.1 h.1, ihr.2 h.2⟩⟩
  | anil => exact ⟨fun h => h.elim, id⟩
  | sh k q e ih => exact ⟨fun h => ih.1 h.2, fun h => h.elim⟩
  | rf k q e ih => exact ⟨fun h => ih.1 h.2, fun h => h.elim⟩

theorem an_bd {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : stA base e) : Bd (an Γ e).1 := by
  induction e with
  | lit n => intro r h; simp only [an] at h; cases h; have := hw.1; have := hw.2; simp only; unfold MINI M at *; omega
  | var k =>
    intro r h; simp only [an] at h; cases h
    cases hg : Γ k with
    | none => simp only [Option.getD_none]; unfold MINI M; omega
    | some q => have := hΓ k hw q hg; simp only [Option.getD_some]; omega
  | neg a ih =>
    intro r h; simp only [an] at h
    cases ha : (an Γ a).1 with
    | none => rw [ha] at h; cases h
    | some p =>
      have := ih hw p ha
      rw [ha] at h; simp only at h; split at h
      · cases h
      · cases h; simp only; unfold MINI M at *; omega
  | op o l r ihl ihr =>
    have h1 := ihl hw.1; have h2 := ihr hw.2
    simp only [an]
    cases hl : (an Γ l).1 with
    | none => simp only; exact h2
    | some a => cases hr : (an Γ r).1 with
      | none => simp only; rw [← hl]; exact h1
      | some b =>
        rw [hl] at h1; rw [hr] at h2
        have h3 := vrA_bd (o := o) h1 h2
        simp only
        cases (an Γ l).2 <;> cases (an Γ r).2 <;> simp only [ite_true, ite_false, Bool.false_eq_true]
        · exact h3
        · exact un_bd h3 h1
        · exact un_bd h3 h2
        · exact un_bd (un_bd h3 h1) h2
  | callN f as _ => exact fun r h => EnvOk.bd f r h
  | cmp c l r ihl _ => intro q h; simp only [an] at h; exact ihl hw.1 q h
  | neV l r ihl ihr => simp only [an]; exact un_bd (ihl hw.1) (ihr hw.2)
  | ch3 c1 c2 a b e iha ihb ihe => simp only [an]; exact un_bd (un_bd (iha hw.1) (ihb hw.2.1)) (ihe hw.2.2)
  | sel c v _ ihv => intro q h; simp only [an] at h; exact ihv hw.2 q h
  | alt a b iha ihb =>
    simp only [an]; cases (an Γ a).2
    · exact iha hw.1
    · exact un_bd (iha hw.1) (ihb hw.2)
  | acons a r _ _ => intro q h; cases h
  | anil => intro q h; cases h
  | sh k q e ih => exact fun r h => ih hw r h
  | rf k q e ih => exact fun r h => ih hw r h

/-- 範囲の見積もりの正しさ(`rng` が答えた式は必ず値で範囲の中。`an` の範囲と、`!_` になりうるかの見分け。実引数の並びは、なりえなければ全部が値) -/
theorem both_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) (e : E) :
    (wfA base m e → (∀ r, rng Γ e = some r → ∃ z, semE m e = some z ∧ r.1 ≤ z ∧ z ≤ r.2) ∧
      (∀ z, semE m e = some z → ∃ r, (an Γ e).1 = some r ∧ r.1 ≤ z ∧ z ≤ r.2) ∧ ((an Γ e).2 = false → ∃ z, semE m e = some z)) ∧
    (wfL base m e → (an Γ e).2 = false → ∃ vs, semA m e = some vs) := by
  have rc : ∀ (e : E), rng Γ e = rngCall (an Γ e).2 (an Γ e).1 →
      (∀ z, semE m e = some z → ∃ r, (an Γ e).1 = some r ∧ r.1 ≤ z ∧ z ≤ r.2) → ((an Γ e).2 = false → ∃ z, semE m e = some z) →
      (∀ r, rng Γ e = some r → ∃ z, semE m e = some z ∧ r.1 ≤ z ∧ z ≤ r.2) ∧
      (∀ z, semE m e = some z → ∃ r, (an Γ e).1 = some r ∧ r.1 ≤ z ∧ z ≤ r.2) ∧ ((an Γ e).2 = false → ∃ z, semE m e = some z) := by
    intro e he h1 h2
    refine ⟨fun r h => ?_, h1, h2⟩
    rw [he] at h
    cases hm : (an Γ e).2
    · obtain ⟨z, hz⟩ := h2 hm
      obtain ⟨p, hp, p1⟩ := h1 z hz
      rw [hm, hp] at h; simp only [rngCall] at h; split at h
      · cases h
      · cases h; exact ⟨z, hz, p1⟩
    · rw [hm] at h; cases h
  induction e with
  | lit n =>
    refine ⟨fun hw => ⟨fun r h => ?_, fun z h => ?_, fun _ => ⟨n, rfl⟩⟩, fun hw => hw.elim⟩
    · simp only [rng] at h; cases h; exact ⟨n, rfl, Int.le_refl _, Int.le_refl _⟩
    · simp only [semE] at h; cases h; exact ⟨(n, n), rfl, Int.le_refl _, Int.le_refl _⟩
  | var k =>
    refine ⟨fun hw => ⟨fun r h => ?_, fun z h => ?_, fun _ => ⟨_, rfl⟩⟩, fun hw => hw.elim⟩
    · have := hΓ k hw r h; exact ⟨_, rfl, this.2.1, this.2.2.1⟩
    · refine ⟨_, rfl, ?_⟩
      cases hg : Γ k with
      | none => exact semE_in (e := .var k) hw h
      | some q => have := hΓ k hw q hg; simp only [semE] at h; cases h; exact ⟨this.2.1, this.2.2.1⟩
  | sh k q e ih => exact ⟨fun hw => ih.1 hw.2, fun hw => hw.elim⟩
  | rf k q e ih => exact ⟨fun hw => ih.1 hw.2, fun hw => hw.elim⟩
  | neg a ih =>
    refine ⟨fun hw => ?_, fun hw => hw.elim⟩
    obtain ⟨i0, i1, i2⟩ := ih.1 hw
    refine ⟨?_, ?_⟩
    · intro r h
      simp only [rng] at h
      cases ha : rng Γ a with
      | none => rw [ha] at h; cases h
      | some p =>
        rw [ha] at h; simp only [rngNeg] at h; split at h
        · cases h; rename_i hp
          obtain ⟨z, hz, h1, h2⟩ := i0 p ha
          have := semE_in (e := a) (base := base) hw hz
          refine ⟨-z, ?_, by simp only; omega, by simp only; omega⟩
          simp only [semE, hz, negD]; exact clampD_eq (by unfold MINI M at *; omega)
        · cases h
    constructor
    · intro z h
      simp only [semE] at h
      cases ha : semE m a with
      | none => rw [ha] at h; cases h
      | some y =>
        rw [ha] at h
        obtain ⟨p, hp, p1, p2⟩ := i1 y ha
        have hz := clampD_in h
        simp only [an, hp]
        rw [ite_eq_right (show ¬ p.2 = MINI by unfold MINI M at *; omega)]
        exact ⟨_, rfl, by simp only; omega, by simp only; unfold MINI M at *; omega⟩
    · intro h
      simp only [an, Bool.or_eq_false_iff] at h
      obtain ⟨y, hy⟩ := i2 h.1
      have by' := semE_in (e := a) (base := base) hw hy
      have : y ≠ MINI := by
        have h2 := h.2
        cases a with
        | lit n => simp only [semE] at hy; cases hy; have : 0 ≤ y := hw.1; unfold MINI; omega
        | _ =>
          obtain ⟨p, hp, p1, p2⟩ := i1 y hy
          simp only [hp, nominR] at h2
          simp at h2; omega
      exact ⟨-y, by simp only [semE, hy, negD]; exact clampD_eq (by unfold MINI M at *; omega)⟩
  | op o l r ihl ihr =>
    refine ⟨fun hw => ?_, fun hw => hw.elim⟩
    obtain ⟨l0, l1, l2⟩ := ihl.1 hw.1
    obtain ⟨r0, r1, r2⟩ := ihr.1 hw.2
    have hR : ∀ p, rng Γ (.op o l r) = some p → ∃ z, semE m (.op o l r) = some z ∧ p.1 ≤ z ∧ z ≤ p.2 := by
      intro p h
      simp only [rng] at h
      cases hl : rng Γ l with
      | none => rw [hl] at h; cases h
      | some a => cases hr : rng Γ r with
        | none => rw [hl, hr] at h; cases h
        | some b =>
          rw [hl, hr] at h
          obtain ⟨x, hx, x1, x2⟩ := l0 a hl
          obtain ⟨y, hy, y1, y2⟩ := r0 b hr
          simp only [semE, hx, hy, arithD]
          refine rngOp_ok x1 x2 y1 y2 (semE_in hw.1 hx) (semE_in hw.2 hy) ?_ h
          intro hs
          cases l <;> cases r <;> simp [sqV] at hs
          subst hs; rw [hx] at hy; cases hy; rfl
    refine ⟨hR, ?_⟩
    have b1 := an_bd hΓ ((wf_st l).1 hw.1); have b2 := an_bd hΓ ((wf_st r).1 hw.2)
    constructor
    · intro z h
      simp only [semE] at h
      simp only [an]
      cases hl : semE m l with
      | none =>
        have ml : (an Γ l).2 = true := by cases h' : (an Γ l).2 with | true => rfl | false => obtain ⟨w, e⟩ := l2 h'; rw [hl] at e; cases e
        cases hr : semE m r with
        | none => rw [hl, hr] at h; cases h
        | some y =>
          rw [hl, hr] at h; cases h
          obtain ⟨p, hp, p1⟩ := r1 z hr
          rw [hp, ml]
          cases (an Γ l).1 with
          | none => exact ⟨p, rfl, p1⟩
          | some a => simp only [ite_true]; exact un_r rfl p1
      | some x =>
        obtain ⟨a, ha, a1⟩ := l1 x hl
        cases hr : semE m r with
        | none =>
          have mr : (an Γ r).2 = true := by cases h' : (an Γ r).2 with | true => rfl | false => obtain ⟨w, e⟩ := r2 h'; rw [hr] at e; cases e
          rw [hl, hr] at h; cases h
          rw [ha, mr]
          cases (an Γ r).1 with
          | none => exact ⟨a, rfl, a1⟩
          | some b =>
            simp only [ite_true]
            obtain ⟨q, hq, q1⟩ := un_r (a := vrA o a b) (b := some a) rfl a1
            cases (an Γ l).2
            · simp only [Bool.false_eq_true, ite_false]; exact ⟨q, hq, q1⟩
            · simp only [ite_true]; exact un_l hq q1
        | some y =>
          obtain ⟨b, hb, bb1⟩ := r1 y hr
          rw [hl, hr] at h
          rw [ha] at b1 ⊢; rw [hb] at b2 ⊢
          obtain ⟨q, hq, q1⟩ := vrA_ok b1 b2 a1 bb1 h
          simp only
          cases (an Γ l).2 <;> cases (an Γ r).2 <;> simp only [ite_true, ite_false, Bool.false_eq_true]
          · exact ⟨q, hq, q1⟩
          · exact un_l hq q1
          · exact un_l hq q1
          · obtain ⟨q', hq', q1'⟩ := un_l (b := some a) hq q1; exact un_l hq' q1'
    · intro h
      by_cases hg : (rng Γ (.op o l r)).isSome = true
      · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hg
        obtain ⟨z, hz, -⟩ := hR p hp
        exact ⟨z, hz⟩
      · have hg' : (rngOp o (sqV l r) (rng Γ l) (rng Γ r)).isSome = false := by simpa [rng] using hg
        simp only [an, hg'] at h
        -- 残るのは、割る数が 0 でない(`/` なら -1 でもない)字面の `/ %`
        have key : ∀ c, cint r = some c → c ≠ 0 → (o = .div ∧ c ≠ -1 ∨ o = .mod) → ∃ z, semE m (.op o l r) = some z := by
          intro c hc c0 ho
          obtain ⟨hr, c1, c2⟩ := cint_sem (m := m) hw.2 hc
          simp only [semE, hr]
          cases hl : semE m l with
          | none => exact ⟨c, rfl⟩
          | some x =>
            have bx := semE_in hw.1 hl
            simp only [arithD]
            rcases ho with ⟨rfl, c3⟩ | rfl
            · simp only [arithIntD, c0, ite_false]
              have hq : (x.tdiv c).natAbs = x.natAbs / c.natAbs := Int.natAbs_tdiv _ _
              refine ⟨_, clampD_eq ?_⟩
              by_cases c4 : c = 1
              · subst c4; rw [Int.tdiv_one]; exact bx
              · have := Nat.div_le_div_left (a := x.natAbs) (show 2 ≤ c.natAbs by omega) (by omega)
                rw [← hq] at this; unfold MINI M at *; omega
            · simp only [arithIntD, c0, ite_false]
              obtain ⟨q, hq, q1, q2, q3, q4⟩ := tmod_facts x c c0
              rw [hq]; exact ⟨_, clampD_eq (by unfold MINI M at *; omega)⟩
        cases hc : cint r with
        | none => cases o <;> simp [hc] at h
        | some c => cases o <;> simp [hc] at h
                    · exact key c hc h.1.2 (Or.inl ⟨rfl, h.2⟩)
                    · exact key c hc h.2 (Or.inr rfl)
  | callN f as ih =>
    refine ⟨fun hw => ?_, fun hw => hw.elim⟩
    have hv : (Att.rm f || (an Γ as).2) = false → ∃ z, semE m (.callN f as) = some z := by
      intro h; simp only [Bool.or_eq_false_iff] at h
      obtain ⟨vs, hvs⟩ := ih.2 hw.1 h.2
      obtain ⟨z, hz⟩ := EnvOk.rm f vs (hw.2.2 vs hvs) h.1
      exact ⟨z, by simp only [semE, hvs]; exact hz⟩
    have hr : ∀ z, semE m (.callN f as) = some z → ∃ r, Att.rg f = some r ∧ r.1 ≤ z ∧ z ≤ r.2 := by
      intro z h
      simp only [semE] at h
      cases ha : semA m as with
      | none => rw [ha] at h; cases h
      | some vs => rw [ha] at h; exact EnvOk.rg f vs z (hw.2.2 vs ha) h
    refine ⟨?_, hr, hv⟩
    intro r h
    simp only [rng] at h
    cases hb : (Att.rm f || (an Γ as).2)
    · rw [hb] at h
      obtain ⟨z, hz⟩ := hv hb
      obtain ⟨q, hq, h1⟩ := hr z hz
      rw [hq] at h; simp only [rngCall] at h; split at h
      · cases h
      · cases h; exact ⟨z, hz, h1⟩
    · rw [hb] at h; cases h
  | acons a r iha ihr =>
    refine ⟨fun hw => hw.elim, fun hw h => ?_⟩
    simp only [an, Bool.or_eq_false_iff] at h
    obtain ⟨z, hz⟩ := (iha.1 hw.1).2.2 h.1
    obtain ⟨vs, hvs⟩ := ihr.2 hw.2 h.2
    exact ⟨z :: vs, by simp only [semA, hz, hvs]⟩
  | anil => exact ⟨fun hw => hw.elim, fun _ _ => ⟨[], rfl⟩⟩
  | cmp c l r ihl _ =>
    refine ⟨fun hw => ⟨fun r h => (by cases h), fun z h => ?_, fun h => (by cases h)⟩, fun hw => hw.elim⟩
    simp only [semE] at h; split at h
    · exact (ihl.1 hw.1).2.1 z h
    · cases h
  | neV l r ihl ihr =>
    refine ⟨fun hw => ⟨fun r h => (by cases h), fun z h => ?_, fun h => (by cases h)⟩, fun hw => hw.elim⟩
    simp only [semE] at h; simp only [an]; split at h
    · split at h
      · obtain ⟨q, hq, h1⟩ := (ihl.1 hw.1).2.1 z h; exact un_l hq h1
      · obtain ⟨q, hq, h1⟩ := (ihr.1 hw.2).2.1 z h; exact un_r hq h1
    · cases h
  | ch3 c1 c2 a b e iha ihb ihe =>
    refine ⟨fun hw => ⟨fun r h => (by cases h), fun z h => ?_, fun h => (by cases h)⟩, fun hw => hw.elim⟩
    simp only [semE] at h; simp only [an]; split at h
    · obtain ⟨q, hq, h1⟩ := (ihb.1 hw.2.1).2.1 z h
      obtain ⟨q', hq', h1'⟩ := un_r (a := (an Γ a).1) hq h1
      exact un_l hq' h1'
    · cases h
  | sel c v ihc ihv =>
    refine ⟨fun hw => rc _ rfl (fun z h => ?_) (fun h => ?_), fun hw => hw.elim⟩
    · simp only [semE] at h; split at h
      · rename_i hc; exact (ihv.1 (hw.2.2 hc)).2.1 z h
      · cases h
    · simp only [an, Bool.or_eq_false_iff] at h
      obtain ⟨y, hy⟩ := (ihc.1 hw.1).2.2 h.1
      have hc : (semE m c).isSome = true := by rw [hy]; rfl
      obtain ⟨z, hz⟩ := (ihv.1 (hw.2.2 hc)).2.2 h.2
      exact ⟨z, by simp only [semE, hc, ite_true, hz]⟩
  | alt a b iha ihb =>
    refine ⟨fun hw => rc _ rfl (fun z h => ?_) (fun h => ?_), fun hw => hw.elim⟩
    · simp only [semE] at h; simp only [an]; split at h
      · obtain ⟨r, hr, h1⟩ := (iha.1 hw.1).2.1 z h
        cases (an Γ a).2
        · exact ⟨r, hr, h1⟩
        · exact un_l hr h1
      · rename_i ha; obtain ⟨r, hr, h1⟩ := (ihb.1 (hw.2.2 (by simpa using ha))).2.1 z h
        have hm : (an Γ a).2 = true := by
          cases hm : (an Γ a).2
          · obtain ⟨y, hy⟩ := (iha.1 hw.1).2.2 hm; rw [hy] at ha; exact (ha rfl).elim
          · rfl
        rw [hm]; exact un_r hr h1
    · simp only [an, Bool.and_eq_false_iff] at h
      cases ha : semE m a with
      | some y => exact ⟨y, by simp only [semE, ha]; rfl⟩
      | none =>
        have h2 : (an Γ b).2 = false := by
          rcases h with h | h
          · obtain ⟨y, hy⟩ := (iha.1 hw.1).2.2 h; rw [ha] at hy; cases hy
          · exact h
        obtain ⟨z, hz⟩ := (ihb.1 (hw.2.2 (by rw [ha]; rfl))).2.2 h2
        exact ⟨z, by simp only [semE, ha, hz]; rfl⟩

theorem rng_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) {r : Int × Int} (h : rng Γ e = some r) :
    ∃ z, semE m e = some z ∧ r.1 ≤ z ∧ z ≤ r.2 := ((both_ok hΓ e).1 hw).1 r h
theorem an_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) :
    (∀ z, semE m e = some z → ∃ r, (an Γ e).1 = some r ∧ r.1 ≤ z ∧ z ≤ r.2) ∧ ((an Γ e).2 = false → ∃ z, semE m e = some z) := ((both_ok hΓ e).1 hw).2

theorem nomin_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) (h : nomin Γ e = true) {z : Int} (hz : semE m e = some z) : z ≠ MINI := by
  obtain ⟨r, hr, r1, r2⟩ := (an_ok hΓ hw).1 z hz
  simp only [nomin, hr, nominR, decide_eq_true_eq] at h; omega

/-! ## x16 を書かない式は、x16 を残す -/

/-- 命令が書くレジスタ -/
def dstI : I → Option Nat
  | .movz d | .mov d _ | .adds d _ _ | .subs d _ _ | .mul d _ _ | .smulh d _ _ | .sdiv d _ _ | .msub d _ _ _ | .csel d _ _ _ | .movi d _ | .ldr d _ | .neg d _ => some d
  | .adrpI => some 12
  | .bvsC | .minG => some 16                        -- 既定の形では使わない(使えば「書く」に数える)
  | _ => none
def dstJ : J → Option Nat
  | .i x => dstI x
  | .subR d _ _ | .addR d _ _ | .mov0 d | .mov1 d | .csetEq d | .subI1 d _ | .addI1 d _ => some d
  | _ => none
def nwH : H → Bool
  | .j x => dstJ x != some 16
  | .trapEq => true
  | .trapNz _ => true
  | .stC _ _ _ | .ldC _ _ _ => true
  | .call _ | .tail _ _ | .loop _ => false          -- 呼び先は x16 を壊しうる
  | .cold _ g aw => (coldCode g aw).toList.all (fun x => dstJ x != some 16)

omit [Att] [Env] [EnvOk] in
theorem actJ_16 {x : J} {s t : St} {k : Nat} (h : dstJ x ≠ some 16) (e : actJ x s = some (k, t)) : t.r 16 = s.r 16 := by
  have set16 : ∀ (s : St) (d : Nat) (w : W), some d ≠ some 16 → (s.set d w).r 16 = s.r 16 := by
    intro s d w hd; have : ¬ 16 = d := fun h => hd (by rw [h]); simp [St.set, this]
  cases x with
  | i y =>
    cases y <;> simp only [actJ, stepJ, step, Option.some.injEq, Prod.mk.injEq] at e <;> simp only [dstJ, dstI] at h <;>
      obtain ⟨rfl, rfl⟩ := e <;> first | rfl | exact set16 _ _ _ h | exact absurd rfl h | (split <;> rfl)
  | cbzT a => simp only [actJ] at e; split at e <;> cases e; rfl
  | _ => simp only [actJ, stepJ, Option.some.injEq, Prod.mk.injEq] at e <;> simp only [dstJ] at h <;>
      obtain ⟨rfl, rfl⟩ := e <;> first | rfl | exact set16 _ _ _ h | (split <;> rfl)

omit [Att] [Env] [EnvOk] in
theorem exC_16 {c : List J} {k : Nat} {s t : St} (h : c.all (fun x => dstJ x != some 16) = true) (e : exC c k s = some t) : t.r 16 = s.r 16 := by
  induction c generalizing k s with
  | nil => cases e; rfl
  | cons x c ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases k with
    | succ k => exact ih h.2 e
    | zero =>
      by_cases hd : x = .done
      · subst hd; cases e; rfl
      · have : exC (x :: c) 0 s = match actJ x s with | none => none | some (k, t) => exC c k t := by cases x <;> first | rfl | exact absurd rfl hd
        rw [this] at e
        cases ha : actJ x s with
        | none => rw [ha] at e; cases e
        | some p => rw [ha] at e; rw [ih h.2 e]; exact actJ_16 (by simpa using h.1) ha

omit [Att] [EnvOk] in
theorem ex_16 {c : List H} {k k' : Nat} {s t : St} (h : c.all nwH = true) (e : ex c k s = some (k', t)) : t.r 16 = s.r 16 := by
  induction c generalizing k s with
  | nil => cases e; rfl
  | cons x c ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases k with
    | succ k => exact ih h.2 e
    | zero =>
      simp only [ex] at e
      cases ha : actH x s with
      | none => rw [ha] at e; cases e
      | some p =>
        rw [ha] at e; rw [ih h.2 e]
        cases x with
        | j y => exact actJ_16 (by simpa [nwH] using h.1) ha
        | trapEq => simp only [actH] at ha; split at ha <;> cases ha; rfl
        | trapNz r => simp only [actH] at ha; split at ha <;> cases ha; rfl
        | call f => exact absurd h.1 (by simp [nwH])
        | tail f n => exact absurd h.1 (by simp [nwH])
        | loop n => exact absurd h.1 (by simp [nwH])
        | stC k q e => cases ha; rfl
        | ldC k q e => cases ha; rfl
        | cold o g aw =>
          simp only [actH] at ha; split at ha
          · cases hc : exC (coldCode g aw).toList 0 s with
            | none => rw [hc] at ha; cases ha
            | some u => rw [hc] at ha; cases ha; exact exC_16 h.1 hc
          · cases ha; rfl

omit [Att] [EnvOk] in
theorem WP.and16 {c : List H} {s : St} {T : Prop} {Q : Nat → St → Prop} (h : WP c 0 s T Q) :
    WP c 0 s T (fun k t => Q k t ∧ (c.all nwH = true → t.r 16 = s.r 16)) := by
  exact WP.mono h.self And.right (fun k t h' => ⟨h'.2, fun hc => ex_16 hc h'.1⟩)

omit [Att] [Env] [EnvOk] in
theorem passF_nw (aw : Bool) (k : K) (left : Bool) : (passF aw k left).all nwH = true := by cases aw <;> cases k <;> cases left <;> decide
omit [Att] [Env] [EnvOk] in
theorem cold_nw (o : AOp) (g : G) (aw : Bool) : nwH (.cold o g aw) = true := by
  cases g with
  | gen o' lw rw => cases o' <;> cases lw <;> cases rw <;> cases aw <;> rfl
  | _ => cases aw <;> rfl
omit [Att] [Env] [EnvOk] in
theorem core_nw (o : AOp) (kl : K) (aw nz nm big : Bool) (g : G) : (core o kl aw nz nm big g).all nwH = true := by
  cases o
  · simp only [core, List.all_cons, cold_nw]; rfl
  · simp only [core, List.all_cons, cold_nw]; rfl
  · simp only [core, List.all_cons, cold_nw]; rfl
  · cases kl <;> cases aw <;> cases nz <;> cases nm <;> cases big <;> rfl
  · cases aw <;> cases nz <;> rfl
omit [Att] [Env] [EnvOk] in
theorem blk_nw (src oth fl n : Nat) (pr : Bool) (p : List H) (hp : p.all nwH = true) : (blk src oth fl pr p n).all nwH = true := by
  cases pr <;> simp only [blk, List.all_append, hp] <;> rfl
omit [Att] [Env] [EnvOk] in
theorem tail_nw (o : AOp) (kl kr : K) (ul ur : Bool) (aw nz nm big : Bool) (g : G) : (tailP o kl kr ul ur aw nz nm big g).all nwH = true := by
  simp only [tailP, List.all_append, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, core_nw o kl aw nz nm big g⟩
  · split <;> rfl
  · split
    · exact blk_nw _ _ _ _ _ _ (passF_nw _ _ _)
    · rfl
  · split
    · exact blk_nw _ _ _ _ _ _ (passF_nw _ _ _)
    · rfl
omit [Att] [Env] [EnvOk] in
theorem negP_nw (m nm : Bool) : (negP m nm).all nwH = true := by cases m <;> cases nm <;> decide
omit [Env] [EnvOk] in
theorem compP_neg (Γ : Ctx) (base : Nat) (aw : Bool) (d : Nat) {a : E} (h : ∀ n, a ≠ .lit n) :
    compP Γ base aw d (.neg a) = compP Γ base (mreq Γ a) d a ++ (if mreq Γ a && mu Γ a then negQ else negP (mu Γ a) (nomin Γ a)) := by cases a <;> first | rfl | exact absurd rfl (h _)

omit [Env] [EnvOk] in
theorem compP_nw (Γ : Ctx) (base : Nat) (e : E) (aw : Bool) (d : Nat) (h : ff Γ e = true) : (compP Γ base aw d e).all nwH = true := by
  induction e generalizing aw d with
  | lit n => rfl
  | var k => rfl
  | neg a ih =>
    by_cases hl : ∃ n, a = .lit n
    · obtain ⟨n, rfl⟩ := hl; rfl
    · rw [compP_neg Γ base aw d (fun n hn => hl ⟨n, hn⟩), List.all_append, ih _ d h]
      cases (mreq Γ a && mu Γ a)
      · simp only [Bool.false_eq_true, ite_false, negP_nw]; rfl
      · rfl
  | op o l r ihl ihr =>
    simp only [ff, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h3 : imay Γ l = false := by simpa using h3
    have hL : nwH (h (loadP 10 r)) = true := by unfold loadP; split <;> rfl
    simp only [compP, h3]
    split
    · simp only [List.all_append, List.all_cons, List.all_nil, tail_nw, ihl false d h1, hL]; rfl
    · simp only [List.all_append, List.all_cons, List.all_nil, tail_nw, ihl false d h1, Bool.false_and, Bool.false_eq_true, ite_false]
      rw [ihr _ _ h2]; rfl
  | callN f as _ => cases h
  | cmp c l r _ _ => cases h
  | neV l r _ _ => cases h
  | ch3 c1 c2 a b e _ _ _ => cases h
  | sel c v _ _ => cases h
  | alt a b _ _ => cases h
  | sh k q e _ => cases h
  | rf k q e _ => cases h
  | _ => rfl

/-! ## 式の翻訳の正しさ -/

/-- 式の値を置いた後の、答えの読み。演算は `aw` に従い(呼びは、対で受ける項なら対、`!_` になりうれば 1 語の読み、ほかは値)、名前・字面は 1 語の値、符号は 1 語の読み(`NICHE` は `!_`) -/
def PostE (Γ : Ctx) (aw : Bool) : E → Option Int → W → W → Prop
  | .lit _, v, x, _ => v = some x.toInt
  | .var _, v, x, _ => v = some x.toInt
  | .neg _, v, x, _ => decode x = v
  | .op _ _ _, v, x, f => RP aw v x f
  | .cmp _ _ _, v, x, f | .neV _ _, v, x, f | .ch3 _ _ _ _ _, v, x, f => RP aw v x f
  | .sel c e, v, x, f => if aw then decodeP x f = v else if mu Γ (.sel c e) then decode x = v else v = some x.toInt
  | .alt a b, v, x, f => if aw then decodeP x f = v else if mu Γ (.alt a b) then decode x = v else v = some x.toInt
  | .sh _ _ _, v, x, f | .rf _ _ _, v, x, f => RP aw v x f
  | .callN g as, v, x, f => if aw && imay Γ (.callN g as) then decodeP x f = v else if mu Γ (.callN g as) then decode x = v else v = some x.toInt
  | _, _, _, _ => False

/-- 途中の演算か呼びの答えのどれかが、ちょうど Int の最小値になる。または、呼び先の中で罠に止まりうる -/
def Hit (m : Nat → W) : E → Prop
  | .neg a => Hit m a
  | .op o l r => semE m (.op o l r) = some MINI ∨ Hit m l ∨ Hit m r
  | .callN f as => Hit m as ∨ ∃ vs, semA m as = some vs ∧ (Env.Bad f vs ∨ Env.Φ f vs = some MINI)
  | .acons a r => Hit m a ∨ Hit m r
  | .cmp c l r => semE m (.cmp c l r) = some MINI ∨ Hit m l ∨ Hit m r
  | .neV l r => semE m (.neV l r) = some MINI ∨ Hit m l ∨ Hit m r
  | .ch3 c1 c2 a b e => semE m (.ch3 c1 c2 a b e) = some MINI ∨ Hit m a ∨ Hit m b ∨ Hit m e
  | .sel c v => Hit m c ∨ ((semE m c).isSome = true ∧ (semE m v = some MINI ∨ Hit m v))
  | .alt a b => Hit m a ∨ ((semE m a).isSome = false ∧ (semE m b = some MINI ∨ Hit m b))
  | .sh _ _ e | .rf _ _ e => Hit m e
  | _ => False

omit [Att] [EnvOk] in
theorem semB_congr {m m' : Nat → W} {base : Nat} (h : ∀ i, i < base → m' i = m i) (e : E) :
    (wfA base m e → semE m' e = semE m e) ∧ (wfL base m e → semA m' e = semA m e) := by
  induction e with
  | lit n => exact ⟨fun _ => rfl, fun h => h.elim⟩
  | var k => exact ⟨fun hw => by simp only [semE]; rw [h k hw], fun h => h.elim⟩
  | neg a ih => exact ⟨fun hw => by simp only [semE]; rw [ih.1 hw], fun h => h.elim⟩
  | op o l r ihl ihr => exact ⟨fun hw => by simp only [semE]; rw [ihl.1 hw.1, ihr.1 hw.2], fun h => h.elim⟩
  | callN f as ih => exact ⟨fun hw => by simp only [semE]; rw [ih.2 hw.1], fun h => h.elim⟩
  | acons a r iha ihr => exact ⟨fun h => h.elim, fun hw => by simp only [semA]; rw [iha.1 hw.1, ihr.2 hw.2]⟩
  | anil => exact ⟨fun h => h.elim, fun _ => rfl⟩
  | sh k q e ih => exact ⟨fun hw => by simp only [semE]; exact ih.1 hw.2, fun h => h.elim⟩
  | rf k q e ih => exact ⟨fun hw => by simp only [semE]; exact ih.1 hw.2, fun h => h.elim⟩
  | cmp c l r ihl ihr => exact ⟨fun hw => by simp only [semE]; rw [ihl.1 hw.1, ihr.1 hw.2], fun h => h.elim⟩
  | neV l r ihl ihr => exact ⟨fun hw => by simp only [semE]; rw [ihl.1 hw.1, ihr.1 hw.2], fun h => h.elim⟩
  | ch3 c1 c2 a b e iha ihb ihe => exact ⟨fun hw => by simp only [semE]; rw [iha.1 hw.1, ihb.1 hw.2.1, ihe.1 hw.2.2], fun h => h.elim⟩
  | sel c v ihc ihv =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    simp only [semE]; rw [ihc.1 hw.1]; split
    · rename_i hc; exact ihv.1 (hw.2.2 hc)
    · rfl
  | alt a b iha ihb =>
    refine ⟨fun hw => ?_, fun h => h.elim⟩
    simp only [semE]; rw [iha.1 hw.1]; split
    · rfl
    · rename_i ha; exact ihb.1 (hw.2.2 (by simpa using ha))
omit [Att] [EnvOk] in
theorem semE_congr {m m' : Nat → W} {base : Nat} {e : E} (hw : wfA base m e) (h : ∀ i, i < base → m' i = m i) : semE m' e = semE m e := (semB_congr h e).1 hw
omit [Att] [EnvOk] in
theorem semA_congr {m m' : Nat → W} {base : Nat} {e : E} (hw : wfL base m e) (h : ∀ i, i < base → m' i = m i) : semA m' e = semA m e := (semB_congr h e).2 hw
omit [Att] [EnvOk] in
theorem wfB_congr {m m' : Nat → W} {base : Nat} (h : ∀ i, i < base → m' i = m i) (e : E) :
    (wfA base m e → wfA base m' e) ∧ (wfL base m e → wfL base m' e) := by
  induction e with
  | lit n => exact ⟨fun hw => ⟨hw.1, hw.2⟩, fun h => h.elim⟩
  | var k => exact ⟨fun hw => hw, fun h => h.elim⟩
  | neg a ih => exact ⟨ih.1, fun h => h.elim⟩
  | op o l r ihl ihr => exact ⟨fun hw => ⟨ihl.1 hw.1, ihr.1 hw.2⟩, fun h => h.elim⟩
  | callN f as ih => exact ⟨fun hw => ⟨ih.2 hw.1, hw.2.1, fun vs hv => hw.2.2 vs (by rw [← semA_congr hw.1 h]; exact hv)⟩, fun h => h.elim⟩
  | acons a r iha ihr => exact ⟨fun h => h.elim, fun hw => ⟨iha.1 hw.1, ihr.2 hw.2⟩⟩
  | anil => exact ⟨fun h => h.elim, fun h => h⟩
  | sh k q e ih => exact ⟨fun hw => ⟨hw.1, ih.1 hw.2⟩, fun h => h.elim⟩
  | rf k q e ih => exact ⟨fun hw => ⟨hw.1, ih.1 hw.2⟩, fun h => h.elim⟩
  | cmp c l r ihl ihr => exact ⟨fun hw => ⟨ihl.1 hw.1, ihr.1 hw.2⟩, fun h => h.elim⟩
  | neV l r ihl ihr => exact ⟨fun hw => ⟨ihl.1 hw.1, ihr.1 hw.2⟩, fun h => h.elim⟩
  | ch3 c1 c2 a b e iha ihb ihe => exact ⟨fun hw => ⟨iha.1 hw.1, ihb.1 hw.2.1, ihe.1 hw.2.2⟩, fun h => h.elim⟩
  | sel c v ihc ihv => exact ⟨fun hw => ⟨ihc.1 hw.1, hw.2.1, fun hc => ihv.1 (hw.2.2 (by rw [← semE_congr hw.1 h]; exact hc))⟩, fun h => h.elim⟩
  | alt a b iha ihb => exact ⟨fun hw => ⟨iha.1 hw.1, hw.2.1, fun hc => ihb.1 (hw.2.2 (by rw [← semE_congr hw.1 h]; exact hc))⟩, fun h => h.elim⟩
omit [Att] [EnvOk] in
theorem wfA_congr {m m' : Nat → W} {base : Nat} {e : E} (hw : wfA base m e) (h : ∀ i, i < base → m' i = m i) : wfA base m' e := (wfB_congr h e).1 hw
omit [Att] [EnvOk] in
theorem wfL_congr {m m' : Nat → W} {base : Nat} {e : E} (hw : wfL base m e) (h : ∀ i, i < base → m' i = m i) : wfL base m' e := (wfB_congr h e).2 hw
omit [Att] [EnvOk] in
theorem HitB_congr {m m' : Nat → W} {base : Nat} (h : ∀ i, i < base → m' i = m i) (e : E) : (wfA base m e ∨ wfL base m e) → Hit m' e → Hit m e := by
  induction e with
  | neg a ih => intro hw hh; exact ih (Or.inl (hw.elim id False.elim)) hh
  | sh k q e ih => intro hw hh; exact ih (Or.inl (hw.elim And.right False.elim)) hh
  | rf k q e ih => intro hw hh; exact ih (Or.inl (hw.elim And.right False.elim)) hh
  | op o l r ihl ihr =>
    intro hw hh
    have hw := hw.elim id False.elim
    rcases hh with h1 | h1 | h1
    · left; rw [← semE_congr hw h]; exact h1
    · right; left; exact ihl (Or.inl hw.1) h1
    · right; right; exact ihr (Or.inl hw.2) h1
  | callN f as ih =>
    intro hw hh
    have hw := hw.elim id False.elim
    rcases hh with h1 | ⟨vs, h1, h2⟩
    · exact Or.inl (ih (Or.inr hw.1) h1)
    · exact Or.inr ⟨vs, by rw [← semA_congr hw.1 h]; exact h1, h2⟩
  | acons a r iha ihr =>
    intro hw hh
    have hw := hw.elim False.elim id
    exact hh.imp (iha (Or.inl hw.1)) (ihr (Or.inr hw.2))
  | cmp c l r ihl ihr =>
    intro hw hh
    have hw := hw.elim id False.elim
    rcases hh with h1 | h1 | h1
    · left; rw [← semE_congr (e := .cmp c l r) hw h]; exact h1
    · right; left; exact ihl (Or.inl hw.1) h1
    · right; right; exact ihr (Or.inl hw.2) h1
  | neV l r ihl ihr =>
    intro hw hh
    have hw := hw.elim id False.elim
    rcases hh with h1 | h1 | h1
    · left; rw [← semE_congr (e := .neV l r) hw h]; exact h1
    · right; left; exact ihl (Or.inl hw.1) h1
    · right; right; exact ihr (Or.inl hw.2) h1
  | ch3 c1 c2 a b e iha ihb ihe =>
    intro hw hh
    have hw := hw.elim id False.elim
    rcases hh with h1 | h1 | h1 | h1
    · left; rw [← semE_congr (e := .ch3 c1 c2 a b e) hw h]; exact h1
    · right; left; exact iha (Or.inl hw.1) h1
    · right; right; left; exact ihb (Or.inl hw.2.1) h1
    · right; right; right; exact ihe (Or.inl hw.2.2) h1
  | sel c v ihc ihv =>
    intro hw hh
    have hw := hw.elim id False.elim
    rcases hh with h1 | ⟨hc, h1⟩
    · exact Or.inl (ihc (Or.inl hw.1) h1)
    · rw [semE_congr hw.1 h] at hc
      exact Or.inr ⟨hc, h1.imp (fun h1 => by rw [← semE_congr (hw.2.2 hc) h]; exact h1) (ihv (Or.inl (hw.2.2 hc)))⟩
  | alt a b iha ihb =>
    intro hw hh
    have hw := hw.elim id False.elim
    rcases hh with h1 | ⟨hc, h1⟩
    · exact Or.inl (iha (Or.inl hw.1) h1)
    · rw [semE_congr hw.1 h] at hc
      exact Or.inr ⟨hc, h1.imp (fun h1 => by rw [← semE_congr (hw.2.2 hc) h]; exact h1) (ihb (Or.inl (hw.2.2 hc)))⟩
  | _ => exact fun _ hh => hh
omit [Att] [EnvOk] in
theorem Hit_congr {m m' : Nat → W} {base : Nat} {e : E} (hw : wfA base m e) (h : ∀ i, i < base → m' i = m i) (hh : Hit m' e) : Hit m e := HitB_congr h e (Or.inl hw) hh

omit [Att] [Env] [EnvOk] in
theorem decode_some {x : W} {z : Int} (h : decode x = some z) : x ≠ NICHE ∧ x.toInt = z := by
  unfold decode at h; split at h
  · cases h
  · cases h; rename_i h; exact ⟨h, rfl⟩

/-! ## 共通部分式の読みの仮定を外す

`WP` は、預け場所を読む所で、正しい値が入っていることを仮定していた。ここでは、命令の並びを前から 1 度だけ見る検査 `chkD` で、その仮定を外す。
検査は、並びの位置ごとに「そこへ着くどの道でも、もう置いてある預け場所」の表を運ぶ。飛び先では、着く道ごとの表の共通部分を取る。 -/

/-- 預けてある物: 場所・印も預けたか・何の値か -/
abbrev Dt := Nat × Bool × E

/-- 走らせた結果の形で言う、仮定の無い `WP` -/
def WPs : List H → Nat → St → Prop → (Nat → St → Prop) → Prop
  | [], k, s, _, Q => Q k s
  | _ :: c, k + 1, s, T, Q => WPs c k s T Q
  | i :: c, 0, s, T, Q => match i with
      | .call f => Leg f s ∧ match Env.K f s with | none => T | some t => WPs c 0 t T Q
      | .tail f n => Leg f s ∧ match Env.K f s with | none => T | some t => WPs c n t T Q
      | .loop n => LegL s ∧ match Env.L s with | none => T | some t => WPs c n t T Q
      | i => match actH i s with | none => T | some (k, t) => WPs c k t T Q

/-- 呼び・輪か(`WPs` で特別に扱う命令) -/
def isCs : H → Bool
  | .call _ | .tail _ _ | .loop _ => true
  | _ => false
omit [Att] [EnvOk] in
theorem WPs.cons {i : H} (hi : isCs i = false) (c : List H) (s : St) (T : Prop) (Q : Nat → St → Prop) :
    WPs (i :: c) 0 s T Q = match actH i s with | none => T | some (k, t) => WPs c k t T Q := by
  cases i <;> first | rfl | cases hi

omit [Att] [EnvOk] in
theorem WPs.sound {c : List H} {k : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (h : WPs c k s T Q) :
    match ex c k s with | none => T | some (k', t) => Q k' t := by
  induction c generalizing k s with
  | nil => exact h
  | cons i c ih =>
    cases k with
    | succ k => exact ih h
    | zero =>
      by_cases hi : isCs i = false
      · rw [WPs.cons hi] at h; simp only [ex]
        cases ha : actH i s with
        | none => rw [ha] at h; exact h
        | some p => rw [ha] at h; exact ih h
      · cases i <;> first | exact absurd rfl hi | skip
        · simp only [ex, actH]; have h := h.2
          split at h <;> rename_i hk <;> simp only [hk]
          · exact h
          · exact ih h
        · simp only [ex, actH]; have h := h.2
          split at h <;> rename_i hk <;> simp only [hk]
          · exact h
          · exact ih h
        · simp only [ex, actH]; have h := h.2
          split at h <;> rename_i hk <;> simp only [hk]
          · exact h
          · exact ih h

omit [Att] [EnvOk] in
theorem WPs.mono {c : List H} {k : Nat} {s : St} {T T' : Prop} {Q Q' : Nat → St → Prop}
    (h : WPs c k s T Q) (ht : T → T') (hq : ∀ k t, Q k t → Q' k t) : WPs c k s T' Q' := by
  induction c generalizing k s with
  | nil => exact hq _ _ h
  | cons i c ih =>
    cases k with
    | succ k => exact ih h
    | zero =>
      by_cases hi : isCs i = false
      · rw [WPs.cons hi] at h ⊢
        cases ha : actH i s with
        | none => rw [ha] at h; exact ht h
        | some p => rw [ha] at h; exact ih h
      · cases i <;> first | exact absurd rfl hi | skip
        all_goals
          refine ⟨h.1, ?_⟩; have h := h.2
          split at h <;> first | exact ht h | exact ih h
omit [Att] [EnvOk] in
theorem WPs.self {c : List H} {k : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (h : WPs c k s T Q) :
    WPs c k s (ex c k s = none ∧ T) (fun k' t => ex c k s = some (k', t) ∧ Q k' t) := by
  induction c generalizing k s with
  | nil => exact ⟨rfl, h⟩
  | cons i c ih =>
    cases k with
    | succ k => exact ih h
    | zero =>
      by_cases hi : isCs i = false
      · rw [WPs.cons hi] at h ⊢; simp only [ex]
        cases ha : actH i s with
        | none => rw [ha] at h; exact ⟨rfl, h⟩
        | some p => rw [ha] at h; exact ih h
      · cases i <;> first | exact absurd rfl hi | skip
        all_goals
          refine ⟨h.1, ?_⟩; have h := h.2; simp only [ex, actH]
          split at h <;> rename_i hk <;> simp only [hk]
          · exact ⟨trivial, h⟩
          · exact ih h

/-- 値が仮引数だけで決まる式(共通部分式にする形): 名前・字面・符号・算術 -/
def pureE (b : Nat) : E → Bool
  | .lit _ => true
  | .var k => decide (k < b)
  | .neg a => pureE b a
  | .op _ l r => pureE b l && pureE b r
  | .sh _ _ e | .rf _ _ e => pureE b e
  | _ => false
omit [Att] [EnvOk] in
theorem pureE_congr {b : Nat} {m m' : Nat → W} (h : ∀ i, i < b → m' i = m i) {e : E} (hp : pureE b e = true) : semE m' e = semE m e := by
  induction e with
  | lit n => rfl
  | var k => simp only [pureE, decide_eq_true_eq] at hp; simp only [semE]; rw [h k hp]
  | neg a ih => simp only [semE]; rw [ih hp]
  | op o l r ihl ihr => simp only [pureE, Bool.and_eq_true] at hp; simp only [semE]; rw [ihl hp.1, ihr hp.2]
  | sh k q e ih => simp only [semE]; exact ih hp
  | rf k q e ih => simp only [semE]; exact ih hp
  | _ => cases hp

/-- 飛ぶ命令が飛ばす数(最大) -/
def jm : J → Nat
  | .i (.b t) | .i (.bc _ t) | .tbnz _ t | .tbz _ t | .cbz _ t | .cbnz _ t => t - 1
  | _ => 0
def jmH : H → Nat
  | .j x => jm x
  | .cold _ _ _ => 1
  | .tail _ n | .loop n => n
  | _ => 0
/-- 次の命令へそのまま進むことがあるか -/
def ftJ : J → Bool
  | .i (.b _) => false
  | _ => true
def ft : H → Bool
  | .j x => ftJ x
  | .tail _ _ | .loop _ => false
  | _ => true
/-- 枠に書く番地 -/
def strJ : J → Option Nat
  | .i (.str _ j) => some j
  | _ => none
def drop (k : Nat) (D : List Dt) : List Dt := D.filter fun x => x.1 != k
/-- 命令の後の表。仮引数の枠を書き換えたら(輪の前)、全部を忘れる -/
def adv (b : Nat) : H → List Dt → List Dt
  | .stC k q e, D => (k, q, e) :: drop k D
  | .j x, D => match strJ x with
      | some j => if j < b then [] else D.filter fun x => j != cv x.1 && j != cv x.1 + 1
      | none => D
  | .tail _ _, _ | .loop _, _ => []
  | _, D => D
def okD (b : Nat) : H → List Dt → Bool
  | .stC _ _ e, _ => pureE b e
  | .ldC k q e, D => D.contains (k, q, e)
  | _, _ => true
/-- 前からの道の表に、もう 1 つの道の表を合わせる -/
def putD : List (Option (List Dt)) → Nat → List Dt → List (Option (List Dt))
  | [], 0, D => [some D]
  | [], n + 1, D => none :: putD [] n D
  | none :: l, 0, D => some D :: l
  | some A :: l, 0, D => some (A.filter D.contains) :: l
  | x :: l, n + 1, D => x :: putD l n D
/-- 預け場所の検査: どの道を通っても、読む前に、同じ式の値が置いてある。`v` は、この先の位置ごとの表(無ければ、まだ誰も来ない) -/
def chkD (b : Nat) : List H → List (Option (List Dt)) → Bool
  | [], _ => true
  | i :: c, v => match v.head?.join with
      | none => chkD b c v.tail
      | some D => okD b i D && chkD b c (putD (if ft i then putD v.tail 0 (adv b i D) else v.tail) (jmH i) (adv b i D))

/-- 表のとおりに値が入っている -/
def InvD (b : Nat) (D : List Dt) (s : St) : Prop := ∀ x ∈ D, pureE b x.2.2 = true ∧ CellOk x.1 x.2.1 x.2.2 s
def AtD (b : Nat) (v : List (Option (List Dt))) (k : Nat) (s : St) : Prop := ∃ D, v[k]? = some (some D) ∧ InvD b D s

omit [Att] [EnvOk] in
theorem putD_new {b : Nat} {D : List Dt} {s : St} (h : InvD b D s) : ∀ (n : Nat) (v : List (Option (List Dt))), AtD b (putD v n D) n s := by
  intro n
  induction n with
  | zero =>
    intro v; cases v with
    | nil => exact ⟨D, rfl, h⟩
    | cons x l => cases x with
      | none => exact ⟨D, rfl, h⟩
      | some A => exact ⟨_, rfl, fun x hx => h x (by have := (List.mem_filter.1 hx).2; simpa using this)⟩
  | succ n ih =>
    intro v; cases v with
    | nil => exact ih []
    | cons x l => cases x <;> exact ih l
omit [Att] [EnvOk] in
theorem putD_old {b : Nat} {D : List Dt} {s : St} {k : Nat} : ∀ (n : Nat) (v : List (Option (List Dt))) , AtD b v k s → AtD b (putD v n D) k s := by
  intro n v; induction v generalizing n k with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons x l ih =>
    rintro ⟨A, h, hA⟩
    cases n with
    | zero => cases x with
      | none => cases k with
        | zero => cases h
        | succ k => exact ⟨A, h, hA⟩
      | some B => cases k with
        | zero => cases h; exact ⟨_, rfl, fun x hx => hA x (List.mem_filter.1 hx).1⟩
        | succ k => exact ⟨A, h, hA⟩
    | succ n =>
      have e : putD (x :: l) (n + 1) D = x :: putD l n D := by cases x <;> rfl
      rw [e]
      cases k with
      | zero => exact ⟨A, h, hA⟩
      | succ k => exact ih (k := k) n ⟨A, h, hA⟩

omit [Att] [Env] [EnvOk] in
theorem actJ_jm {x : J} {s t : St} {k : Nat} (h : actJ x s = some (k, t)) : (k = 0 ∧ ftJ x = true) ∨ k = jm x := by
  cases x with
  | i y =>
    cases y <;> simp only [actJ, Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h <;> simp only [jm, ftJ] <;>
      first | (split <;> simp) | simp
  | cbzT a => simp only [actJ] at h; split at h <;> cases h; exact Or.inl ⟨rfl, rfl⟩
  | _ => simp only [actJ, Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h <;> simp only [jm, ftJ] <;>
      first | (split <;> simp) | simp
omit [Att] [Env] [EnvOk] in
theorem actJ_m {x : J} {s t : St} {k : Nat} (h : actJ x s = some (k, t)) : ∀ i, strJ x ≠ some i → t.m i = s.m i := by
  intro i hi
  cases x with
  | i y =>
    cases y <;> simp only [actJ, stepJ, step, Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      first | rfl | (split <;> rfl) | (simp only [strJ, ne_eq, Option.some.injEq] at hi; exact ite_eq_right (fun h => hi h.symm))
  | cbzT a => simp only [actJ] at h; split at h <;> cases h; rfl
  | _ => simp only [actJ, stepJ, Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> first | rfl | (split <;> rfl)
omit [Att] [Env] [EnvOk] in
theorem exC_m {c : List J} {k : Nat} {s t : St} (h : c.all (fun x => (strJ x).isNone) = true) (e : exC c k s = some t) : t.m = s.m := by
  induction c generalizing k s with
  | nil => cases e; rfl
  | cons x c ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases k with
    | succ k => exact ih h.2 e
    | zero =>
      by_cases hd : x = .done
      · subst hd; cases e; rfl
      · have : exC (x :: c) 0 s = match actJ x s with | none => none | some (k, t) => exC c k t := by cases x <;> first | rfl | exact absurd rfl hd
        rw [this] at e
        cases ha : actJ x s with
        | none => rw [ha] at e; cases e
        | some p =>
          rw [ha] at e; rw [ih h.2 e]; funext i
          exact actJ_m ha i (by have := h.1; cases hx : strJ x with | none => simp | some j => rw [hx] at this; cases this)
omit [Att] [Env] [EnvOk] in
theorem cold_str (g : G) (aw : Bool) : (coldCode g aw).toList.all (fun x => (strJ x).isNone) = true := by
  cases g with
  | gen o lw rw => cases o <;> cases lw <;> cases rw <;> cases aw <;> rfl
  | _ => cases aw <;> rfl

omit [Att] [EnvOk] in
/-- 枠が変わらなければ、表はそのまま成り立つ -/
theorem InvD.same {b : Nat} {D : List Dt} {s t : St} (h : InvD b D s) (hm : t.m = s.m) : InvD b D t := by
  intro x hx; obtain ⟨h1, h2⟩ := h x hx; exact ⟨h1, by unfold CellOk; rw [hm]; exact h2⟩
omit [Att] [EnvOk] in
theorem InvD.cells {b : Nat} {D D' : List Dt} {s t : St} (h : InvD b D s) (hb : ∀ i, i < b → t.m i = s.m i)
    (hs : ∀ x ∈ D', x ∈ D ∧ t.m (cv x.1) = s.m (cv x.1) ∧ t.m (cv x.1 + 1) = s.m (cv x.1 + 1)) : InvD b D' t := by
  intro x hx; obtain ⟨h0, e1, e2⟩ := hs x hx; obtain ⟨h1, h2⟩ := h x h0
  exact ⟨h1, by unfold CellOk; rw [pureE_congr hb h1, e1, e2]; exact h2⟩

omit [Att] [EnvOk] in
/-- **読みの仮定を外す**: 検査を通った並びでは、`WP` で言えたことが、仮定なしに言える -/
theorem WP.lift {b : Nat} (hcb : b ≤ CB) (hK : ∀ f s t, Env.K f s = some t → t.m = s.m) {c : List H} : ∀ {v : List (Option (List Dt))} {k : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop},
    chkD b c v = true → AtD b v k s → WP c k s T Q → WPs c k s T Q := by
  induction c with
  | nil => intro v k s T Q _ _ h; exact h
  | cons i c ih =>
    intro v k s T Q hc hv h
    obtain ⟨D, hD, hI⟩ := hv
    cases v with
    | nil => cases hD
    | cons x l =>
    cases k with
    | succ k =>
      have hD' : AtD b l k s := ⟨D, hD, hI⟩
      cases x with
      | none => exact ih (v := l) hc hD' h
      | some A =>
        have hc : (okD b i A && chkD b c (putD (if ft i then putD l 0 (adv b i A) else l) (jmH i) (adv b i A))) = true := hc
        rw [Bool.and_eq_true] at hc
        refine ih hc.2 (putD_old _ _ ?_) h
        split
        · exact putD_old _ _ hD'
        · exact hD'
    | zero =>
      have hx : x = some D := by simpa using hD
      subst hx
      have hc : (okD b i D && chkD b c (putD (if ft i then putD l 0 (adv b i D) else l) (jmH i) (adv b i D))) = true := hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨ho, hc⟩ := hc
      -- 次の状態の表から、残りへ
      have next : ∀ k2 t, ((k2 = 0 ∧ ft i = true) ∨ k2 = jmH i) → InvD b (adv b i D) t → WP c k2 t T Q → WPs c k2 t T Q := by
        intro k2 t hk ht hw
        refine ih hc ?_ hw
        rcases hk with ⟨rfl, hf⟩ | rfl
        · rw [ite_eq_left hf]; exact putD_old _ _ (putD_new ht 0 l)
        · exact putD_new ht _ _
      cases i with
      | call f =>
        refine ⟨h.1, ?_⟩; have h := h.2
        cases hk : Env.K f s with
        | none => rw [hk] at h; exact h
        | some t => rw [hk] at h; exact next 0 t (Or.inl ⟨rfl, rfl⟩) (hI.same (hK f s t hk)) h
      | tail f n =>
        refine ⟨h.1, ?_⟩; have h := h.2
        cases hk : Env.K f s with
        | none => rw [hk] at h; exact h
        | some t => rw [hk] at h; exact next n t (Or.inr rfl) (fun x hx => by cases hx) h
      | loop n =>
        refine ⟨h.1, ?_⟩; have h := h.2
        cases hk : Env.L s with
        | none => rw [hk] at h; exact h
        | some t => rw [hk] at h; exact next n t (Or.inr rfl) (fun x hx => by cases hx) h
      | stC k q e =>
        refine next 0 (putC k q s) (Or.inl ⟨rfl, rfl⟩) ?_ h.2
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨ho, h.1⟩
        · obtain ⟨hx, hn⟩ := List.mem_filter.1 hx
          have hn : x.1 ≠ k := by simpa using hn
          refine InvD.cells (D' := [x]) hI (fun i hi => ?_) (fun y hy => ?_) x (List.mem_singleton.2 rfl)
          · simp only [putC]; exact ite_eq_right (by unfold cv; split <;> omega)
          · have hy := List.mem_singleton.1 hy; subst hy
            refine ⟨hx, ?_, ?_⟩ <;> simp only [putC] <;> exact ite_eq_right (by unfold cv; split <;> omega)
      | ldC k q e =>
        have hm : (k, q, e) ∈ D := by simpa [okD] using ho
        exact next 0 _ (Or.inl ⟨rfl, rfl⟩) (hI.same rfl) (h (hI _ hm).2)
      | trapEq =>
        rw [WP.cons rfl] at h; rw [WPs.cons rfl]; simp only [actH] at h ⊢
        cases hz : s.z
        · rw [hz] at h; exact next 0 s (Or.inl ⟨rfl, rfl⟩) hI h
        · rw [hz] at h; exact h
      | trapNz r =>
        rw [WP.cons rfl] at h; rw [WPs.cons rfl]; simp only [actH] at h ⊢
        by_cases hz : s.r r = 0
        · rw [ite_eq_left hz] at h ⊢; exact next 0 s (Or.inl ⟨rfl, rfl⟩) hI h
        · rw [ite_eq_right hz] at h ⊢; exact h
      | cold o g aw =>
        rw [WP.cons rfl] at h; rw [WPs.cons rfl]; simp only [actH] at h ⊢
        cases hsv : s.v
        · rw [hsv] at h; exact next 0 s (Or.inl ⟨rfl, rfl⟩) hI h
        · rw [hsv] at h; simp only [ite_true] at h ⊢
          cases he : exC (coldCode g aw).toList 0 s with
          | none => rw [he] at h; exact h
          | some t => rw [he] at h; exact next 1 t (Or.inr rfl) (hI.same (exC_m (cold_str g aw) he)) h
      | j x =>
        rw [WP.cons rfl] at h; rw [WPs.cons rfl]; simp only [actH] at h ⊢
        cases ha : actJ x s with
        | none => rw [ha] at h; exact h
        | some p =>
          obtain ⟨k2, t⟩ := p
          rw [ha] at h
          refine next k2 t (actJ_jm ha) ?_ h
          simp only [adv]
          cases hs : strJ x with
          | none => exact hI.same (funext fun i => actJ_m ha i (by rw [hs]; simp))
          | some j =>
            simp only
            split
            · intro x hx; cases hx
            · rename_i hj
              refine hI.cells (fun i hi => actJ_m ha i (by rw [hs]; simp; omega)) (fun y hy => ?_)
              obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h2
              exact ⟨h1, actJ_m ha _ (by rw [hs]; simp; exact h2.1), actJ_m ha _ (by rw [hs]; simp; exact h2.2)⟩

def isLd : H → Bool
  | .ldC _ _ _ => true
  | _ => false
omit [Att] [EnvOk] in
/-- 預け場所を読まない並びでは、仮定はもともと無い -/
theorem WP.plain {c : List H} {k : Nat} {s : St} {T : Prop} {Q : Nat → St → Prop} (hc : c.all (fun i => !isLd i) = true) (h : WP c k s T Q) : WPs c k s T Q := by
  induction c generalizing k s with
  | nil => exact h
  | cons i c ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hc
    cases k with
    | succ k => exact ih hc.2 h
    | zero =>
      by_cases hi : isCtl i = false
      · rw [WP.cons hi] at h; rw [WPs.cons (by cases i <;> first | rfl | cases hi)]
        cases ha : actH i s with
        | none => rw [ha] at h; exact h
        | some p => rw [ha] at h; exact ih hc.2 h
      · cases i <;> first | exact absurd rfl hi | skip
        case stC => exact ih hc.2 h.2
        case ldC => exact absurd hc.1 (by simp [isLd])
        all_goals
          refine ⟨h.1, ?_⟩; have h := h.2
          split at h <;> first | exact h | exact ih hc.2 h

/-! ## 式の翻訳の正しさ(続き) -/

/-- 項の種類の見分けは正しい -/
theorem opd_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) {x f : W} (h : PostE Γ (imay Γ e) e (semE m e) x f) :
    decK (kd Γ e) x f = semE m e ∧ pre (kd Γ e) x ∧ (present (kd Γ e) x f = true → Opd (cint e) (isK (kd Γ e)) x) := by
  have hv := (an_ok hΓ hw).2
  -- 1 語で `!_` にならない時
  have one : semE m e = some x.toInt → imay Γ e = false → mu Γ e = false →
      decK (kd Γ e) x f = semE m e ∧ pre (kd Γ e) x ∧ (isK (kd Γ e) = false → x.toInt ≠ -(2 ^ 63)) := by
    intro hs hi hm
    unfold kd; rw [hi, hm]; simp only [Bool.false_eq_true, ite_false]
    cases hn : nomin Γ e
    · exact ⟨hs.symm, trivial, fun h => by simp [isK] at h⟩
    · have := nomin_ok hΓ hw hn hs
      exact ⟨hs.symm, mt (niche_iff x).1 this, fun _ => this⟩
  -- 1 語の読み(`NICHE` は `!_`)の時
  have two : decode x = semE m e → imay Γ e = false →
      decK (kd Γ e) x f = semE m e ∧ pre (kd Γ e) x ∧ (present (kd Γ e) x f = true → isK (kd Γ e) = false → x.toInt ≠ -(2 ^ 63)) := by
    intro hs hi
    cases hm : mu Γ e
    · obtain ⟨z, hz⟩ := hv hm
      rw [hz] at hs
      have h1 := decode_some hs
      obtain ⟨a, b, c⟩ := one (by rw [hz, h1.2]) hi hm
      exact ⟨a, b, fun _ => c⟩
    · unfold kd; rw [hi, hm]; simp only [Bool.false_eq_true, ite_false, ite_true]
      exact ⟨hs, trivial, fun hp _ => mt (niche_iff x).2 (by simpa [present] using hp)⟩
  have main : decK (kd Γ e) x f = semE m e ∧ pre (kd Γ e) x ∧ (present (kd Γ e) x f = true → isK (kd Γ e) = false → x.toInt ≠ -(2 ^ 63)) := by
    cases e with
    | lit n => obtain ⟨a, b, c⟩ := one h rfl rfl; exact ⟨a, b, fun _ => c⟩
    | var k => obtain ⟨a, b, c⟩ := one h rfl rfl; exact ⟨a, b, fun _ => c⟩
    | neg a => exact two h rfl
    | op o l r =>
      cases hi : imay Γ (.op o l r)
      · rw [hi] at h; exact two h hi
      · rw [hi] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | cmp c l r =>
      cases hi : imay Γ (.cmp c l r)
      · rw [hi] at h; exact two h hi
      · rw [hi] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | neV l r =>
      cases hi : imay Γ (.neV l r)
      · rw [hi] at h; exact two h hi
      · rw [hi] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | ch3 c1 c2 a b e =>
      cases hi : imay Γ (.ch3 c1 c2 a b e)
      · rw [hi] at h; exact two h hi
      · rw [hi] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | sh k q e =>
      cases hi : imay Γ (.sh k q e)
      · rw [hi] at h; exact two h hi
      · rw [hi] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | rf k q e =>
      cases hi : imay Γ (.rf k q e)
      · rw [hi] at h; exact two h hi
      · rw [hi] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | sel c v =>
      cases hi : imay Γ (.sel c v)
      · rw [hi] at h; simp only [PostE, Bool.false_eq_true, ite_false] at h
        cases hm : mu Γ (.sel c v)
        · rw [hm] at h; simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨a, b, c⟩ := one h hi hm; exact ⟨a, b, fun _ => c⟩
        · rw [hm] at h; simp only [ite_true] at h; exact two h hi
      · rw [hi] at h; simp only [PostE, ite_true] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | alt c v =>
      cases hi : imay Γ (.alt c v)
      · rw [hi] at h; simp only [PostE, Bool.false_eq_true, ite_false] at h
        cases hm : mu Γ (.alt c v)
        · rw [hm] at h; simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨a, b, c⟩ := one h hi hm; exact ⟨a, b, fun _ => c⟩
        · rw [hm] at h; simp only [ite_true] at h; exact two h hi
      · rw [hi] at h; simp only [PostE, ite_true] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | callN g as =>
      cases hi : imay Γ (.callN g as)
      · rw [hi] at h; simp only [PostE, Bool.false_and, Bool.false_eq_true, ite_false] at h
        cases hm : mu Γ (.callN g as)
        · rw [hm] at h; simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨a, b, c⟩ := one h hi hm; exact ⟨a, b, fun _ => c⟩
        · rw [hm] at h; simp only [ite_true] at h; exact two h hi
      · rw [hi] at h; simp only [PostE, hi, Bool.and_self, ite_true] at h
        unfold kd; rw [hi]; simp only [ite_true]
        exact ⟨h, trivial, fun _ h2 => by simp [isK] at h2⟩
    | _ => exact absurd hw (by simp [wfA])
  obtain ⟨a, b, c⟩ := main
  refine ⟨a, b, fun hp => ?_⟩
  have hs : semE m e = some x.toInt := by rw [← a, decK_eq _ _ _ b, hp]; rfl
  have hl : ∀ n, cint e = some n → x.toInt = n ∧ -M ≤ n := by
    intro n hn; obtain ⟨h1, h2, -⟩ := cint_sem (m := m) hw hn; rw [hs] at h1; cases h1; exact ⟨rfl, h2⟩
  exact ⟨fun n hn => (hl n hn).1, fun n hn => by have := hl n hn; unfold M at this; omega, c hp⟩

omit [EnvOk] in
omit [Att] in
/-- 演算 5 つをまとめる -/
theorem core_ok (o : AOp) (kl kr : K) (aw : Bool) (lc rc : Option Int) (x y : W) (s : St)
    (hl : Opd lc (isK kl) x) (hr : Opd rc (isK kr) y) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    CoreOk (core o kl aw (rc.isSome && rc != some 0) (rc.isSome && rc != some (-1)) (bigL rc)
      (guardOf o lc rc (isK kl) (isK kr))) aw (arithIntD o x.toInt y.toInt) s := by
  cases o
  · exact core_add_ok kl aw _ _ _ lc rc _ _ x y s hl hr h9 h10
  · exact core_sub_ok kl aw _ _ _ lc rc _ _ x y s hl hr h9 h10
  · exact core_mul_ok kl aw _ _ _ lc rc _ _ x y s hl hr h9 h10
  · cases rc with
    | none => exact core_div_ok kl aw _ _ _ _ x y s hl.ne (by simp) (by simp) (by simp [bigL]) h9 h10
    | some c =>
      have := hr.lit c rfl
      exact core_div_ok kl aw _ _ _ _ x y s hl.ne (by simp [this]) (by simp [this]) (by simp [this, bigL]) h9 h10
  · cases rc with
    | none => exact core_mod_ok kl aw _ _ _ _ x y s (by simp) h9 h10
    | some c => have := hr.lit c rfl; exact core_mod_ok kl aw _ _ _ _ x y s (by simp [this]) h9 h10

omit [EnvOk] in
omit [Att] in
/-- 符号の尾 -/
theorem negP_ok {m : Bool} {nm : Bool} {v : Option Int} {x : W} {s : St} {T : Prop} (h0 : s.r 0 = x)
    (hm : m = true → decode x = v) (hm' : m = false → v = some x.toInt) (hn : m = false → nm = true → x ≠ NICHE) :
    WP (negP m nm) 0 s T (fun k t => k = 0 ∧ t.m = s.m ∧ decode (t.r 0) = negD v) := by
  refine WP.ofEx (by cases m <;> cases nm <;> rfl) ?_
  have hx := toInt_bounds x
  by_cases hN : x = NICHE
  · have hN' := (niche_iff x).1 hN
    have hz : 0 - x = NICHE := by rw [hN]; decide
    have goal : ∀ r : W, r = NICHE → decode r = negD v := by
      intro r hr
      have e1 : decode r = none := by rw [hr]; simp [decode]
      rw [e1]
      cases m
      · rw [hm' rfl, hN']; exact (clampD_none _ (by omega)).symm
      · rw [← hm rfl, hN]; simp [decode, negD]
    cases m
    · cases nm
      · have hz' := eq_true hz
        simp [WP, negP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, h0]
        simp only [show (-x = NICHE) = True by simpa using hz, decide_true]
        simp [ex, actH, actJ, stepJ, step, St.set]
        exact goal _ (by simpa using hz)
      · exact absurd hN (hn rfl rfl)
    · cases nm <;> simp [WP, negP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, h0, eq_true hN] <;> exact goal _ hN
  · have hN' := mt (niche_iff x).2 hN
    have hz : (0 - x).toInt = -x.toInt := by rw [BitVec.toInt_sub]; simp only [Int.bmod_def]; simp; omega
    have hv : v = some x.toInt := by
      cases m
      · exact hm' rfl
      · rw [← hm rfl]; simp [decode, hN]
    have hzn : ¬ (0 - x = NICHE) := by rw [niche_iff, hz]; omega
    have goal : decode (0 - x) = negD v := by
      rw [hv]; simp only [negD]; rw [clampD_some _ (by omega), ← hz]; simp only [decode]; exact ite_eq_right hzn
    cases m <;> cases nm <;> simp [WP, negP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, h0, hN] <;>
      (try simp only [show (-x = NICHE) = False by simpa using hzn, decide_false, Bool.not_false, ite_true]) <;> (try simp [ex]) <;> simpa using goal

omit [Att] in
/-- 符号の尾(対で受けた比べの値) -/
theorem negQ_ok {v : Option Int} {s : St} {T : Prop} (hd : decodeP (s.r 0) (s.r 17) = v) :
    WP negQ 0 s T (fun k t => k = 0 ∧ t.m = s.m ∧ decode (t.r 0) = negD v) := by
  refine WP.ofEx rfl ?_
  have hx := toInt_bounds (s.r 0)
  by_cases hN : s.r 0 = NICHE
  · by_cases hf : s.r 17 = 0#64
    · have hv : v = none := by rw [← hd]; simp [decodeP, hN, hf]
      subst hv
      simp [WP, negQ, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hN, hf, decode, negD]
    · have hv : v = some (-(2 ^ 63)) := by rw [← hd]; simp [decodeP, hN, hf]; rfl
      subst hv
      have hc : negD (some (-(2 ^ 63))) = none := by simp only [negD]; exact clampD_none _ (by omega)
      rw [hc]
      simp [WP, negQ, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hN, hf, decode]
  · have hv : v = some (s.r 0).toInt := by rw [← hd]; simp [decodeP, hN]
    have hN' := mt (niche_iff (s.r 0)).2 hN
    have hz : (0 - s.r 0).toInt = -(s.r 0).toInt := by rw [BitVec.toInt_sub]; simp only [Int.bmod_def]; simp; omega
    have hzn : ¬ (0 - s.r 0 = NICHE) := by rw [niche_iff, hz]; omega
    have goal : decode (0 - s.r 0) = negD v := by
      rw [hv]; simp only [negD]; rw [clampD_some _ (by omega), ← hz]; simp only [decode]; exact ite_eq_right hzn
    simp [WP, negQ, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hN]
    (try simp only [show (-(s.r 0) = NICHE) = False by simpa using hzn, decide_false, Bool.not_false, ite_true]) <;> (try simp [ex]) <;> simpa using goal

/-- 尾を式の値へつなぐ: 左(x9・x16)と右(x10・x17)に項の値が置かれていれば、尾の後に演算の値が置かれる -/
theorem op_tail {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {o : AOp} {l r : E} {aw : Bool} (hwl : wfA base m l) (hwr : wfA base m r) {x fx y fy : W} {s : St}
    (hl : PostE Γ (imay Γ l) l (semE m l) x fx) (hr : PostE Γ (imay Γ r) r (semE m r) y fy)
    (h9 : s.r 9 = x) (h10 : s.r 10 = y) (h16 : imay Γ l = true → s.r 16 = fx) (h17 : imay Γ r = true → s.r 17 = fy) :
    CoreOk (tailP o (kd Γ l) (kd Γ r) (mu Γ l) (mu Γ r) aw ((cint r).isSome && cint r != some 0) ((cint r).isSome && cint r != some (-1))
      (bigL (cint r)) (guardOf o (cint l) (cint r) (isK (kd Γ l)) (isK (kd Γ r))))
      aw (semE m (.op o l r)) s := by
  obtain ⟨a1, a2, a3⟩ := opd_ok hΓ hwl hl
  obtain ⟨b1, b2, b3⟩ := opd_ok hΓ hwr hr
  have hp : ∀ e : E, kd Γ e = .pair → imay Γ e = true := by
    intro e h; unfold kd at h; cases hi : imay Γ e
    · rw [hi] at h; simp only [Bool.false_eq_true, ite_false] at h; split at h; cases h; split at h <;> cases h
    · rfl
  simp only [semE]; rw [← a1, ← b1]
  have hU : ∀ e : E, mu Γ e = true → isU (kd Γ e) = true := by
    intro e h; unfold kd; rw [h]; cases imay Γ e <;> rfl
  have hu : ∀ {e : E} {x f : W}, wfA base m e → decK (kd Γ e) x f = semE m e → pre (kd Γ e) x → mu Γ e = false → present (kd Γ e) x f = true := by
    intro e x f hw a b hm
    obtain ⟨z, hz⟩ := (an_ok (m := m) hΓ hw).2 hm
    rw [hz, decK_eq _ _ _ b] at a
    cases hp : present (kd Γ e) x f
    · rw [hp] at a; cases a
    · rfl
  exact tail_ok o (kd Γ l) (kd Γ r) (mu Γ l) (mu Γ r) aw _ _ _ _ x fx y fy s (hU l) (hU r) (hu hwl a1 a2) (hu hwr b1 b2) a2 b2 h9 h10 (fun h => h16 (hp l h)) (fun h => h17 (hp r h))
    (fun p1 p2 s' e9 e10 => core_ok o (kd Γ l) (kd Γ r) aw (cint l) (cint r) x y s' (a3 p1) (b3 p2) e9 e10)

omit [EnvOk] in
theorem simple_facts (Γ : Ctx) {r : E} (h : simpleP r = true) : imay Γ r = false ∧ ∀ (m : Nat → W) (base : Nat), wfA base m r →
    ∀ (s : St) (k : Nat), s.m = m → ∃ t, actH (SirZP.h (loadP k r)) s = some (0, t) ∧ t.m = s.m ∧ (∀ i, i ≠ k → t.r i = s.r i) ∧ PostE Γ false r (semE m r) (t.r k) (t.r 17) := by
  have ofI : ∀ {n : Int}, -M ≤ n → n ≤ M → (BitVec.ofInt 64 n).toInt = n := by intro n h1 h2; unfold M at *; exact toInt_ofInt' n (by omega)
  cases r with
  | lit n =>
    refine ⟨rfl, fun m base hw s k hm => ⟨_, rfl, rfl, fun i hi => by simp [loadP, stepJ, step, St.set, hi], ?_⟩⟩
    have h1 : 0 ≤ n := hw.1
    simp only [PostE, semE, loadP, stepJ, step, St.set, ite_true]; rw [ofI (by unfold M; omega) hw.2]
  | var j =>
    refine ⟨rfl, fun m base hw s k hm => ⟨_, rfl, rfl, fun i hi => by simp [loadP, stepJ, step, St.set, hi], ?_⟩⟩
    simp only [PostE, semE, loadP, stepJ, step, St.set, ite_true]; rw [hm]
  | neg a =>
    cases a with
    | lit n =>
      refine ⟨rfl, fun m base hw s k hm => ⟨_, rfl, rfl, fun i hi => by simp [loadP, stepJ, step, St.set, hi], ?_⟩⟩
      have h1 : 0 ≤ n := hw.1; have h2 : n ≤ M := hw.2
      have e := ofI (n := -n) (by unfold M at *; omega) (by unfold M at *; omega)
      simp only [PostE, semE, negD, loadP, stepJ, step, St.set, ite_true]
      rw [clampD_eq (by unfold MINI M at *; omega), ← e]
      simp only [decode, e]
      exact ite_eq_right (by rw [niche_iff, e]; unfold M at *; omega)
    | _ => cases h
  | _ => cases h

omit [Att] [EnvOk] in
theorem wp_act {i : H} {s t : St} {T : Prop} {Q : Nat → St → Prop} (h : actH i s = some (0, t)) (hq : Q 0 t) (hi : isCtl i = false := by rfl) : WP [i] 0 s T Q := by
  rw [WP.cons hi, h]; exact hq

/-- 1 語で受ける時の読み -/
theorem post_word {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) {x f : W} (h : PostE Γ false e (semE m e) x f) :
    (mu Γ e = true → decode x = semE m e) ∧ (mu Γ e = false → semE m e = some x.toInt) := by
  have hv := (an_ok hΓ hw).2
  have fromDec : decode x = semE m e → mu Γ e = false → semE m e = some x.toInt := by
    intro hd hu; obtain ⟨z, hz⟩ := hv hu; rw [hz] at hd ⊢; rw [(decode_some hd).2]
  cases e with
  | lit n => exact ⟨fun h => (by cases h), fun _ => h⟩
  | var k => exact ⟨fun h => (by cases h), fun _ => h⟩
  | neg a => exact ⟨fun _ => h, fromDec h⟩
  | op o l r => exact ⟨fun _ => h, fromDec h⟩
  | cmp c l r => exact ⟨fun _ => h, fromDec h⟩
  | neV l r => exact ⟨fun _ => h, fromDec h⟩
  | ch3 c1 c2 a b e => exact ⟨fun _ => h, fromDec h⟩
  | sh k q e => exact ⟨fun _ => h, fromDec h⟩
  | rf k q e => exact ⟨fun _ => h, fromDec h⟩
  | sel c e => simp only [PostE, Bool.false_eq_true, ite_false] at h; exact ⟨fun hu => by rw [hu] at h; exact h, fun hu => by rw [hu] at h; exact h⟩
  | alt c e => simp only [PostE, Bool.false_eq_true, ite_false] at h; exact ⟨fun hu => by rw [hu] at h; exact h, fun hu => by rw [hu] at h; exact h⟩
  | callN g as =>
    simp only [PostE, Bool.false_and, Bool.false_eq_true, ite_false] at h
    exact ⟨fun hu => by rw [hu] at h; exact h, fun hu => by rw [hu] at h; exact h⟩
  | _ => exact absurd hw (by simp [wfA])

/-! ### 比べの値 -/

/-- 預けた項: 後で(枠の `base + d + opdM` より前が同じ状態から)取り出せば、値の語がレジスタに、印が枠にある -/
def Ldd (Γ : Ctx) (base d : Nat) (q : Bool) (e : E) (v : Option Int) (m : Nat → W) : Prop :=
  ∀ (u : St) (reg : Nat), (∀ i, i < base + d + opdM q e → u.m i = m i) →
    ∃ x f u', actH (h (opdL base d reg e)) u = some (0, u') ∧ u'.m = u.m ∧ u'.r reg = x ∧ (∀ i, i ≠ reg → u'.r i = u.r i) ∧
      PostE Γ q e v x f ∧ (q = true → u.m (base + d + 1) = f)

omit [EnvOk] in
theorem opdG_ok {Γ : Ctx} {base d : Nat} {q : Bool} {e : E} {s : St} (hq : q = true → imay Γ e = true) (hw : wfA base s.m e)
    (hc : WP (compP Γ base q d e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ PostE Γ q e (semE s.m e) (t.r 0) (t.r 17))) :
    WP (opdG Γ base d q e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ Ldd Γ base d q e (semE s.m e) t.m) := by
  cases hs : simpleP e
  · simp only [opdG, stG, hs, Bool.false_eq_true, ite_false]
    apply WP.append
    refine WP.mono hc id ?_
    rintro k t ⟨rfl, hm, hp⟩
    refine WP.append (a := [h (.str 0 (base + d))]) (wp_act rfl ?_)
    generalize hS1 : stepJ (.i (.str 0 (base + d))) t = s1
    have r1 : s1.r = t.r := by rw [← hS1]; rfl
    have m1 : s1.m (base + d) = t.r 0 := by rw [← hS1]; simp [stepJ, step]
    have m1' : ∀ i, i < base + d → s1.m i = s.m i := by intro i hi; rw [← hm i hi, ← hS1]; simp [stepJ, step]; omega
    have hL : ∀ (t' : St), t'.m (base + d) = t.r 0 → (q = true → t'.m (base + d + 1) = t.r 17) → Ldd Γ base d q e (semE s.m e) t'.m := by
      intro t' h0 h1 u reg hu
      have hN : 1 ≤ opdM q e := by simp only [opdM, hs, Bool.false_eq_true, ite_false]; split <;> omega
      refine ⟨t.r 0, t.r 17, stepJ (.i (.ldr reg (base + d))) u, by simp only [opdL, hs, Bool.false_eq_true, ite_false]; rfl, rfl, ?_, ?_, hp, ?_⟩
      · simp [stepJ, step, St.set]; rw [hu _ (by omega)]; exact h0
      · intro i hi; simp [stepJ, step, St.set, hi]
      · intro hi
        have hN2 : opdM q e = 2 := by simp only [opdM, hs, hi, Bool.false_eq_true, ite_false, ite_true]
        rw [hu _ (by omega)]; exact h1 hi
    cases hi : q
    · rw [hi] at hL; exact ⟨rfl, m1', hL s1 m1 (fun h => by cases h)⟩
    · rw [hi] at hL; refine wp_act rfl ⟨rfl, ?_, hL _ ?_ ?_⟩
      · intro i hi; rw [← m1' i hi]; simp [stepJ, step]; omega
      · simp [stepJ, step]; exact m1
      · intro _; simp [stepJ, step, r1]
  · simp only [opdG, hs, ite_true]
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    intro u reg hu
    obtain ⟨hi, hf⟩ := simple_facts Γ hs
    have hq0 : q = false := by cases q
                               · rfl
                               · rw [hq rfl] at hi; cases hi
    obtain ⟨t, h1, h2, h3, h4⟩ := hf u.m base (wfA_congr hw (fun i hi => hu i (by omega))) u reg rfl
    refine ⟨t.r reg, t.r 17, t, by simp only [opdL, hs, ite_true]; exact h1, h2, rfl, h3, ?_, fun h => by rw [hq0] at h; cases h⟩
    rw [hq0, ← semE_congr hw (fun i hi => hu i (by omega))]; exact h4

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

/-- 同じ事を、印を頼んだか `q` で -/
theorem read_g {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) {q : Bool} (hq : q = true → imay Γ e = true) {x f : W} (hp : PostE Γ q e (semE m e) x f) :
    (mu Γ e = false → (semE m e).isSome = true) ∧
    (mu Γ e = true → q = false → (semE m e).isSome = decide (x ≠ NICHE)) ∧
    (q = true → (semE m e).isSome = (decide (x ≠ NICHE) || decide (f ≠ 0))) ∧
    ((semE m e).isSome = true → semE m e = some x.toInt) := by
  cases q
  · obtain ⟨p1, p2⟩ := post_word hΓ hw hp
    refine ⟨fun hm => by rw [p2 hm]; rfl, fun hm _ => ?_, fun h => (by cases h), fun hs => ?_⟩
    · rw [← p1 hm]; simp only [decode]; by_cases hx : x = NICHE <;> simp [hx]
    · cases hm : mu Γ e
      · exact p2 hm
      · have h1 := p1 hm; rw [← h1] at hs ⊢; simp only [decode] at hs ⊢; by_cases hx : x = NICHE <;> simp [hx] at hs ⊢
  · have hi := hq rfl
    obtain ⟨a, -, c, d⟩ := unit_read hΓ hw (by rw [hi]; exact hp)
    exact ⟨a, fun _ h => (by cases h), fun _ => c hi, d⟩

theorem unitG_ok {Γ : Ctx} {m : Nat → W} {base d reg n : Nat} {q : Bool} {e : E} {s : St} {T : Prop} (hΓ : GSP base m Γ) (hw : wfA base m e) (hq : q = true → imay Γ e = true) {x f : W}
    (hp : PostE Γ q e (semE m e) x f) (hx : s.r reg = x) (hf : q = true → s.m (base + d + 1) = f) (h13 : mu Γ e = true → s.r 13 = NICHE) :
    WP (unitG Γ base d reg n q e) 0 s T (fun k t => k = (if (semE m e).isSome = true then 0 else n) ∧ t.m = s.m ∧ ∀ i, i ≠ 16 → t.r i = s.r i) := by
  obtain ⟨u1, u3, u4, -⟩ := read_g hΓ hw hq hp
  unfold unitG
  cases hm : mu Γ e
  · simp only [Bool.false_eq_true, ite_false]; rw [u1 hm]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · simp only [ite_true]
    have h13 := h13 hm
    cases hi : q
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
theorem unitG_len (Γ : Ctx) (base d reg n n' : Nat) (q : Bool) (e : E) : (unitG Γ base d reg n q e).length = (unitG Γ base d reg n' q e).length := by
  unfold unitG; split
  · split <;> rfl
  · rfl

omit [Att] [Env] [EnvOk] in
theorem skip_b (b : Bool) (n : Nat) : (if (!b) = true then n + 1 - 1 else 0) = if b = true then 0 else n := by cases b <;> simp

omit [EnvOk] in
theorem Ldd.up {Γ : Ctx} {base d : Nat} {q : Bool} {e : E} {v : Option Int} {m m' : Nat → W} (h : Ldd Γ base d q e v m) (hm : ∀ i, i < base + d + opdM q e → m' i = m i) : Ldd Γ base d q e v m' :=
  fun u reg hu => h u reg (fun i hi => by rw [hu i hi, hm i hi])

/-- 置いてある 2 つの項の比べ -/
theorem pairG_ok {Γ : Ctx} {base dl dr n : Nat} {ql qr : Bool} {c : CmpOp} {l r : E} {m : Nat → W} {t2 : St} {T : Prop} (hΓ : GSP base m Γ) (hwl : wfA base m l) (hwr : wfA base m r) (hql : ql = true → imay Γ l = true) (hqr : qr = true → imay Γ r = true)
    (tl : Ldd Γ base dl ql l (semE m l) t2.m) (tr : Ldd Γ base dr qr r (semE m r) t2.m) :
    WP (pairG Γ base dl dr n ql qr c l r) 0 t2 T (fun k t => k = (if trC c (semE m l) (semE m r) = true then 0 else n) ∧ t.m = t2.m) := by
  unfold pairG; simp only
  obtain ⟨x, fx, u1, a1, a2, a3, a4, a5, a6⟩ := tl t2 9 (fun i hi => rfl)
  obtain ⟨y, fy, u2, b1, b2, b3, b4, b5, b6⟩ := tr u1 10 (fun i hi => by rw [a2])
  have hload : WP [h (opdL base dl 9 l), h (opdL base dr 10 r)] 0 t2 T (fun k t => k = 0 ∧ t = u2) := by
    simp only [WP, ex, a1, b1]; exact ⟨trivial, trivial⟩
  apply WP.append
  refine WP.mono hload id ?_
  rintro k t' ⟨rfl, rfl⟩
  have h9 : t'.r 9 = x := by rw [b4 9 (by omega)]; exact a3
  have hm : t'.m = t2.m := by rw [b2, a2]
  -- 印のビット列
  apply WP.append
  have h13 : WP (if (mu Γ l || mu Γ r) = true then [h (.movz 13)] else []) 0 t' (T)
      (fun k t => k = 0 ∧ t.m = t'.m ∧ t.r 9 = x ∧ t.r 10 = y ∧ ((mu Γ l || mu Γ r) = true → t.r 13 = NICHE)) := by
    cases hu : (mu Γ l || mu Γ r)
    · exact ⟨rfl, rfl, h9, b3, fun h => by cases h⟩
    · refine wp_act rfl ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp [stepJ, step, St.set, h9, b3]
  refine WP.mono h13 id ?_
  rintro k t3 ⟨rfl, m3, r9, r10, r13⟩
  -- 左
  apply WP.append
  refine WP.mono (unitG_ok hΓ hwl hql a5 r9 (fun hi => by rw [m3, hm, ← a6 hi]) (fun hu => r13 (by simp [hu]))) id ?_
  rintro k t4 ⟨rfl, m4, e4⟩
  have sl := (read_g hΓ hwl hql a5).2.2.2
  have sr := (read_g hΓ hwr hqr b5).2.2.2
  have frame : t4.m = t2.m := by rw [m4, m3, hm]
  cases hvl : semE m l with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, trC]
    refine WP.skip (k := n) (by simp; omega) ⟨rfl, frame⟩
  | some zl =>
    have hxl : x.toInt = zl := by have := sl (by rw [hvl]; rfl); rw [hvl] at this; cases this; rfl
    simp only [Option.isSome_some, ite_true]
    -- 右
    apply WP.append
    refine WP.mono (unitG_ok hΓ hwr hqr b5 (s := t4) (by rw [e4 10 (by omega)]; exact r10) (fun hi => by rw [m4, m3, b2, ← b6 hi]) (fun hu => by rw [e4 13 (by omega)]; exact r13 (by simp [hu]))) id ?_
    rintro k t5 ⟨rfl, m5, e5⟩
    have frame5 : t5.m = t2.m := by rw [m5]; exact frame
    cases hvr : semE m r with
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

/-- 比べの値: 項を預けた後 -/
theorem valCmp_ok {Γ : Ctx} {base d dr : Nat} {aw ql qr : Bool} {c : CmpOp} {l r : E} {m : Nat → W} {t2 : St} (hΓ : GSP base m Γ) (hwl : wfA base m l) (hwr : wfA base m r)
    (hql : ql = true → imay Γ l = true) (hqr : qr = true → imay Γ r = true) (hqa : ql = true → aw = true)
    (tl : Ldd Γ base d ql l (semE m l) t2.m) (tr : Ldd Γ base dr qr r (semE m r) t2.m) :
    WP (valCmp Γ base d dr aw ql qr c l r) 0 t2 (semE m (.cmp c l r) = some MINI) (fun k t => k = 0 ∧ t.m = t2.m ∧ RP aw (semE m (.cmp c l r)) (t.r 0) (t.r 17)) := by
  unfold valCmp; simp only
  generalize hU : ([h (.movz 0)] ++ (if aw = true then [.j (.mov0 17)] else []) : List H) = U
  generalize hG : (if aw = true then [.j (.mov1 17)] else if (!mu Γ l && !nomin Γ l) = true then [h (.movz 13), h (.cmpR 0 13), .trapEq] else [] : List H) = G
  apply WP.append
  refine WP.mono (pairG_ok hΓ hwl hwr hql hqr tl tr) id ?_
  rintro k t ⟨rfl, tm⟩
  cases hc : trC c (semE m l) (semE m r)
  · -- 外れ
    have hs : semE m (.cmp c l r) = none := by simp only [semE, hc]; rfl
    simp only [Bool.false_eq_true, ite_false]
    rw [hs]
    apply WP.append
    refine WP.skip (k := 0) (by simp) ?_
    rw [← hU]
    cases aw
    · exact ⟨rfl, tm, by simp [RP, decode, stepJ, step, St.set]⟩
    · exact ⟨rfl, tm, by simp [RP, decodeP, stepJ, step, St.set]⟩
  · have hs : semE m (.cmp c l r) = semE m l := by simp only [semE, hc, ite_true]
    simp only [ite_true]
    rw [hs]
    have hsome : (semE m l).isSome = true := by
      cases hl : semE m l with
      | none => rw [hl] at hc; cases hc
      | some z => rfl
    obtain ⟨x, f, u, a1, a2, a3, a4, a5, a6⟩ := tl t 0 (fun i _ => by rw [tm])
    obtain ⟨-, r2, -, r4⟩ := read_g hΓ hwl hql a5
    have hx : semE m l = some x.toInt := r4 hsome
    rw [hx]
    apply WP.append; apply WP.append
    refine wp_act a1 ?_
    apply WP.append
    have fin : ∀ w : St, w.m = t2.m → w.r 0 = x → (if aw = true then w.r 17 = 1#64 else x ≠ NICHE) →
        WP [h (.b (U.length + 1))] 0 w (some x.toInt = some MINI) (fun k t => WP U k t (some x.toInt = some MINI) (fun k t => k = 0 ∧ t.m = t2.m ∧ RP aw (some x.toInt) (t.r 0) (t.r 17))) := by
      intro w wm w0 w1
      refine wp_b ?_
      refine WP.skip (k := 0) (by simp) ⟨rfl, wm, ?_⟩
      rw [w0]
      cases aw
      · have w1 : x ≠ NICHE := w1
        simp only [RP, Bool.false_eq_true, ite_false, decode]; exact ite_eq_right w1
      · have w1 : w.r 17 = 1#64 := w1
        by_cases hn : x = NICHE
        · simp [RP, decodeP, hn, w1]; rw [toInt_niche]; rfl
        · simp [RP, decodeP, hn]
    rw [← hG]
    cases haw : aw
    · rw [haw] at fin
      have ql0 : ql = false := by cases hh : ql
                                  · rfl
                                  · rw [hqa hh] at haw; cases haw
      simp only [Bool.false_eq_true, ite_false] at fin ⊢
      cases hg : (!mu Γ l && !nomin Γ l)
      · simp only [Bool.false_eq_true, ite_false]
        refine fin u (by rw [a2, tm]) a3 ?_
        cases hm : mu Γ l
        · have hn : nomin Γ l = true := by simpa [hm] using hg
          intro hh; exact nomin_ok hΓ hwl hn hx (by rw [hh, toInt_niche]; rfl)
        · have := r2 hm ql0; rw [hsome] at this; simpa using this.symm
      · simp only [ite_true]
        by_cases hn : x = NICHE
        · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, a3, hn]; rw [toInt_niche]; rfl
        · have : WP [h (.movz 13), h (.cmpR 0 13), H.trapEq] 0 u (some x.toInt = some MINI) (fun k w => k = 0 ∧ w.m = u.m ∧ w.r 0 = x) := by
            simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, a3, hn]
          refine WP.mono this id ?_
          rintro k w ⟨rfl, w1, w2⟩
          exact fin w (by rw [w1, a2, tm]) w2 hn
    · rw [haw] at fin
      simp only [ite_true] at fin ⊢
      exact wp_act rfl (fin _ (by show u.m = _; rw [a2, tm]) (by simp [stepJ, St.set, a3]) (by simp [stepJ, St.set]))

theorem presG_ok {Γ : Ctx} {m : Nat → W} {base d reg n : Nat} {q : Bool} {e : E} {s : St} {T : Prop} (hΓ : GSP base m Γ) (hw : wfA base m e) (hq : q = true → imay Γ e = true) {x f : W} (hm : mu Γ e = true)
    (hp : PostE Γ q e (semE m e) x f) (hx : s.r reg = x) (hf : q = true → s.m (base + d + 1) = f) (h13 : s.r 13 = NICHE) :
    WP (presG base d reg n q) 0 s T (fun k t => k = (if (semE m e).isSome = true then n else 0) ∧ t.m = s.m ∧ ∀ i, i ≠ 16 → t.r i = s.r i) := by
  obtain ⟨-, u3, u4, -⟩ := read_g hΓ hw hq hp
  unfold presG
  cases hi : q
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
theorem nePG_ok {Γ : Ctx} {base dl dr n : Nat} {ql qr : Bool} {l r : E} {m : Nat → W} {t2 : St} {T : Prop} (hΓ : GSP base m Γ) (hwl : wfA base m l) (hwr : wfA base m r) (hql : ql = true → imay Γ l = true) (hqr : qr = true → imay Γ r = true)
    (tl : Ldd Γ base dl ql l (semE m l) t2.m) (tr : Ldd Γ base dr qr r (semE m r) t2.m) :
    WP (nePG Γ base dl dr n ql qr l r) 0 t2 T (fun k t => k = (if trN (semE m l) (semE m r) = true then 0 else n) ∧ t.m = t2.m ∧ ((semE m r).isSome = true → semE m r = some (t.r 10).toInt ∧ (qr = false → mu Γ r = true → t.r 10 ≠ NICHE)) ∧ (mu Γ l = true → t.r 13 = NICHE)) := by
  unfold nePG; simp only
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
  have sl := (read_g hΓ hwl hql a5).2.2.2
  have sr := (read_g hΓ hwr hqr b5).2.2.2
  generalize hUO : unitG Γ base dr 10 2 qr r = UO
  have info : ∀ t : St, t.r 10 = y → t.r 13 = t3.r 13 → ((semE m r).isSome = true → semE m r = some (t.r 10).toInt ∧ (qr = false → mu Γ r = true → t.r 10 ≠ NICHE)) ∧ (mu Γ l = true → t.r 13 = NICHE) := by
    intro t h1 h2
    refine ⟨fun hs => ⟨by rw [h1]; exact sr hs, fun hq hu => ?_⟩, fun hu => by rw [h2]; exact r13 (by simp [hu])⟩
    have := (read_g hΓ hwr hqr b5).2.1 hu hq; rw [hs] at this; rw [h1]; simpa using this.symm
  -- 左が値の時の、右の見分けと比べ
  have right : ∀ t : St, (semE m l).isSome = true → t.m = t3.m → t.r 9 = x → t.r 10 = y → t.r 13 = t3.r 13 →
      WP (UO ++ [h (.cmpR 9 10), h (.bc .eq (n + 1))]) 0 t T (fun k t => k = (if trN (semE m l) (semE m r) = true then 0 else n) ∧ t.m = t2.m ∧ ((semE m r).isSome = true → semE m r = some (t.r 10).toInt ∧ (qr = false → mu Γ r = true → t.r 10 ≠ NICHE)) ∧ (mu Γ l = true → t.r 13 = NICHE)) := by
    intro t hls e1 e2 e3 e4
    obtain ⟨zl, hvl⟩ := Option.isSome_iff_exists.1 hls
    have hxl : x.toInt = zl := by have := sl hls; rw [hvl] at this; cases this; rfl
    rw [← hUO]; apply WP.append
    refine WP.mono (unitG_ok hΓ hwr hqr b5 (s := t) (T := T) e3 (fun hi => by rw [e1, m3, b2, ← b6 hi]) (fun hu => by rw [e4]; exact r13 (by simp [hu]))) id ?_
    rintro k t5 ⟨rfl, m5, e5⟩
    have fr : t5.m = t2.m := by rw [m5, e1, m3, hm]
    cases hvr : semE m r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      refine WP.skip (k := 0) rfl ⟨by rw [hvl]; simp [trN], fr, by simpa [hvr] using info t5 (by rw [e5 10 (by omega)]; exact e3) (by rw [e5 13 (by omega)]; exact e4)⟩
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
      refine ⟨?_, fr, by have i := info t5 q10 (by rw [e5 13 (by omega)]; exact e4); simpa [hvr, hyr, q10, St.flagsSub] using i⟩
      by_cases hxy : x.toInt = y.toInt <;> simp [hxy]
  cases hml : mu Γ l
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    simpa only [hml, Bool.false_eq_true] using right t3 (by obtain ⟨z, hz⟩ := (an_ok hΓ hwl).2 hml; rw [hz]; rfl) rfl r9 r10 rfl
  · simp only [ite_true]
    have r13' := r13 (by simp [hml])
    apply WP.append; apply WP.append
    refine WP.mono (presG_ok hΓ hwl hql (s := t3) (T := T) hml a5 r9 (fun hi => by rw [m3, hm, ← a6 hi]) r13') id ?_
    rintro k t4 ⟨rfl, m4, e4⟩
    cases hvl : semE m l with
    | some zl =>
      simp only [Option.isSome_some, ite_true]
      refine WP.skip (k := 0) (by simp) ?_
      rw [← hvl]
      simpa only [hml] using right t4 (by rw [hvl]; rfl) m4 (by rw [e4 9 (by omega)]; exact r9) (by rw [e4 10 (by omega)]; exact r10) (e4 13 (by omega))
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      have fr : t4.m = t2.m := by rw [m4, m3, hm]
      apply WP.append
      refine WP.mono (unitG_ok hΓ hwr hqr b5 (s := t4) (T := T) (by rw [e4 10 (by omega)]; exact r10) (fun hi => by rw [m4, m3, b2, ← b6 hi]) (fun hu => by rw [e4 13 (by omega)]; exact r13')) id ?_
      rintro k t5 ⟨rfl, m5, e5⟩
      have i5 := info t5 (by rw [e5 10 (by omega), e4 10 (by omega)]; exact r10) (by rw [e5 13 (by omega), e4 13 (by omega)])
      cases hvr : semE m r with
      | some zr =>
        simp only [Option.isSome_some, ite_true]
        refine wp_b ?_
        exact WP.skip (k := 0) (by simp) ⟨by simp [trN], by rw [m5, fr], by simpa [hvr, hml] using i5⟩
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        refine WP.skip (k := UO.length + (2 + n)) (by simp) ?_
        exact WP.skip (k := n) (by simp; omega) ⟨by simp [trN], by rw [m5, fr], by simpa [hvr, hml] using i5⟩

/-- `!=` の値: 項を預けた後 -/
theorem valNe_ok {Γ : Ctx} {base d dr : Nat} {aw ql qr : Bool} {l r : E} {m : Nat → W} {t2 : St} (hΓ : GSP base m Γ) (hwl : wfA base m l) (hwr : wfA base m r)
    (hql : ql = true → imay Γ l = true) (hqr : qr = true → imay Γ r = true) (hqa : ql = true → aw = true) (hqb : qr = true → aw = true)
    (tl : Ldd Γ base d ql l (semE m l) t2.m) (tr : Ldd Γ base dr qr r (semE m r) t2.m) :
    WP (valNe Γ base d dr aw ql qr l r) 0 t2 (semE m (.neV l r) = some MINI) (fun k t => k = 0 ∧ t.m = t2.m ∧ RP aw (semE m (.neV l r)) (t.r 0) (t.r 17)) := by
  unfold valNe; simp only
  generalize hU : ([h (.movz 0)] ++ (if aw = true then [.j (.mov0 17)] else []) : List H) = U
  generalize hP : (if mu Γ l = true then (if ql = true then [h (.cmpR 0 13), h (.bc .ne 4), h (.ldr 16 (base + d + 1)), .j (.cbnz 16 2), h (.mov 0 10)] else [h (.cmpR 0 13), h (.csel 0 10 0 .eq)]) else [] : List H) = P
  generalize hG : (if aw = true then [.j (.mov1 17)] else if ((!mu Γ l && !nomin Γ l) || (!mu Γ r && !nomin Γ r)) = true then [h (.movz 13), h (.cmpR 0 13), .trapEq] else [] : List H) = G
  apply WP.append
  refine WP.mono (nePG_ok hΓ hwl hwr hql hqr tl tr) id ?_
  rintro k t ⟨rfl, tm, t10, t13⟩
  cases hc : trN (semE m l) (semE m r)
  · -- 外れ
    have hs : semE m (.neV l r) = none := by simp only [semE, hc]; rfl
    simp only [Bool.false_eq_true, ite_false]
    rw [hs]
    apply WP.append
    refine WP.skip (k := 0) (by simp) ?_
    rw [← hU]
    cases aw
    · exact ⟨rfl, tm, by simp [RP, decode, stepJ, step, St.set]⟩
    · exact ⟨rfl, tm, by simp [RP, decodeP, stepJ, step, St.set]⟩
  · simp only [ite_true]
    have hs : semE m (.neV l r) = if (semE m l).isSome then semE m l else semE m r := by simp only [semE, hc, ite_true]
    obtain ⟨x, f, u, a1, a2, a3, a4, a5, a6⟩ := tl t 0 (fun i _ => by rw [tm])
    obtain ⟨r1, r2, r3, r4⟩ := read_g hΓ hwl hql a5
    apply WP.append; apply WP.append
    refine wp_act a1 ?_
    apply WP.append
    have um : u.m = t2.m := by rw [a2, tm]
    have u10 : u.r 10 = t.r 10 := a4 10 (by omega)
    have u13 : u.r 13 = t.r 13 := a4 13 (by omega)
    -- 有る方を選んだ後
    have pick : WP P 0 u (semE m (.neV l r) = some MINI) (fun k w => k = 0 ∧ w.m = t2.m ∧ semE m (.neV l r) = some (w.r 0).toInt ∧
        (aw = false → w.r 0 = NICHE → ((!mu Γ l && !nomin Γ l) || (!mu Γ r && !nomin Γ r)) = true)) := by
      -- 左が有る
      have left : ∀ w : St, (semE m l).isSome = true → w.r 0 = x → semE m (.neV l r) = some (w.r 0).toInt ∧
          (aw = false → w.r 0 = NICHE → ((!mu Γ l && !nomin Γ l) || (!mu Γ r && !nomin Γ r)) = true) := by
        intro w hl h0
        have hx := r4 hl
        refine ⟨by rw [hs, hl, h0]; exact hx, fun ha hn => ?_⟩
        rw [h0] at hn
        have q0 : ql = false := by cases hh : ql with
          | false => rfl
          | true => rw [hqa hh] at ha; cases ha
        cases hm : mu Γ l
        · cases hk : nomin Γ l
          · rfl
          · exact absurd (by rw [hn, toInt_niche]; rfl) (nomin_ok hΓ hwl hk hx)
        · have := r2 hm q0; rw [hl, hn] at this; simp at this
      -- 右だけが有る
      have right : ∀ w : St, (semE m l).isSome = false → w.r 0 = t.r 10 → semE m (.neV l r) = some (w.r 0).toInt ∧
          (aw = false → w.r 0 = NICHE → ((!mu Γ l && !nomin Γ l) || (!mu Γ r && !nomin Γ r)) = true) := by
        intro w hl h0
        have hr : (semE m r).isSome = true := by
          cases h1 : semE m l with
          | some z => rw [h1] at hl; cases hl
          | none => cases h2 : semE m r with
            | some z => rfl
            | none => rw [h1, h2] at hc; cases hc
        obtain ⟨hy, hy2⟩ := t10 hr
        refine ⟨by rw [hs, hl, h0]; exact hy, fun ha hn => ?_⟩
        rw [h0] at hn
        have q0 : qr = false := by cases hh : qr with
          | false => rfl
          | true => rw [hqb hh] at ha; cases ha
        cases hm : mu Γ r
        · cases hk : nomin Γ r
          · simp
          · exact absurd (by rw [hn, toInt_niche]; rfl) (nomin_ok hΓ hwr hk hy)
        · exact absurd hn (hy2 q0 hm)
      rw [← hP]
      cases hm : mu Γ l
      · simp only [Bool.false_eq_true, ite_false]
        exact ⟨rfl, um, hm ▸ left u (r1 hm) a3⟩
      · have h13 : u.r 13 = NICHE := by rw [u13]; exact t13 hm
        rw [hm] at left right
        simp only [ite_true]
        cases hq : ql
        · have hi := r2 hm hq
          by_cases hn : x = NICHE
          · have hl : (semE m l).isSome = false := by rw [hi]; simp [hn]
            have hq' : WP [h (.cmpR 0 13), h (.csel 0 10 0 .eq)] 0 u (semE m (.neV l r) = some MINI) (fun k w => k = 0 ∧ w.m = u.m ∧ w.r 0 = t.r 10) := by
              simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, a3, h13, hn, u10]
            refine WP.mono hq' id ?_
            rintro k w ⟨rfl, w1, w2⟩
            exact ⟨rfl, by rw [w1, um], right w hl w2⟩
          · have hl : (semE m l).isSome = true := by rw [hi]; simp [hn]
            have hq' : WP [h (.cmpR 0 13), h (.csel 0 10 0 .eq)] 0 u (semE m (.neV l r) = some MINI) (fun k w => k = 0 ∧ w.m = u.m ∧ w.r 0 = x) := by
              simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, a3, h13, hn]
            refine WP.mono hq' id ?_
            rintro k w ⟨rfl, w1, w2⟩
            exact ⟨rfl, by rw [w1, um], left w hl w2⟩
        · have hi := r3 hq
          have hf : u.m (base + d + 1) = f := by rw [a2]; exact a6 hq
          by_cases hl : (semE m l).isSome = true
          · have hq' : WP [h (.cmpR 0 13), h (.bc .ne 4), h (.ldr 16 (base + d + 1)), H.j (.cbnz 16 2), h (.mov 0 10)] 0 u (semE m (.neV l r) = some MINI) (fun k w => k = 0 ∧ w.m = u.m ∧ w.r 0 = x) := by
              rw [hl] at hi
              by_cases hn : x = NICHE
              · have hz : ¬ f = 0#64 := by simpa [hn] using hi.symm
                simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, a3, h13, hn, hf, hz]
              · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, a3, h13, hn]
            refine WP.mono hq' id ?_
            rintro k w ⟨rfl, w1, w2⟩
            exact ⟨rfl, by rw [w1, um], left w hl w2⟩
          · have hl : (semE m l).isSome = false := by simpa using hl
            have hq' : WP [h (.cmpR 0 13), h (.bc .ne 4), h (.ldr 16 (base + d + 1)), H.j (.cbnz 16 2), h (.mov 0 10)] 0 u (semE m (.neV l r) = some MINI) (fun k w => k = 0 ∧ w.m = u.m ∧ w.r 0 = t.r 10) := by
              rw [hl] at hi
              have hn : x = NICHE := by by_cases hh : x = NICHE
                                        · exact hh
                                        · simp [hh] at hi
              have hz : f = 0#64 := by by_cases hh : f = 0#64
                                       · exact hh
                                       · simp [hh] at hi
              simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, a3, h13, hn, hf, hz, u10]
            refine WP.mono hq' id ?_
            rintro k w ⟨rfl, w1, w2⟩
            exact ⟨rfl, by rw [w1, um], right w hl w2⟩
    refine WP.mono pick id ?_
    rintro k w ⟨rfl, wm, w0, w1⟩
    rw [w0]
    apply WP.append
    have fin : ∀ y : St, y.m = t2.m → y.r 0 = w.r 0 → (if aw = true then y.r 17 = 1#64 else w.r 0 ≠ NICHE) →
        WP [h (.b (U.length + 1))] 0 y (some (w.r 0).toInt = some MINI) (fun k t => WP U k t (some (w.r 0).toInt = some MINI) (fun k t => k = 0 ∧ t.m = t2.m ∧ RP aw (some (w.r 0).toInt) (t.r 0) (t.r 17))) := by
      intro y ym y0 y1
      refine wp_b ?_
      refine WP.skip (k := 0) (by simp) ⟨rfl, ym, ?_⟩
      rw [y0]
      cases aw
      · have y1 : w.r 0 ≠ NICHE := y1
        simp only [RP, Bool.false_eq_true, ite_false, decode]; exact ite_eq_right y1
      · have y1 : y.r 17 = 1#64 := y1
        by_cases hn : w.r 0 = NICHE
        · simp [RP, decodeP, hn, y1]; rw [toInt_niche]; rfl
        · simp [RP, decodeP, hn]
    rw [← hG]
    cases haw : aw
    · rw [haw] at fin w1
      simp only [Bool.false_eq_true, ite_false] at fin ⊢
      cases hg : ((!mu Γ l && !nomin Γ l) || (!mu Γ r && !nomin Γ r))
      · simp only [Bool.false_eq_true, ite_false]
        exact fin w wm rfl (fun hn => by have := w1 rfl hn; rw [hg] at this; cases this)
      · simp only [ite_true]
        by_cases hn : w.r 0 = NICHE
        · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, hn]; rw [toInt_niche]; rfl
        · have : WP [h (.movz 13), h (.cmpR 0 13), H.trapEq] 0 w (some (w.r 0).toInt = some MINI) (fun k y => k = 0 ∧ y.m = w.m ∧ y.r 0 = w.r 0) := by
            simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, hn]
          refine WP.mono this id ?_
          rintro k y ⟨rfl, y1, y2⟩
          exact fin y (by rw [y1, wm]) y2 hn
    · rw [haw] at fin
      simp only [ite_true] at fin ⊢
      exact wp_act rfl (fin _ (by show w.m = _; exact wm) (by simp [stepJ, St.set]) (by simp [stepJ, St.set]))

/-- 比べの値の並びの終わり: 外れの道(`!_` を置く所) -/
theorem valCmp_tail {Γ : Ctx} {base d dr : Nat} {aw ql qr : Bool} {c : CmpOp} {l r : E} {t : St} {T : Prop} :
    WP (valCmp Γ base d dr aw ql qr c l r) ((valCmp Γ base d dr aw ql qr c l r).length - (if aw = true then 2 else 1)) t T (fun k u => k = 0 ∧ u.m = t.m ∧ RP aw none (u.r 0) (u.r 17)) := by
  unfold valCmp; simp only
  generalize pairG Γ base d dr _ ql qr c l r = X
  generalize ([h (opdL base d 0 l)] ++ _ : List H) = V
  rw [← List.append_assoc]
  apply WP.append
  refine WP.skip (k := 0) (by cases aw <;> simp <;> omega) ?_
  cases aw
  · exact ⟨rfl, rfl, by simp [RP, decode, stepJ, step, St.set]⟩
  · exact ⟨rfl, rfl, by simp [RP, decodeP, stepJ, step, St.set]⟩

/-! ### 呼び -/

/-- 実引数を求め終えた枠(`m` は式を読む枠、`u` は今の枠): 後でまとめて見る口は 1 語の読み、ほかは値 -/
def Sl (Γ : Ctx) (m : Nat → W) (base f : Nat) (u : Nat → W) : Nat → Nat → E → Prop
  | i, d, .acons a r => (litA a = false → if lateU Γ f i a then decode (u (base + d)) = semE m a else semE m a = some (u (base + d)).toInt) ∧ Sl Γ m base f u (i + 1) (d + 1) r
  | _, _, _ => True
/-- どの口も値 -/
def Sv (m : Nat → W) (base : Nat) (u : Nat → W) : Nat → E → Prop
  | d, .acons a r => (litA a = false → semE m a = some (u (base + d)).toInt) ∧ Sv m base u (d + 1) r
  | _, _ => True

omit [EnvOk] in
theorem chkA_ok {Γ : Ctx} {m : Nat → W} {base f : Nat} (n : Nat) (as : E) : ∀ (i d : Nat) (s : St), Sl Γ m base f s.m i d as →
    (anyL Γ f i as = true → s.r 13 = NICHE) →
    WP (chkA Γ base f i d n as) 0 s False (fun k t => t.m = s.m ∧ ((k = 0 ∧ Sv m base s.m d as) ∨ (k = n ∧ semA m as = none ∧ anyU Γ f i as = true))) := by
  induction as with
  | acons a r _ ihr =>
    intro i d s hs h13
    obtain ⟨h1, h2⟩ := hs
    simp only [chkA]
    have hl : litA a = true → lateU Γ f i a = false := by intro h; cases a <;> first | rfl | cases h
    cases hu : lateU Γ f i a
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]
      refine WP.mono (ihr (i + 1) (d + 1) s h2 (fun h => h13 (by simp [anyL, h]))) id ?_
      rintro k t ⟨hm, ⟨rfl, hv⟩ | ⟨rfl, hn, ha⟩⟩
      · exact ⟨hm, Or.inl ⟨rfl, fun hh => by have := h1 hh; rw [hu] at this; exact this, hv⟩⟩
      · exact ⟨hm, Or.inr ⟨rfl, by simp only [semA, hn]; split <;> first | rfl | (rename_i h; cases h), by simp [anyU, ha]⟩⟩
    · simp only [ite_true]
      have hla : litA a = false := by cases h : litA a; rfl; rw [hl h] at hu; cases hu
      have h1 := h1 hla; rw [hu] at h1; simp only [ite_true] at h1
      have h13 := h13 (by simp [anyL, hu])
      have hmu : mu Γ a = true := by simp only [lateU, Bool.and_eq_true] at hu; exact hu.1
      generalize hR : chkA Γ base f (i + 1) (d + 1) n r = R at ihr ⊢
      apply WP.append
      by_cases hN : s.m (base + d) = NICHE
      · have : WP [h (.ldr 9 (base + d)), h (.cmpR 9 13), h (.bc .eq (R.length + n + 1))] 0 s False (fun k t => k = R.length + n ∧ t.m = s.m) := by
          simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, h13, hN]
        refine WP.mono this id ?_
        rintro k t ⟨rfl, hm⟩
        refine WP.skip rfl ⟨hm, Or.inr ⟨rfl, ?_, by simp [anyU, hmu]⟩⟩
        have : semE m a = none := by rw [← h1, hN]; simp [decode]
        simp only [semA, this]
      · have : WP [h (.ldr 9 (base + d)), h (.cmpR 9 13), h (.bc .eq (R.length + n + 1))] 0 s False (fun k t => k = 0 ∧ t.m = s.m ∧ t.r 13 = s.r 13) := by
          simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, h13, hN]
        refine WP.mono this id ?_
        rintro k t ⟨rfl, hm, h13'⟩
        have hA := ihr (i + 1) (d + 1) t (by rw [hm]; exact h2) (fun _ => by rw [h13', h13])
        rw [hR] at hA
        refine WP.mono hA id ?_
        rintro k t' ⟨hm', ⟨rfl, hv⟩ | ⟨rfl, hn, ha⟩⟩
        · refine ⟨by rw [hm', hm], Or.inl ⟨rfl, fun _ => ?_, by rw [hm] at hv; exact hv⟩⟩
          rw [← h1]; simp [decode, hN]
        · exact ⟨by rw [hm', hm], Or.inr ⟨rfl, by simp only [semA, hn]; split <;> first | rfl | (rename_i h; cases h), by simp [anyU, ha]⟩⟩
  | _ => intro i d s _ _; exact ⟨rfl, Or.inl ⟨rfl, trivial⟩⟩

omit [EnvOk] in
omit [Att] in
theorem loadA_ok {m : Nat → W} {base : Nat} (as : E) : ∀ (i d : Nat) (s : St), wfL base m as → Sv m base s.m d as →
    WP (loadA base i d as) 0 s False (fun k t => k = 0 ∧ t.m = s.m ∧ (∀ j, j < i → t.r j = s.r j) ∧
      ∃ vs, semA m as = some vs ∧ ∀ j (h : j < vs.length), (t.r (i + j)).toInt = vs[j]) := by
  induction as with
  | acons a r _ ihr =>
    intro i d s hw hs
    generalize hI : (match a with | .lit n => I.movi i n | _ => .ldr i (base + d)) = ins
    have hone : ∃ u, actH (SirZP.h ins) s = some (0, u) ∧ u.m = s.m ∧ (∀ j, j < i → u.r j = s.r j) ∧ semE m a = some (u.r i).toInt := by
      by_cases hl : ∃ n, a = .lit n
      · obtain ⟨n, rfl⟩ := hl
        simp only at hI; subst hI
        refine ⟨_, rfl, rfl, fun j hj => by simp [stepJ, step, St.set, Nat.ne_of_lt hj], ?_⟩
        have h1 : 0 ≤ n := hw.1.1; have h2 : n ≤ M := hw.1.2
        simp only [semE, stepJ, step, St.set, ite_true]; rw [toInt_ofInt' n (by unfold M at h2; omega)]
      · have h1 := hs.1 (by cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ hl)
        have he : (match a with | .lit n => I.movi i n | _ => .ldr i (base + d)) = .ldr i (base + d) := by cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ hl
        rw [he] at hI; subst hI
        exact ⟨_, rfl, rfl, fun j hj => by simp [stepJ, step, St.set, Nat.ne_of_lt hj], by simp only [stepJ, step, St.set, ite_true]; exact h1⟩
    obtain ⟨u, e1, e2, e3, e4⟩ := hone
    have hL : loadA base i d (.acons a r) = [SirZP.h ins] ++ loadA base (i + 1) (d + 1) r := by rw [← hI]; rfl
    rw [hL]
    refine WP.append (wp_act e1 ?_)
    refine WP.mono (ihr (i + 1) (d + 1) u hw.2 (by rw [e2]; exact hs.2)) id ?_
    rintro k t ⟨rfl, tm, tr, vs, hv, hj⟩
    refine ⟨rfl, by rw [tm, e2], fun j hj' => by rw [tr j (by omega), e3 j hj'], (u.r i).toInt :: vs, by simp only [semA, e4, hv], ?_⟩
    intro j hj'
    cases j with
    | zero => simp only [Nat.add_zero, List.getElem_cons_zero]; rw [tr i (by omega)]
    | succ j => simp only [List.getElem_cons_succ]; rw [← hj j (by simpa using hj'), show i + (j + 1) = i + 1 + j by omega]
  | anil => intro i d s _ _; exact ⟨rfl, rfl, fun _ _ => rfl, [], rfl, fun j h => by simp at h⟩
  | _ => intro i d s hw; exact hw.elim

omit [EnvOk] in
/-- 答えの始末: 呼び先の答えの読みを、受ける所の読みへ -/
theorem postC_ok {Γ : Ctx} {aw : Bool} {f : Nat} {as : E} {v : Option Int} {s : St} (hA : AnsK f v (s.r 0) (s.r 17))
    (hmu : mu Γ (.callN f as) = false → ∃ z, v = some z) (hno : nomin Γ (.callN f as) = true → v ≠ some MINI) :
    WP (postC aw f (Att.rm f || mu Γ as)) 0 s (v = some MINI) (fun k t => k = 0 ∧ t.m = s.m ∧ PostE Γ aw (.callN f as) v (t.r 0) (t.r 17)) := by
  have hmc : mu Γ (.callN f as) = (Att.rm f || mu Γ as) := rfl
  rw [← hmc]
  have toPost : ∀ x fl : W, (aw && imay Γ (.callN f as)) = false → decode x = v → PostE Γ aw (.callN f as) v x fl := by
    intro x fl hi hd
    simp only [PostE, hi, Bool.false_eq_true, ite_false]
    split
    · exact hd
    · rename_i h; obtain ⟨z, hz⟩ := hmu (by simpa using h); rw [hz] at hd ⊢; rw [(decode_some hd).2]
  have tmin : ∀ x : W, x = NICHE → x.toInt = MINI := fun x h => by rw [h, toInt_niche]; rfl
  unfold AnsK at hA; unfold postC
  cases hp : Att.pr f
  · rw [hp] at hA; simp only [Bool.false_eq_true, ite_false] at hA ⊢
    cases h1 : Att.w1 f
    · rw [h1] at hA; simp only [Bool.false_eq_true, ite_false, Bool.false_and] at hA ⊢
      exact ⟨rfl, rfl, toPost _ _ (by simp [imay, hp, h1]) hA⟩
    · rw [h1] at hA; simp only [ite_true, Bool.true_and] at hA ⊢
      cases hm : mu Γ (.callN f as)
      · simp only [Bool.false_eq_true, ite_false]
        refine ⟨rfl, rfl, ?_⟩
        simp only [PostE, show imay Γ (.callN f as) = false by simp [imay, hp, hm], Bool.and_false, hm, Bool.false_eq_true, ite_false]; exact hA
      · simp only [ite_true]
        by_cases hc : (aw && f != Att.slf) = true
        · rw [ite_eq_left hc]
          refine wp_act rfl ⟨rfl, rfl, ?_⟩
          simp only [Bool.and_eq_true] at hc
          cases hn : nomin Γ (.callN f as)
          · have hi : imay Γ (.callN f as) = true := by simp [imay, hn, h1, hm]; right; simpa using hc.2
            simp only [PostE, hc.1, hi, Bool.and_self, ite_true]
            by_cases h : s.r 0 = NICHE
            · rw [hA, tmin _ h]; simp [stepJ, St.set, decodeP, h]
            · rw [hA]; simp [stepJ, St.set, decodeP, h]
          · refine toPost _ _ (by simp [imay, hn]) ?_
            have : ¬ s.r 0 = NICHE := fun h => hno hn (by rw [hA, tmin _ h])
            rw [hA]; simp [stepJ, St.set, decode, this]
        · rw [ite_eq_right hc]
          have hi : (aw && imay Γ (.callN f as)) = false := by
            cases aw
            · rfl
            · simp only [Bool.true_and, Bool.not_eq_true] at hc; simp [imay, hp, h1, hc]
          by_cases h : s.r 0 = NICHE
          · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h]
            rw [hA, tmin _ h]
          · have : decode (s.r 0) = v := by rw [hA]; simp [decode, h]
            simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, h]
            exact toPost _ _ hi this
  · rw [hp] at hA; simp only [ite_true] at hA ⊢
    cases aw
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : s.r 0 = NICHE
      · by_cases h7 : s.r 17 = 0#64
        · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, h, h7]
          refine toPost _ _ rfl ?_
          rw [← hA]; simp [decode, decodeP, h, h7]
        · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, h, h7]
          rw [← hA]; simp [decodeP, h, h7]
      · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, h]
        refine toPost _ _ rfl ?_
        rw [← hA]; simp [decode, decodeP, h]
    · simp only [ite_true]
      refine ⟨rfl, rfl, ?_⟩
      cases hi : imay Γ (.callN f as)
      · have hn : nomin Γ (.callN f as) = true := by simpa [imay, hp] using hi
        refine toPost _ _ (by rw [hi]; rfl) ?_
        have hno := hno hn
        rw [← hA] at hno ⊢
        by_cases h : s.r 0 = NICHE
        · by_cases h7 : s.r 17 = 0#64
          · simp [decode, decodeP, h, h7]
          · exact absurd (by simp [decodeP, h, h7]) hno
        · simp [decode, decodeP, h]
      · simp only [PostE, hi, Bool.and_self, ite_true]; exact hA

omit [EnvOk] in
theorem unitC_ok {Γ : Ctx} {aw : Bool} {f : Nat} {as : E} (mc : Bool) {s : St} {T : Prop} (hm : mu Γ (.callN f as) = true) :
    WP (unitC aw f mc) 0 s T (fun k t => k = 0 ∧ t.m = s.m ∧ PostE Γ aw (.callN f as) none (t.r 0) (t.r 17)) := by
  have key : ∀ x fl : W, x = NICHE → (aw = true → fl = 0#64) → PostE Γ aw (.callN f as) none x fl := by
    intro x fl hx hf
    simp only [PostE, hm, ite_true]; split
    · rename_i h; simp only [Bool.and_eq_true] at h; simp [decodeP, hx, hf h.1]
    · simp [decode, hx]
  unfold unitC
  cases aw
  · simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false]
    cases Att.me <;> exact ⟨rfl, rfl, key _ _ (by simp [stepJ, step, St.set]) (fun h => by cases h)⟩
  · simp only [Bool.or_true, Bool.true_and, ite_true]
    split <;> exact ⟨rfl, rfl, key _ _ (by simp [stepJ, step, St.set]) (fun _ => by simp [stepJ, step, St.set])⟩

/-- 呼びの正しさ: 実引数を求める並び `A` が約束どおり(枠の口が埋まるか、`!_` の実引数があって「呼び全体が `!_`」の所へ飛ぶ)なら、呼び全体も正しい -/
theorem callP_ok {Γ : Ctx} {base f : Nat} {as : E} {aw : Bool} {d : Nat} {s : St} {A : List H} (hΓ : GSP base s.m Γ) (hw : wfA base s.m (.callN f as))
    (hA : WP A 0 s (Hit s.m as) (fun k t => (∀ i, i < base + d → t.m i = s.m i) ∧
      ((k = 0 ∧ Sl Γ s.m base f t.m 0 d as) ∨ (k = callN1 Γ base aw d f as ∧ semA s.m as = none ∧ anyU Γ f 0 as = true)))) :
    WP (callP Γ base aw d f as A) 0 s (Hit s.m (.callN f as)) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧
      PostE Γ aw (.callN f as) (semE s.m (.callN f as)) (t.r 0) (t.r 17)) := by
  have hmu : semA s.m as = none → mu Γ (.callN f as) = true := by
    intro h
    cases hm : mu Γ as
    · obtain ⟨vs, hv⟩ := (both_ok hΓ as).2 hw.1 hm; rw [hv] at h; cases h
    · have : mu Γ (.callN f as) = (Att.rm f || mu Γ as) := rfl
      rw [this, hm, Bool.or_true]
  -- 「呼び全体が `!_`」の所
  have unit : ∀ t : St, (∀ i, i < base + d → t.m i = s.m i) → semA s.m as = none → anyU Γ f 0 as = true →
      WP (finC Γ aw f as) ((postC aw f (Att.rm f || mu Γ as)).length + 2) t (Hit s.m (.callN f as)) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧
        PostE Γ aw (.callN f as) (semE s.m (.callN f as)) (t.r 0) (t.r 17)) := by
    intro t hm hn hu
    simp only [finC, hu, ite_true]
    apply WP.append (a := [.call f])
    refine WP.skip (k := (postC aw f (Att.rm f || mu Γ as)).length + 1) (by simp; omega) ?_
    apply WP.append
    refine WP.skip (k := 1) rfl ?_
    apply WP.append (a := [h (.b _)])
    refine WP.skip (k := 0) rfl ?_
    have hs : semE s.m (.callN f as) = none := by simp only [semE, hn]
    rw [hs]
    refine WP.mono (unitC_ok _ (hmu hn)) id ?_
    rintro k u ⟨rfl, h1, h2⟩; exact ⟨rfl, fun i hi => by rw [h1]; exact hm i hi, h2⟩
  unfold callP
  apply WP.append
  refine WP.mono hA Or.inl ?_
  rintro k t ⟨hm, ⟨rfl, hs⟩ | ⟨rfl, hn, hu⟩⟩
  · apply WP.append
    unfold preC; simp only []
    generalize hLd : loadA base 0 d as = L
    apply WP.append
    have h13 : WP (if anyL Γ f 0 as = true then [h (.movz 13)] else []) 0 t (Hit s.m (.callN f as)) (fun k u => k = 0 ∧ u.m = t.m ∧ (anyL Γ f 0 as = true → u.r 13 = NICHE)) := by
      cases anyL Γ f 0 as
      · exact ⟨rfl, rfl, fun h => by cases h⟩
      · exact ⟨rfl, rfl, fun _ => by simp [stepJ, step, St.set]⟩
    refine WP.mono h13 id ?_
    rintro k u ⟨rfl, um, u13⟩
    apply WP.append
    refine WP.mono (chkA_ok _ as 0 d u (by rw [um]; exact hs) u13) False.elim ?_
    rintro k w ⟨wm, ⟨rfl, hv⟩ | ⟨rfl, hn, hu⟩⟩
    · have hL := loadA_ok as 0 d w hw.1 (by rw [wm]; exact hv)
      rw [hLd] at hL
      refine WP.mono hL False.elim ?_
      rintro k y ⟨rfl, ym, -, vs, hvs, hj⟩
      have ym' : ∀ i, i < base + d → y.m i = s.m i := fun i hi => by rw [ym, wm, um]; exact hm i hi
      have hse : semE s.m (.callN f as) = Env.Φ f vs := by simp only [semE, hvs]
      have hr : ∀ i (h : i < vs.length), (y.r i).toInt = vs[i] := fun i hi => by have := hj i hi; rwa [Nat.zero_add] at this
      have hc := EnvOk.call f vs y (hw.2.2 vs hvs) hr
      simp only [finC]
      apply WP.append (a := [.call f])
      refine WP.call ⟨vs, hw.2.2 vs hvs, hr⟩ ?_
      cases hK : Env.K f y with
      | none => rw [hK] at hc; exact Or.inr ⟨vs, hvs, Or.inl hc⟩
      | some z =>
        rw [hK] at hc
        show WP _ 0 z _ _
        apply WP.append
        have hP := postC_ok (Γ := Γ) (aw := aw) (as := as) (v := Env.Φ f vs) (s := z) hc.2
          (fun h => by rw [← hse]; exact (an_ok hΓ hw).2 h)
          (fun h h' => nomin_ok hΓ hw h (by rw [hse]; exact h') rfl)
        refine WP.mono hP (fun h => Or.inr ⟨vs, hvs, Or.inr h⟩) ?_
        rintro k q ⟨rfl, qm, hq⟩
        have fin : (∀ i, i < base + d → q.m i = s.m i) ∧ PostE Γ aw (.callN f as) (semE s.m (.callN f as)) (q.r 0) (q.r 17) :=
          ⟨fun i hi => by rw [qm, hc.1]; exact ym' i hi, by rw [hse]; exact hq⟩
        split
        · apply WP.append (a := [h (.b _)])
          have : WP [h (.b ((unitC aw f (Att.rm f || mu Γ as)).length + 1))] 0 q (Hit s.m (.callN f as)) (fun k t => k = (unitC aw f (Att.rm f || mu Γ as)).length ∧ t = q) := ⟨by simp, rfl⟩
          refine WP.mono this id ?_
          rintro k t' ⟨rfl, rfl⟩
          exact WP.skip (k := 0) rfl ⟨rfl, fin⟩
        · exact ⟨rfl, fin⟩
    · refine WP.skip (k := (postC aw f (Att.rm f || mu Γ as)).length + 2) rfl ?_
      exact unit w (fun i hi => by rw [wm, um]; exact hm i hi) hn hu
  · apply WP.append
    refine WP.skip (k := (postC aw f (Att.rm f || mu Γ as)).length + 2) rfl ?_
    exact unit t hm hn hu

/-! ### 選ぶ演算 -/

/-- 選ばれた値を置いた後の読み -/
def PostV (Γ : Ctx) (aw g : Bool) (e : E) (v : Option Int) (x f : W) : Prop :=
  if aw then decodeP x f = v else (mu Γ e = true → decode x = v) ∧ (mu Γ e = false → v = some x.toInt) ∧ (g = true → decode x = v)

theorem tailV_ok {Γ : Ctx} {m : Nat → W} {base : Nat} {aw g : Bool} {e : E} {v : Option Int} {s : St} {T : Prop} (hΓ : GSP base m Γ) (hw : wfA base m e) (hv : semE m e = v)
    (hp : PostE Γ (aw && imay Γ e) e v (s.r 0) (s.r 17)) :
    WP (tailV Γ aw g e) 0 s ((g = true ∧ v = some MINI) ∨ T) (fun k t => k = 0 ∧ t.m = s.m ∧ PostV Γ aw g e v (t.r 0) (t.r 17)) := by
  subst hv
  unfold tailV PostV
  cases aw
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false] at hp ⊢
    obtain ⟨p1, p2⟩ := post_word hΓ hw hp
    cases hg : (g && !mu Γ e && !nomin Γ e)
    · simp only [Bool.false_eq_true, ite_false]
      refine ⟨rfl, rfl, p1, p2, fun hg1 => ?_⟩
      cases hm : mu Γ e
      · have hn : nomin Γ e = true := by simpa [hg1, hm] using hg
        have hx := p2 hm
        have : s.r 0 ≠ NICHE := fun hh => nomin_ok hΓ hw hn hx (by rw [hh, toInt_niche]; rfl)
        rw [hx]; simp only [decode]; exact ite_eq_right this
      · exact p1 hm
    · simp only [ite_true]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      have hx := p2 hg.1.2
      by_cases hn : s.r 0 = NICHE
      · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, hn]
        left; refine ⟨hg.1.1, ?_⟩; rw [hx, hn, toInt_niche]; rfl
      · have : WP [h (.movz 13), h (.cmpR 0 13), H.trapEq] 0 s ((g = true ∧ semE m e = some MINI) ∨ T) (fun k w => k = 0 ∧ w.m = s.m ∧ w.r 0 = s.r 0) := by
          simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, hn]
        refine WP.mono this id ?_
        rintro k w ⟨rfl, w1, w2⟩
        rw [w2]
        exact ⟨rfl, w1, p1, p2, fun _ => by rw [hx]; simp only [decode]; exact ite_eq_right hn⟩
  · simp only [Bool.true_and, ite_true] at hp ⊢
    cases hi : imay Γ e
    · simp only [Bool.false_eq_true, ite_false]
      rw [hi] at hp
      obtain ⟨p1, p2⟩ := post_word hΓ hw hp
      have act : actH (.j (markE Γ e)) s = some (0, stepJ (markE Γ e) s) := by unfold markE; split <;> rfl
      refine wp_act act ⟨rfl, by unfold markE; split <;> rfl, ?_⟩
      cases hm : mu Γ e
      · have hx := p2 hm
        rw [hx]
        cases hn : nomin Γ e
        · by_cases hh : s.r 0 = NICHE
          · simp [markE, hm, hn, stepJ, St.set, decodeP, hh]; rw [toInt_niche]; rfl
          · simp [markE, hm, hn, stepJ, St.set, decodeP, hh]
        · have hh : s.r 0 ≠ NICHE := fun hh => nomin_ok hΓ hw hn hx (by rw [hh, toInt_niche]; rfl)
          simp [markE, hm, hn, stepJ, St.set, decodeP, hh]
      · rw [← p1 hm]
        by_cases hh : s.r 0 = NICHE <;> simp [markE, hm, stepJ, St.set, decodeP, decode, hh]
    · simp only [ite_true]
      rw [hi] at hp
      refine ⟨rfl, rfl, ?_⟩
      cases e with
      | op o l r => exact hp
      | cmp c l r => exact hp
      | neV l r => exact hp
      | ch3 c1 c2 a b e => exact hp
      | sh k q e => exact hp
      | rf k q e => exact hp
      | sel c v => exact hp
      | alt c v => exact hp
      | callN f as => simp only [PostE, Bool.true_and, hi, ite_true] at hp; exact hp
      | _ => cases hi

omit [Att] [EnvOk] in
theorem selT_ok {q aw : Bool} {n : Nat} {v : Option Int} {s : St} {T : Prop} (h1 : q = false → v.isSome = decide (s.r 0 ≠ NICHE)) (h2 : q = true → v.isSome = (decide (s.r 0 ≠ NICHE) || decide (s.r 17 ≠ 0))) :
    WP (selT q aw n) 0 s T (fun k t => t.m = s.m ∧ ((v.isSome = true ∧ k = 0) ∨ (v.isSome = false ∧ k = n ∧ t.r 0 = NICHE ∧ (aw = true → t.r 17 = 0#64)))) := by
  by_cases hn : s.r 0 = NICHE
  · cases q
    · have hv : v.isSome = false := by rw [h1 rfl]; simp [hn]
      cases aw <;> simp [WP, selT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]
    · by_cases hf : s.r 17 = 0#64
      · have hv : v.isSome = false := by rw [h2 rfl]; simp [hn, hf]
        cases aw <;> simp [WP, selT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv, hf]
      · have hv : v.isSome = true := by rw [h2 rfl]; simp [hf]
        cases aw <;> simp [WP, selT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv, hf]
  · have hv : v.isSome = true := by
      cases q
      · rw [h1 rfl]; simp [hn]
      · rw [h2 rfl]; simp [hn]
    cases q <;> cases aw <;> simp [WP, selT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]

omit [Att] [EnvOk] in
theorem altT_ok {q : Bool} {n : Nat} {v : Option Int} {s : St} {T : Prop} (h1 : q = false → v.isSome = decide (s.r 0 ≠ NICHE)) (h2 : q = true → v.isSome = (decide (s.r 0 ≠ NICHE) || decide (s.r 17 ≠ 0))) :
    WP (altT q n) 0 s T (fun k t => t.m = s.m ∧ t.r 0 = s.r 0 ∧ t.r 17 = s.r 17 ∧ k = if v.isSome = true then n else 0) := by
  by_cases hn : s.r 0 = NICHE
  · cases q
    · have hv : v.isSome = false := by rw [h1 rfl]; simp [hn]
      simp [WP, altT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]
    · by_cases hf : s.r 17 = 0#64
      · have hv : v.isSome = false := by rw [h2 rfl]; simp [hn, hf]
        simp [WP, altT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv, hf]
      · have hv : v.isSome = true := by rw [h2 rfl]; simp [hf]
        simp [WP, altT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv, hf]
  · have hv : v.isSome = true := by
      cases q
      · rw [h1 rfl]; simp [hn]
      · rw [h2 rfl]; simp [hn]
    cases q
    · simp [WP, altT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]
    · simp [WP, altT, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hn, hv]
      rw [Nat.add_comm 1 n]; simp [WP, ex]

omit [EnvOk] in
theorem Sl_congr {Γ : Ctx} {m m' : Nat → W} {base f : Nat} {u : Nat → W} (h : ∀ i, i < base → m' i = m i) (e : E) : ∀ i d, wfL base m e →
    Sl Γ m' base f u i d e → Sl Γ m base f u i d e := by
  induction e with
  | acons a r _ ihr =>
    intro i d hw hs
    exact ⟨fun hl => by have := hs.1 hl; rw [semE_congr hw.1 h] at this; exact this, ihr _ _ hw.2 hs.2⟩
  | _ => intro i d _ _; trivial

/-! ### 共通部分式の部品 -/

/-- 印なしで読んだ値に、印を付ける -/
theorem cseM_ok {Γ : Ctx} {m : Nat → W} {base : Nat} (hΓ : GSP base m Γ) {e : E} (hw : wfA base m e) (aw : Bool) {s : St} {f : W} (hp : RP false (semE m e) (s.r 0) f) :
    WP (cseM aw (markE Γ e)) 0 s False (fun k t => k = 0 ∧ t.m = s.m ∧ RP aw (semE m e) (t.r 0) (t.r 17)) := by
  have hd : decode (s.r 0) = semE m e := hp
  cases aw
  · exact ⟨rfl, rfl, hd⟩
  · have act : actH (.j (markE Γ e)) s = some (0, stepJ (markE Γ e) s) := by unfold markE; split <;> rfl
    refine wp_act act ⟨rfl, by unfold markE; split <;> rfl, ?_⟩
    show decodeP _ _ = _
    by_cases hh : s.r 0 = NICHE
    · have hn : semE m e = none := by rw [← hd, hh]; simp [decode]
      have hm : mu Γ e = true := by
        cases hm : mu Γ e
        · obtain ⟨z, hz⟩ := (an_ok hΓ hw).2 hm; rw [hn] at hz; cases hz
        · rfl
      rw [hn]; simp [markE, hm, stepJ, St.set, decodeP, hh]
    · rw [← hd]; unfold markE; split <;> simp [stepJ, St.set, decodeP, decode, hh]
omit [Att] [EnvOk] in
/-- 対で置いた後、印を読まない所へ出す: 最小値なら罠 7 -/
theorem unflag14_ok {v : Option Int} {s : St} (hp : decodeP (s.r 0) (s.r 17) = v) :
    WP [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 2), .trapNz 17] 0 s (v = some MINI) (fun k t => k = 0 ∧ t.m = s.m ∧ RP false v (t.r 0) (t.r 17)) := by
  by_cases hh : s.r 0 = NICHE
  · by_cases hf : s.r 17 = 0#64
    · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hh, hf, RP, decode, ← hp, decodeP]
    · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hh, hf, ← hp, decodeP]
  · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hh, RP, decode, ← hp, decodeP]
omit [Att] [EnvOk] in
/-- 預けた対を、印を読まない所で読む: 最小値なら罠 7 -/
theorem unflagL_ok {v : Option Int} {s : St} {j : Nat} (hp : decodeP (s.r 0) (s.m j) = v) :
    WP [h (.movz 13), h (.cmpR 0 13), h (.bc .ne 3), h (.ldr 14 j), .trapNz 14] 0 s (v = some MINI) (fun k t => k = 0 ∧ t.m = s.m ∧ RP false v (t.r 0) (t.r 17)) := by
  by_cases hh : s.r 0 = NICHE
  · by_cases hf : s.m j = 0#64
    · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hh, hf, RP, decode, ← hp, decodeP]
    · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hh, hf, ← hp, decodeP]
  · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, hh, RP, decode, ← hp, decodeP]

/-- 式と、実引数の並びの翻訳の正しさ(1 つの帰納で) -/
theorem compB_ok {Γ : Ctx} (base : Nat) (e : E) :
    (∀ (aw : Bool) (d : Nat) (s : St), GSP base s.m Γ → wfA base s.m e →
      WP (compP Γ base aw d e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ PostE Γ aw e (semE s.m e) (t.r 0) (t.r 17))) ∧
    (∀ (f i d n : Nat) (s : St), GSP base s.m Γ → wfL base s.m e →
      WP (compA Γ base f i d n e) 0 s (Hit s.m e) (fun k t => (∀ i, i < base + d → t.m i = s.m i) ∧
        ((k = 0 ∧ Sl Γ s.m base f t.m i d e) ∨ (k = n ∧ semA s.m e = none ∧ anyU Γ f i e = true)))) := by
  induction e with
  | lit n =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨t, h1, h2, -, h4⟩ := (simple_facts Γ (r := .lit n) rfl).2 s.m base hw s 0 rfl
    exact wp_act h1 ⟨rfl, fun i _ => by rw [h2], h4⟩
  | var j =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨t, h1, h2, -, h4⟩ := (simple_facts Γ (r := .var j) rfl).2 s.m base hw s 0 rfl
    exact wp_act h1 ⟨rfl, fun i _ => by rw [h2], h4⟩
  | neg a ih =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    by_cases hl : ∃ n, a = .lit n
    · obtain ⟨n, rfl⟩ := hl
      obtain ⟨t, h1, h2, -, h4⟩ := (simple_facts Γ (r := .neg (.lit n)) rfl).2 s.m base hw s 0 rfl
      exact wp_act h1 ⟨rfl, fun i _ => by rw [h2], h4⟩
    · rw [compP_neg Γ base aw d (fun n hn => hl ⟨n, hn⟩)]
      apply WP.append
      refine WP.mono (ih.1 (mreq Γ a) d s hΓ hw) id ?_
      rintro k t ⟨rfl, hm, hp⟩
      cases hq : mreq Γ a
      rotate_left
      · -- 対で受けた比べの値
        have hd : decodeP (t.r 0) (t.r 17) = semE s.m a := by
          cases a with
          | cmp c l r => rw [hq] at hp; exact hp
          | neV l r => rw [hq] at hp; exact hp
          | ch3 c1 c2 a b e => rw [hq] at hp; exact hp
          | sel c v => rw [hq] at hp; exact hp
          | alt c v => rw [hq] at hp; exact hp
          | _ => cases hq
        cases hmu : mu Γ a
        · -- 必ず値: 見分けは要らない
          simp only [Bool.and_false, Bool.false_eq_true, ite_false]
          obtain ⟨z, hz⟩ := (an_ok (m := s.m) (e := a) hΓ hw).2 hmu
          have hval : semE s.m a = some (t.r 0).toInt := by
            rw [hz] at hd ⊢; unfold decodeP at hd; split at hd
            · rename_i hn; split at hd
              · cases hd
              · rw [hn, toInt_niche]; exact hd.symm
            · exact hd.symm
          refine WP.mono (negP_ok (T := Hit s.m (.neg a)) rfl (fun h => by cases h) (fun _ => hval) ?_) id ?_
          · intro _ hn h
            exact nomin_ok hΓ (e := a) hw hn hval ((niche_iff _).1 h)
          · rintro k u ⟨rfl, hu, hd⟩
            exact ⟨rfl, fun i hi => by rw [hu]; exact hm i hi, hd⟩
        simp only [Bool.and_true, ite_true]
        refine WP.mono (negQ_ok (T := Hit s.m (.neg a)) hd) id ?_
        rintro k u ⟨rfl, hu, hd⟩
        exact ⟨rfl, fun i hi => by rw [hu]; exact hm i hi, hd⟩
      rw [hq] at hp
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      obtain ⟨hdec, hval⟩ := post_word hΓ (e := a) hw hp
      refine WP.mono (negP_ok (T := Hit s.m (.neg a)) rfl hdec hval ?_) id ?_
      · intro hu hn h
        exact nomin_ok hΓ (e := a) hw hn (hval hu) ((niche_iff _).1 h)
      · rintro k u ⟨rfl, hu, hd⟩
        exact ⟨rfl, fun i hi => by rw [hu]; exact hm i hi, hd⟩
  | op o l r ihl ihr =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨hwl, hwr⟩ := hw
    have fin : ∀ {u : St}, (∀ i, i < base + d → u.m i = s.m i) →
        CoreOk (tailP o (kd Γ l) (kd Γ r) (mu Γ l) (mu Γ r) aw ((cint r).isSome && cint r != some 0) ((cint r).isSome && cint r != some (-1))
          (bigL (cint r)) (guardOf o (cint l) (cint r) (isK (kd Γ l)) (isK (kd Γ r)))) aw (semE s.m (.op o l r)) u →
        WP (tailP o (kd Γ l) (kd Γ r) (mu Γ l) (mu Γ r) aw ((cint r).isSome && cint r != some 0) ((cint r).isSome && cint r != some (-1))
          (bigL (cint r)) (guardOf o (cint l) (cint r) (isK (kd Γ l)) (isK (kd Γ r)))) 0 u
          (Hit s.m (.op o l r)) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ PostE Γ aw (.op o l r) (semE s.m (.op o l r)) (t.r 0) (t.r 17)) := by
      intro u hu hc
      refine WP.mono hc (fun h => Or.inl h.2) ?_
      rintro k t ⟨rfl, h1, h2⟩; exact ⟨rfl, fun i hi => by rw [h1]; exact hu i hi, h2⟩
    simp only [compP]
    by_cases hs : (simpleP r && !imay Γ l && (!aw || asOp o)) = true
    · -- 右が名前か字面: 左を x9 へ、右を x10 へ直に
      rw [ite_eq_left hs]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
      obtain ⟨⟨hsr, hlf⟩, -⟩ := hs
      obtain ⟨hri, hr⟩ := simple_facts Γ hsr
      simp only [List.append_assoc]
      apply WP.append
      refine WP.mono (ihl.1 false d s hΓ hwl) (fun h => Or.inr (Or.inl h)) ?_
      rintro k t ⟨rfl, tm, tp⟩
      refine WP.append (a := [SirZP.h (.mov 9 0), SirZP.h (loadP 10 r)]) ?_
      have hcm : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
      obtain ⟨u, e1, e2, e3, e4⟩ := hr t.m base (wfA_congr hwr hcm) (stepJ (.i (.mov 9 0)) t) 10 rfl
      have : WP [SirZP.h (.mov 9 0), SirZP.h (loadP 10 r)] 0 t (Hit s.m (.op o l r)) (fun k t' => k = 0 ∧ t' = u) := by
        have e0 : actH (SirZP.h (.mov 9 0)) t = some (0, stepJ (.i (.mov 9 0)) t) := rfl
        simp only [WP, ex, e0, e1]; exact ⟨trivial, trivial⟩
      refine WP.mono this id ?_
      rintro k t' ⟨rfl, rfl⟩
      refine fin (fun i hi => by rw [e2]; exact tm i hi) ?_
      rw [semE_congr hwr hcm] at e4
      exact op_tail hΓ hwl hwr (fx := t.r 17) (by rw [hlf]; exact tp) (by rw [hri]; exact e4) (by rw [e3 9 (by omega)]; rfl) rfl (fun h => by rw [hlf] at h; cases h) (fun _ => rfl)
    · rw [ite_eq_right hs]
      simp only [List.append_assoc]
      apply WP.append
      refine WP.mono (ihl.1 (imay Γ l) d s hΓ hwl) (fun h => Or.inr (Or.inl h)) ?_
      rintro k t ⟨rfl, tm, tp⟩
      -- 左の値を枠へ
      refine WP.append (a := [SirZP.h (.str 0 (base + d))]) (wp_act rfl ?_)
      generalize hS1 : stepJ (.i (.str 0 (base + d))) t = s1
      have r1 : s1.r = t.r := by rw [← hS1]; rfl
      have m1 : s1.m (base + d) = t.r 0 := by rw [← hS1]; simp [stepJ, step]
      have m1' : ∀ i, i < base + d → s1.m i = s.m i := by intro i hi; rw [← tm i hi, ← hS1]; simp [stepJ, step]; omega
      generalize hkeep : (!imay Γ r && ff Γ r) = keep
      -- 左の印を x16 か枠へ
      apply WP.append
      have hflag : WP (if imay Γ l = true then (if keep = true then [SirZP.h (.mov 16 17)] else [SirZP.h (.str 17 (base + d + 1))]) else []) 0 s1 (Hit s.m (.op o l r))
          (fun k s2 => k = 0 ∧ (∀ i, i < base + d + 1 → s2.m i = s1.m i) ∧ (imay Γ l = true → keep = true → s2.r 16 = t.r 17) ∧ (imay Γ l = true → keep = false → s2.m (base + d + 1) = t.r 17)) := by
        cases imay Γ l
        · exact ⟨rfl, fun i _ => rfl, fun h => (by cases h), fun h => by cases h⟩
        · cases keep
          · refine wp_act rfl ⟨rfl, ?_, fun _ h => (by cases h), fun _ _ => ?_⟩
            · intro i hi; simp [stepJ, step]; omega
            · simp [stepJ, step, r1]
          · refine wp_act rfl ⟨rfl, fun i _ => rfl, fun _ _ => ?_, fun _ h => by cases h⟩
            simp [stepJ, step, St.set, r1]
      refine WP.mono hflag id ?_
      rintro k s2 ⟨rfl, m2, f2, g2⟩
      have m2' : ∀ i, i < base + d → s2.m i = s.m i := fun i hi => by rw [m2 i (by omega)]; exact m1' i hi
      -- 右
      apply WP.append
      have hcm : ∀ i, i < base → s2.m i = s.m i := fun i hi => m2' i (by omega)
      refine WP.mono (WP.and16 (ihr.1 (imay Γ r) (if (imay Γ l && !keep) = true then d + 2 else d + 1) s2 (hΓ.congr hcm) (wfA_congr hwr hcm))) (fun h => Or.inr (Or.inr (Hit_congr hwr hcm h))) ?_
      rintro k s3 ⟨⟨rfl, m3, p3⟩, k16⟩
      rw [semE_congr hwr hcm] at p3
      have hd : base + d + 1 ≤ base + (if (imay Γ l && !keep) = true then d + 2 else d + 1) := by split <;> omega
      have m3' : ∀ i, i < base + d → s3.m i = s.m i := fun i hi => by rw [m3 i (by omega)]; exact m2' i hi
      have v3 : s3.m (base + d) = t.r 0 := by rw [m3 _ (by omega), m2 _ (by omega)]; exact m1
      -- 右を x10 へ、左を x9 へ戻す
      refine WP.append (a := [SirZP.h (.mov 10 0), SirZP.h (.ldr 9 (base + d))]) ?_
      have hback : WP [SirZP.h (.mov 10 0), SirZP.h (.ldr 9 (base + d))] 0 s3 (Hit s.m (.op o l r))
          (fun k s4 => k = 0 ∧ s4.m = s3.m ∧ s4.r 9 = t.r 0 ∧ s4.r 10 = s3.r 0 ∧ s4.r 16 = s3.r 16 ∧ s4.r 17 = s3.r 17) := by
        simp only [WP, ex, actH, actJ, stepJ, step]
        refine ⟨trivial, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [St.set, v3]
      refine WP.mono hback id ?_
      rintro k s4 ⟨rfl, m4, a9, a10, a16, a17⟩
      apply WP.append
      have hld : WP (if (imay Γ l && !keep) = true then [SirZP.h (.ldr 16 (base + d + 1))] else []) 0 s4 (Hit s.m (.op o l r))
          (fun k s5 => k = 0 ∧ s5.m = s4.m ∧ s5.r 9 = s4.r 9 ∧ s5.r 10 = s4.r 10 ∧ s5.r 17 = s4.r 17 ∧ (imay Γ l = true → s5.r 16 = t.r 17)) := by
        cases hli : imay Γ l
        · exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
        · cases hke : keep
          · refine wp_act rfl ⟨rfl, rfl, by simp [stepJ, step, St.set], by simp [stepJ, step, St.set], by simp [stepJ, step, St.set], fun _ => ?_⟩
            simp only [stepJ, step, St.set, ite_true]
            have hx : base + d + 1 < base + (if (imay Γ l && !keep) = true then d + 2 else d + 1) := by rw [hli, hke]; simp only [Bool.not_false, Bool.and_self, ite_true]; omega
            rw [m4, m3 _ hx]; exact g2 hli hke
          · refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
            have hf : ff Γ r = true := by rw [hke] at hkeep; simp only [Bool.and_eq_true] at hkeep; exact hkeep.2
            rw [a16, k16 (compP_nw Γ base r _ _ hf)]; exact f2 hli hke
      refine WP.mono hld id ?_
      rintro k s5 ⟨rfl, m5, b9, b10, b17, b16⟩
      refine fin (fun i hi => by rw [m5, m4]; exact m3' i hi) ?_
      exact op_tail hΓ hwl hwr tp p3 (by rw [b9, a9]) (by rw [b10, a10]) b16 (fun _ => by rw [b17, a17])
  | callN f as ih =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    simp only [compP]
    exact callP_ok hΓ hw (ih.2 f 0 d _ s hΓ hw.1)
  | acons a r iha ihr =>
    refine ⟨fun aw d s _ hw => hw.elim, fun f i d n s hΓ hw => ?_⟩
    simp only [compA]
    generalize hR : compA Γ base f (i + 1) (d + 1) n r = R
    have hmiss : semA s.m r = none → semA s.m (.acons a r) = none := by
      intro h; simp only [semA, h]; split <;> first | rfl | (rename_i h; cases h)
    -- 残りの実引数
    have rest : ∀ u : St, (∀ j, j < base + d → u.m j = s.m j) →
        (litA a = false → if lateU Γ f i a then decode (u.m (base + d)) = semE s.m a else semE s.m a = some (u.m (base + d)).toInt) →
        WP R 0 u (Hit s.m (.acons a r)) (fun k t => (∀ i, i < base + d → t.m i = s.m i) ∧
          ((k = 0 ∧ Sl Γ s.m base f t.m i d (.acons a r)) ∨ (k = n ∧ semA s.m (.acons a r) = none ∧ anyU Γ f i (.acons a r) = true))) := by
      intro u hu hs
      have hcm : ∀ j, j < base → u.m j = s.m j := fun j hj => hu j (by omega)
      have hr := ihr.2 f (i + 1) (d + 1) n u (hΓ.congr hcm) (wfL_congr hw.2 hcm)
      rw [hR] at hr
      refine WP.mono hr (fun h => Or.inr (HitB_congr hcm r (Or.inr hw.2) h)) ?_
      rintro k t ⟨tm, ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩⟩
      · exact ⟨fun j hj => by rw [tm j (by omega)]; exact hu j hj, Or.inl ⟨rfl, by rw [tm (base + d) (by omega)]; exact hs, Sl_congr hcm r _ _ hw.2 h1⟩⟩
      · exact ⟨fun j hj => by rw [tm j (by omega)]; exact hu j hj, Or.inr ⟨rfl, hmiss (by rw [← semA_congr hw.2 hcm]; exact h1), by simp [anyU, h2]⟩⟩
    apply WP.append
    cases hla : litA a
    rotate_left
    · exact rest s (fun _ _ => rfl) (fun h => by rw [hla] at h; cases h)
    simp only [Bool.false_eq_true, ite_false]
    apply WP.append
    refine WP.mono (iha.1 (Att.sf f i && imay Γ a) d s hΓ hw.1) Or.inl ?_
    rintro k t ⟨rfl, tm, tp⟩
    refine WP.append (a := [SirZP.h (.str 0 (base + d))]) (wp_act rfl ?_)
    generalize hS1 : stepJ (.i (.str 0 (base + d))) t = s1
    have r1 : s1.r = t.r := by rw [← hS1]; rfl
    have m1 : s1.m (base + d) = t.r 0 := by rw [← hS1]; simp [stepJ, step]
    have m1' : ∀ j, j < base + d → s1.m j = s.m j := by intro j hj; rw [← tm j hj, ← hS1]; simp [stepJ, step]; omega
    cases hp : (Att.sf f i && imay Γ a)
    · rw [hp] at tp
      obtain ⟨p1, p2⟩ := post_word hΓ hw.1 tp
      refine rest s1 m1' (fun _ => ?_)
      rw [m1]; cases hm : mu Γ a
      · simp only [lateU, hm, Bool.false_and, Bool.false_eq_true, ite_false]; exact p2 hm
      · simp only [lateU, hm, hp, Bool.not_false, Bool.and_self, ite_true]; exact p1 hm
    · rw [hp] at tp
      simp only [Bool.and_eq_true] at hp
      have hd : decodeP (t.r 0) (t.r 17) = semE s.m a := by
        cases a with
        | op o l r => exact tp
        | cmp c l r => exact tp
        | neV l r => exact tp
        | ch3 c1 c2 a b e => exact tp
        | sh k q e => exact tp
        | rf k q e => exact tp
        | sel c v => exact tp
        | alt c v => exact tp
        | callN g as => simp only [PostE, hp.2, Bool.and_self, ite_true] at tp; exact tp
        | _ => cases hp.2
      have hlate : lateU Γ f i a = false := by simp [lateU, hp]
      by_cases hN : t.r 0 = NICHE ∧ t.r 17 = 0#64
      · have : WP [SirZP.h (.movz 13), SirZP.h (.cmpR 0 13), SirZP.h (.bc .ne 2), .j (.cbz 17 (R.length + n + 1))] 0 s1 (Hit s.m (.acons a r)) (fun k u => k = R.length + n ∧ u.m = s1.m) := by
          simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, r1, hN.1, hN.2]
        simp only [ite_true]
        refine WP.mono this id ?_
        rintro k u ⟨rfl, um⟩
        refine WP.skip rfl ⟨fun j hj => by rw [um]; exact m1' j hj, Or.inr ⟨rfl, ?_, by simp [anyU, hp]⟩⟩
        have : semE s.m a = none := by rw [← hd]; simp [decodeP, hN.1, hN.2]
        simp only [semA, this]
      · have hv : semE s.m a = some (t.r 0).toInt := by
          rw [← hd]
          by_cases h : t.r 0 = NICHE
          · have : ¬ t.r 17 = 0#64 := fun h' => hN ⟨h, h'⟩
            simp [decodeP, h, this]; rw [toInt_niche]; rfl
          · simp [decodeP, h]
        have : WP [SirZP.h (.movz 13), SirZP.h (.cmpR 0 13), SirZP.h (.bc .ne 2), .j (.cbz 17 (R.length + n + 1))] 0 s1 (Hit s.m (.acons a r)) (fun k u => k = 0 ∧ u.m = s1.m) := by
          by_cases h : t.r 0 = NICHE
          · have h' : ¬ t.r 17 = 0#64 := fun h' => hN ⟨h, h'⟩
            simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, r1, h, h']
          · simp [WP, ex, actH, actJ, stepJ, step, St.set, St.flagsSub, Cond.holds, r1, h]
        simp only [ite_true]
        refine WP.mono this id ?_
        rintro k u ⟨rfl, um⟩
        refine rest u (fun j hj => by rw [um]; exact m1' j hj) (fun _ => ?_)
        rw [um, m1, hlate]; simp only [Bool.false_eq_true, ite_false]; exact hv
  | cmp c l r ihl ihr =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨hwl, hwr⟩ := hw
    have hql : (aw && imay Γ l) = true → imay Γ l = true := fun h => (Bool.and_eq_true _ _ ▸ h).2
    have hqr : imay Γ r = true → imay Γ r = true := id
    show WP (opdG Γ base d (aw && imay Γ l) l ++ (opdG Γ base (d + opdM (aw && imay Γ l) l) (imay Γ r) r ++ valCmp Γ base d (d + opdM (aw && imay Γ l) l) aw (aw && imay Γ l) (imay Γ r) c l r)) 0 s _ _
    apply WP.append
    refine WP.mono (opdG_ok hql hwl (ihl.1 _ d s hΓ hwl)) (fun h => Or.inr (Or.inl h)) ?_
    rintro k t ⟨rfl, tm, tl⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    apply WP.append
    refine WP.mono (opdG_ok hqr (wfA_congr hwr tb) (ihr.1 _ _ t (hΓ.congr tb) (wfA_congr hwr tb))) (fun h => Or.inr (Or.inr (Hit_congr hwr tb h))) ?_
    rintro k t2 ⟨rfl, tm2, tr⟩
    rw [semE_congr hwr tb] at tr
    refine WP.mono (valCmp_ok hΓ hwl hwr hql hqr (fun h => (Bool.and_eq_true _ _ ▸ h).1) (tl.up (fun i hi => tm2 i (by omega))) tr) Or.inl ?_
    rintro k t3 ⟨rfl, h1, h2⟩
    exact ⟨rfl, fun i hi => by rw [h1, tm2 i (by omega)]; exact tm i hi, h2⟩
  | neV l r ihl ihr =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨hwl, hwr⟩ := hw
    have hql : (aw && imay Γ l) = true → imay Γ l = true := fun h => (Bool.and_eq_true _ _ ▸ h).2
    have hqr : (aw && imay Γ r) = true → imay Γ r = true := fun h => (Bool.and_eq_true _ _ ▸ h).2
    show WP (opdG Γ base d (aw && imay Γ l) l ++ (opdG Γ base (d + opdM (aw && imay Γ l) l) (aw && imay Γ r) r ++ valNe Γ base d (d + opdM (aw && imay Γ l) l) aw (aw && imay Γ l) (aw && imay Γ r) l r)) 0 s _ _
    apply WP.append
    refine WP.mono (opdG_ok hql hwl (ihl.1 _ d s hΓ hwl)) (fun h => Or.inr (Or.inl h)) ?_
    rintro k t ⟨rfl, tm, tl⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    apply WP.append
    refine WP.mono (opdG_ok hqr (wfA_congr hwr tb) (ihr.1 _ _ t (hΓ.congr tb) (wfA_congr hwr tb))) (fun h => Or.inr (Or.inr (Hit_congr hwr tb h))) ?_
    rintro k t2 ⟨rfl, tm2, tr⟩
    rw [semE_congr hwr tb] at tr
    refine WP.mono (valNe_ok hΓ hwl hwr hql hqr (fun h => (Bool.and_eq_true _ _ ▸ h).1) (fun h => (Bool.and_eq_true _ _ ▸ h).1) (tl.up (fun i hi => tm2 i (by omega))) tr) Or.inl ?_
    rintro k t3 ⟨rfl, h1, h2⟩
    exact ⟨rfl, fun i hi => by rw [h1, tm2 i (by omega)]; exact tm i hi, h2⟩
  | ch3 c1 c2 a b e iha ihb ihe =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨hwa, hwb, hwe⟩ := hw
    have hqb : (aw && imay Γ b) = true → imay Γ b = true := fun h => (Bool.and_eq_true _ _ ▸ h).2
    show WP (opdG Γ base d (imay Γ a) a ++ (opdG Γ base (d + opdM (imay Γ a) a) (aw && imay Γ b) b ++
      (pairG Γ base d (d + opdM (imay Γ a) a) ((opdG Γ base (d + opdM (imay Γ a) a + opdM (aw && imay Γ b) b) (imay Γ e) e).length +
          ((valCmp Γ base (d + opdM (imay Γ a) a) (d + opdM (imay Γ a) a + opdM (aw && imay Γ b) b) aw (aw && imay Γ b) (imay Γ e) c2 b e).length - (if aw = true then 2 else 1))) (imay Γ a) (aw && imay Γ b) c1 a b ++
        (opdG Γ base (d + opdM (imay Γ a) a + opdM (aw && imay Γ b) b) (imay Γ e) e ++
          valCmp Γ base (d + opdM (imay Γ a) a) (d + opdM (imay Γ a) a + opdM (aw && imay Γ b) b) aw (aw && imay Γ b) (imay Γ e) c2 b e)))) 0 s _ _
    generalize hd1 : d + opdM (imay Γ a) a = d1
    generalize hd2 : d1 + opdM (aw && imay Γ b) b = d2
    apply WP.append
    refine WP.mono (opdG_ok id hwa (iha.1 _ d s hΓ hwa)) (fun h => Or.inr (Or.inl h)) ?_
    rintro k t ⟨rfl, tm, tl⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    apply WP.append
    refine WP.mono (opdG_ok hqb (wfA_congr hwb tb) (ihb.1 _ _ t (hΓ.congr tb) (wfA_congr hwb tb))) (fun h => Or.inr (Or.inr (Or.inl (Hit_congr hwb tb h)))) ?_
    rintro k t2 ⟨rfl, tm2, tr⟩
    rw [semE_congr hwb tb] at tr
    have t2m : ∀ i, i < base + d → t2.m i = s.m i := fun i hi => by rw [tm2 i (by omega)]; exact tm i hi
    have tb2 : ∀ i, i < base → t2.m i = s.m i := fun i hi => t2m i (by omega)
    apply WP.append
    refine WP.mono (pairG_ok (T := False) hΓ hwa hwb id hqb (tl.up (fun i hi => tm2 i (by omega))) tr) False.elim ?_
    rintro k t3 ⟨hk, t3m⟩
    cases hc : trC c1 (semE s.m a) (semE s.m b)
    · -- 前の比べで外れた: `!_` を置く所まで飛ぶ
      rw [hc] at hk; simp only [Bool.false_eq_true, ite_false] at hk
      apply WP.append
      refine WP.skip hk ?_
      refine WP.mono valCmp_tail id ?_
      rintro k u ⟨rfl, um, up⟩
      have hs : semE s.m (.ch3 c1 c2 a b e) = none := by simp only [semE, hc]; rfl
      rw [hs]
      exact ⟨rfl, fun i hi => by rw [um, t3m]; exact t2m i hi, up⟩
    · rw [hc] at hk; simp only [ite_true] at hk; subst hk
      have tb3 : ∀ i, i < base → t3.m i = s.m i := fun i hi => by rw [t3m]; exact tb2 i hi
      have hs : semE s.m (.ch3 c1 c2 a b e) = semE s.m (.cmp c2 b e) := by simp only [semE, hc, Bool.true_and]
      apply WP.append
      refine WP.mono (opdG_ok id (wfA_congr hwe tb3) (ihe.1 _ _ t3 (hΓ.congr tb3) (wfA_congr hwe tb3))) (fun h => Or.inr (Or.inr (Or.inr (Hit_congr hwe tb3 h)))) ?_
      rintro k t4 ⟨rfl, tm4, te⟩
      rw [semE_congr hwe tb3] at te
      refine WP.mono (valCmp_ok hΓ hwb hwe hqb id (fun h => (Bool.and_eq_true _ _ ▸ h).1) (tr.up (fun i hi => by rw [tm4 i (by omega), t3m])) te) (fun h => Or.inl (by rw [hs]; exact h)) ?_
      rintro k t5 ⟨rfl, h1, h2⟩
      refine ⟨rfl, fun i hi => by rw [h1, tm4 i (by omega), t3m]; exact t2m i hi, ?_⟩
      rw [hs]; exact h2
  | sel c v ihc ihv =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨hwc, -, hwv⟩ := hw
    simp only [compP]
    generalize hV : compP Γ base (aw && imay Γ v) d v ++ tailV Γ aw (mu Γ c) v = V
    apply WP.append
    refine WP.mono (ihc.1 (imay Γ c) d s hΓ hwc) Or.inl ?_
    rintro k t ⟨rfl, tm, tp⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    obtain ⟨r1, r2, r3, -⟩ := read_g hΓ hwc id tp
    -- c が値の時の、v
    have body : (semE s.m c).isSome = true → ∀ u : St, (∀ i, i < base + d → u.m i = s.m i) →
        WP V 0 u (Hit s.m (.sel c v)) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ PostE Γ aw (.sel c v) (semE s.m (.sel c v)) (t.r 0) (t.r 17)) := by
      intro hc u um
      have ub : ∀ i, i < base → u.m i = s.m i := fun i hi => um i (by omega)
      have hv := hwv hc
      have hs : semE s.m (.sel c v) = semE s.m v := by simp only [semE, hc, ite_true]
      rw [← hV]
      apply WP.append
      refine WP.mono (ihv.1 _ d u (hΓ.congr ub) (wfA_congr hv ub)) (fun h => Or.inr ⟨hc, Or.inr (Hit_congr hv ub h)⟩) ?_
      rintro k w ⟨rfl, wm, wp⟩
      rw [semE_congr hv ub] at wp
      refine WP.mono (tailV_ok (T := False) hΓ hv rfl wp) (fun h => Or.inr ⟨hc, Or.inl (h.elim (·.2) False.elim)⟩) ?_
      rintro k y ⟨rfl, ym, yp⟩
      refine ⟨rfl, fun i hi => by rw [ym, wm i hi]; exact um i hi, ?_⟩
      rw [hs]; unfold PostV at yp; simp only [PostE]
      cases aw
      · simp only [Bool.false_eq_true, ite_false] at yp ⊢
        have hmm : mu Γ (.sel c v) = (mu Γ c || mu Γ v) := rfl
        rw [hmm]
        cases hmc : mu Γ c
        · cases hmv : mu Γ v
          · exact yp.2.1 hmv
          · exact yp.1 hmv
        · exact yp.2.2 hmc
      · exact yp
    cases hm : mu Γ c
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]; exact body (r1 hm) t tm
    · simp only [ite_true]
      apply WP.append
      refine WP.mono (selT_ok (v := semE s.m c) (r2 hm) r3) id ?_
      rintro k u ⟨um, ⟨hc, rfl⟩ | ⟨hc, rfl, u0, u17⟩⟩
      · exact body hc u (fun i hi => by rw [um]; exact tm i hi)
      · refine WP.skip (k := 0) rfl ⟨rfl, fun i hi => by rw [um]; exact tm i hi, ?_⟩
        have hs : semE s.m (.sel c v) = none := by simp only [semE, hc]; rfl
        have hmm : mu Γ (.sel c v) = true := by show (mu Γ c || mu Γ v) = true; rw [hm]; rfl
        rw [hs]; simp only [PostE, hmm]
        cases aw
        · simp [decode, u0]
        · simp [decodeP, u0, u17 rfl]
  | alt a b iha ihb =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨hwa, -, hwb⟩ := hw
    simp only [compP]
    have hqa : (aw && imay Γ a) = true → imay Γ a = true := fun h => (Bool.and_eq_true _ _ ▸ h).2
    apply WP.append
    refine WP.mono (iha.1 (aw && imay Γ a) d s hΓ hwa) Or.inl ?_
    rintro k t ⟨rfl, tm, tp⟩
    have tb : ∀ i, i < base → t.m i = s.m i := fun i hi => tm i (by omega)
    obtain ⟨r1, r2, r3, r4⟩ := read_g hΓ hwa hqa tp
    have hmm : mu Γ (.alt a b) = (mu Γ a && mu Γ b) := rfl
    cases hm : mu Γ a
    · -- a は必ず値
      simp only [Bool.false_eq_true, ite_false]
      have ha := r1 hm
      have hs : semE s.m (.alt a b) = semE s.m a := by simp only [semE, ha, ite_true]
      refine WP.mono (tailV_ok (g := false) (T := False) hΓ hwa rfl tp) (fun h => h.elim (fun h => by cases h.1) False.elim) ?_
      rintro k y ⟨rfl, ym, yp⟩
      refine ⟨rfl, fun i hi => by rw [ym]; exact tm i hi, ?_⟩
      rw [hs]; unfold PostV at yp; simp only [PostE, hmm, hm, Bool.false_and, Bool.false_eq_true, ite_false]
      cases aw
      · exact yp.2.1 hm
      · exact yp
    · simp only [ite_true]
      generalize hB : compP Γ base (aw && imay Γ b) d b ++ tailV Γ aw false b = B
      apply WP.append
      refine WP.mono (altT_ok (v := semE s.m a) (r2 hm) r3) id ?_
      rintro k u ⟨um, u0, u17, rfl⟩
      have um' : ∀ i, i < base + d → u.m i = s.m i := fun i hi => by rw [um]; exact tm i hi
      cases ha : (semE s.m a).isSome
      · -- b を読む
        simp only [Bool.false_eq_true, ite_false]
        have hb := hwb ha
        have ub : ∀ i, i < base → u.m i = s.m i := fun i hi => um' i (by omega)
        have hs : semE s.m (.alt a b) = semE s.m b := by simp only [semE, ha]; rfl
        rw [← hB]
        apply WP.append
        refine WP.mono (ihb.1 _ d u (hΓ.congr ub) (wfA_congr hb ub)) (fun h => Or.inr ⟨ha, Or.inr (Hit_congr hb ub h)⟩) ?_
        rintro k w ⟨rfl, wm, wp⟩
        rw [semE_congr hb ub] at wp
        refine WP.mono (tailV_ok (g := false) (T := False) hΓ hb rfl wp) (fun h => h.elim (fun h => by cases h.1) False.elim) ?_
        rintro k y ⟨rfl, ym, yp⟩
        refine ⟨rfl, fun i hi => by rw [ym, wm i hi]; exact um' i hi, ?_⟩
        rw [hs]; unfold PostV at yp; simp only [PostE, hmm, hm, Bool.true_and]
        cases aw
        · simp only [Bool.false_eq_true, ite_false] at yp ⊢
          cases hmb : mu Γ b
          · exact yp.2.1 hmb
          · exact yp.1 hmb
        · exact yp
      · -- a が値
        simp only [ite_true]
        refine WP.skip (k := 0) rfl ⟨rfl, um', ?_⟩
        have hs : semE s.m (.alt a b) = semE s.m a := by simp only [semE, ha, ite_true]
        have hx := r4 ha
        rw [hs, u0, u17]; simp only [PostE, hmm, hm, Bool.true_and]
        cases aw
        · simp only [Bool.false_eq_true, ite_false]
          have hne : t.r 0 ≠ NICHE := by have := r2 hm rfl; rw [ha] at this; simpa using this.symm
          cases mu Γ b
          · exact hx
          · rw [hx]; simp only [ite_true, decode]; exact ite_eq_right hne
        · simp only [ite_true]
          rw [hx]
          by_cases hn : t.r 0 = NICHE
          · cases hi : imay Γ a
            · have := r2 hm (by rw [hi]; rfl); rw [ha] at this; simp [hn] at this
            · have := r3 (by rw [hi]; rfl); rw [ha] at this
              have hf : ¬ t.r 17 = 0#64 := by simpa [hn] using this.symm
              simp [decodeP, hn, hf]; rw [toInt_niche]; rfl
          · simp [decodeP, hn]
  | sh k q e ih =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨ho, hwe⟩ := hw
    obtain ⟨o, l, r, rfl⟩ : ∃ o l r, e = .op o l r := by cases e <;> first | exact ⟨_, _, _, rfl⟩ | cases ho
    simp only [compP]; split
    · exact ih.1 aw d s hΓ hwe
    · rename_i hb
      have hcv : ∀ i, i < base + d → i ≠ cv k ∧ i ≠ cv k + 1 := by intro i hi; unfold cv; omega
      have hmin : semE s.m (.op o l r) = some MINI → Hit s.m (.sh k q (.op o l r)) := fun h => Or.inl h
      cases q
      · simp only [Bool.false_eq_true, ite_false]
        apply WP.append
        refine WP.mono (ih.1 false d s hΓ hwe) id ?_
        rintro k' t ⟨rfl, tm, tp⟩
        have hse : ∀ m' : Nat → W, (∀ i, i < base → m' i = s.m i) → semE m' (.op o l r) = semE s.m (.op o l r) := fun m' h => semE_congr hwe h
        have um : ∀ i, i < base + d → (putC k false t).m i = s.m i := fun i hi => by
          simp only [putC, Bool.false_eq_true, ite_false, (hcv i hi).1]; exact tm i hi
        refine ⟨?_, ?_⟩
        · show RP false (semE (putC k false t).m (bareE (.op o l r))) _ _
          rw [bareE_sem, hse _ (fun i hi => um i (by omega))]
          have : (putC k false t).m (cv k) = t.r 0 := by simp [putC]
          rw [this]; exact tp
        · refine WP.mono (cseM_ok (m := s.m) hΓ hwe aw (s := putC k false t) tp) False.elim ?_
          rintro k'' u ⟨rfl, um', up⟩; exact ⟨rfl, fun i hi => by rw [um']; exact um i hi, up⟩
      · simp only [ite_true]
        apply WP.append
        refine WP.mono (ih.1 true d s hΓ hwe) id ?_
        rintro k' t ⟨rfl, tm, tp⟩
        have hse : ∀ m' : Nat → W, (∀ i, i < base → m' i = s.m i) → semE m' (.op o l r) = semE s.m (.op o l r) := fun m' h => semE_congr hwe h
        let t1 : St := stepJ (.i (.str 0 (cv k))) t
        have um : ∀ i, i < base + d → (putC k true t1).m i = s.m i := fun i hi => by
          simp only [putC, ite_true, (hcv i hi).2, ite_false, t1, stepJ, step, (hcv i hi).1]; exact tm i hi
        have h0 : (putC k true t1).r 0 = t.r 0 := rfl
        have h17 : (putC k true t1).r 17 = t.r 17 := rfl
        show CellOk k true (bareE (.op o l r)) (putC k true t1) ∧ _
        refine ⟨?_, ?_⟩
        · show RP true (semE (putC k true t1).m (bareE (.op o l r))) _ _
          rw [bareE_sem, hse _ (fun i hi => um i (by omega))]
          have e1 : (putC k true t1).m (cv k) = t.r 0 := by simp [putC, t1, stepJ, step]
          have e2 : (putC k true t1).m (cv k + 1) = t.r 17 := by simp [putC, t1, stepJ, step]
          rw [e1, e2]; exact tp
        · cases aw
          · simp only [Bool.false_eq_true, ite_false]
            refine WP.mono (unflag14_ok (v := semE s.m (.op o l r)) (s := putC k true t1) tp) hmin ?_
            rintro k'' u ⟨rfl, um', up⟩; exact ⟨rfl, fun i hi => by rw [um']; exact um i hi, up⟩
          · simp only [ite_true]
            exact ⟨rfl, um, tp⟩
  | rf k q e ih =>
    refine ⟨fun aw d s hΓ hw => ?_, fun f i d n s _ hw => hw.elim⟩
    obtain ⟨ho, hwe⟩ := hw
    have hmin : semE s.m e = some MINI → Hit s.m (.rf k q e) := by
      intro h; cases e <;> first | exact Or.inl h | cases ho
    simp only [compP]
    cases q
    · simp only [Bool.false_eq_true, ite_false]
      intro hc
      have hp : RP false (semE s.m e) ((s.set 0 (s.m (cv k))).r 0) 0 := by rw [← bareE_sem]; exact hc
      refine WP.mono (cseM_ok (m := s.m) hΓ hwe aw (s := s.set 0 (s.m (cv k))) hp) False.elim ?_
      rintro k'' u ⟨rfl, um', up⟩; exact ⟨rfl, fun i hi => by rw [um']; rfl, up⟩
    · simp only [ite_true]
      intro hc
      have hp : decodeP (s.m (cv k)) (s.m (cv k + 1)) = semE s.m e := by rw [← bareE_sem]; exact hc
      cases aw
      · simp only [Bool.false_eq_true, ite_false]
        refine WP.mono (unflagL_ok (v := semE s.m e) (s := s.set 0 (s.m (cv k))) hp) hmin ?_
        rintro k'' u ⟨rfl, um', up⟩; exact ⟨rfl, fun i hi => by rw [um']; rfl, up⟩
      · simp only [ite_true]
        refine wp_act rfl ⟨rfl, fun i hi => rfl, ?_⟩
        show decodeP _ _ = semE s.m e
        simpa [stepJ, step, St.set] using hp
  | anil => exact ⟨fun aw d s _ hw => hw.elim, fun f i d n s _ _ => ⟨fun _ _ => rfl, Or.inl ⟨rfl, trivial⟩⟩⟩

/-- **式の意味保存**: 翻訳した命令の並びを走らせると、終わりに着けば、x0(と、頼まれた時は印 x17)に式の値が置かれ、枠の `base + d` より前は変わらない。
終わりに着かずに罠 7 で止まるのは、途中の演算のどれかの値がちょうど Int の最小値になる時だけ -/
theorem compP_ok {Γ : Ctx} (base : Nat) (e : E) (aw : Bool) (d : Nat) (s : St) (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) :
    WP (compP Γ base aw d e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base + d → t.m i = s.m i) ∧ PostE Γ aw e (semE s.m e) (t.r 0) (t.r 17)) := (compB_ok base e).1 aw d s hΓ hw

/-- 関数の答えの読み: 演算は、頼まれていれば対の読み・そうでなければ 1 語の読み。名前は対の読み(印 1 を添える)、呼びは `PostE` の読み、字面・符号は 1 語の読み -/
def RootE (Γ : Ctx) (e : E) (v : Option Int) (x f : W) : Prop :=
  match e with
  | .op _ _ _ | .cmp _ _ _ | .neV _ _ | .ch3 _ _ _ _ _ | .sh _ _ _ | .rf _ _ _ => RP (rootAw Γ e) v x f
  | .var _ => decodeP x f = v
  | .callN _ _ | .sel _ _ | .alt _ _ => PostE Γ (rootAw Γ e) e v x f
  | _ => decode x = v

theorem rootP_ok {Γ : Ctx} (base : Nat) (e : E) (s : St) (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) :
    WP (rootP Γ base e) 0 s (Hit s.m e) (fun k t => k = 0 ∧ (∀ i, i < base → t.m i = s.m i) ∧
      RootE Γ e (semE s.m e) (t.r 0) (t.r 17)) := by
  unfold rootP
  apply WP.append
  refine WP.mono (compP_ok base e (rootAw Γ e) 0 s hΓ hw) id ?_
  rintro k t ⟨rfl, hm, hp⟩
  cases e with
  | var j =>
    refine wp_act rfl ⟨rfl, fun i hi => hm i (by omega), ?_⟩
    simp only [RootE]
    have hp' : semE s.m (.var j) = some (t.r 0).toInt := hp
    rw [hp']
    by_cases h : t.r 0 = NICHE
    · have := (niche_iff _).1 h
      simp [stepJ, St.set, decodeP, h]; rw [toInt_niche]; rfl
    · simp [stepJ, St.set, decodeP, h]
  | lit n =>
    refine ⟨rfl, fun i hi => hm i (by omega), ?_⟩
    have hp' : semE s.m (.lit n) = some (t.r 0).toInt := hp
    have hn : n = (t.r 0).toInt := by simpa [semE] using hp'
    have h0 : 0 ≤ n := hw.1
    simp only [RootE]; rw [hp']; simp only [decode]
    exact ite_eq_right (by rw [niche_iff]; omega)
  | neg a => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | op o l r => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | cmp c l r => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | neV l r => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | ch3 c1 c2 a b e => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | sh k q e => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | rf k q e => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | sel c v => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | alt c v => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | callN f as => exact ⟨rfl, fun i hi => hm i (by omega), hp⟩
  | _ => exact absurd hw (by simp [wfA])

/-- 途中のどの演算の値も最小値にならなければ、必ず終わりに着いて、答えは式の値 -/
theorem rootP_reaches {Γ : Ctx} (base : Nat) (e : E) (s : St) (hΓ : GSP base s.m Γ) (hw : wfA base s.m e) (hh : ¬ Hit s.m e)
    (hcb : base ≤ CB) (hK : ∀ f s t, Env.K f s = some t → t.m = s.m) (hc : chkD base (rootP Γ base e) [some []] = true) :
    ∃ t, ex (rootP Γ base e) 0 s = some (0, t) ∧ (∀ i, i < base → t.m i = s.m i) ∧
      RootE Γ e (semE s.m e) (t.r 0) (t.r 17) := by
  have h := ((rootP_ok base e s hΓ hw).lift hcb hK hc ⟨[], rfl, fun x hx => by cases hx⟩).sound
  cases he : ex (rootP Γ base e) 0 s with
  | none => rw [he] at h; exact absurd h hh
  | some p => obtain ⟨k, t⟩ := p; rw [he] at h; obtain ⟨rfl, h1, h2⟩ := h; exact ⟨t, rfl, h1, h2⟩


end Calls

/-! ## 約束 `EnvOk` は空でない

約束を満たす呼び先の例(2 つの実引数の和を、対で返す関数)。上の定理の前提が、ありえない物でないことの確かめ -/
namespace CallEx
@[reducible] def att : Att := { pr := fun _ => true, rm := fun _ => true, w1 := fun _ => false, rg := fun _ => some (MINI, M), sf := fun _ _ => false, slf := 0, me := true }
def phi : List Int → Option Int
  | [x, y] => clampD (x + y)
  | _ => none
@[reducible] def env : Env :=
  { Φ := fun _ => phi, Dom := fun _ vs => vs.length = 2, Bad := fun _ _ => False,
    L := fun _ => none, K := fun _ s => let v := phi [(s.r 0).toInt, (s.r 1).toInt]; some ((s.set 0 (BitVec.ofInt 64 (v.getD MINI))).set 17 (if v.isSome then 1#64 else 0#64)) }

theorem envOk : @EnvOk att env := by
  letI := att; letI := env
  have hin : ∀ vs z, phi vs = some z → MINI ≤ z ∧ z ≤ M := by
    intro vs z h; unfold phi at h; split at h
    · exact (clampD_in h).2
    · cases h
  refine @EnvOk.mk att env ?_ ?_ ?_ ?_
  · intro f vs _ h; cases h
  · intro f vs z _ h; exact ⟨(MINI, M), rfl, hin vs z h⟩
  · intro f r h; cases h; unfold MINI M; omega
  · intro f vs s hd hr
    have hd' : vs.length = 2 := hd
    obtain ⟨x, y, rfl⟩ : ∃ x y, vs = [x, y] := by
      match vs, hd' with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    have h0 : (s.r 0).toInt = x := hr 0 (by simp)
    have h1 : (s.r 1).toInt = y := hr 1 (by simp)
    refine ⟨rfl, ?_⟩
    show decodeP _ _ = phi [x, y]
    simp only [h0, h1]
    cases hp : phi [x, y] with
    | none => simp [St.set, decodeP]; decide
    | some z =>
      have hz := hin _ _ hp
      have e : (BitVec.ofInt 64 z).toInt = z := toInt_ofInt' z (by unfold MINI M at hz; omega)
      by_cases hn : BitVec.ofInt 64 z = NICHE
      · have : z = MINI := by rw [← e, hn, toInt_niche]; rfl
        have h' : BitVec.ofInt 64 MINI = NICHE := by decide
        simp [St.set, decodeP, this, h']
      · simp [St.set, decodeP, hn, e]
end CallEx

end SirZP
