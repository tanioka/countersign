import SirZT
import Std.Tactic.BVDecide
/-!
# 案 D の段 1(2026-12-26): 1 語の Int が Int の最小値(値)を持つ時の見張り

alpha1 V5 では、最小値 -2^63 は値である【仕様】。案 D では、`!_` にならない 1 語の Int(仮引数など)は、印のビット列
(`NICHE`)も最小値の値として持つ【実装】。そういう項を `lw`・`rw`(左・右)で表す。

和・差の熱い道は `adds`/`subs; ccmp xzr, r, #1, vc; b.vs 冷` で、溢れたか、答えが印のビット列なら冷たい道へ行く。
冷たい道の頭の見張り(sign_asm.py の min_guard_cold)は、そこで「溢れずに最小値に着いた(値)」かを、旗を使わずに決める。
ここでは、見張りが出す命令の並びをそのまま Bool の関数に書き、冷たい道に来た時の答えが仕様と同じであることを示す。

仕様の側(`legit…`): 溢れず、答えがちょうど最小値で、`!_` の項(1 語の値でなく印のビット列の項)が無い。
`!_` の項は、ふつうは冷たい道の前で分けてある。ここでは、分けていない項(読んだ語など)が来ても答えが正しいことまで示す。
-/

namespace SirZW1
open SirZT

abbrev MINW : W := BitVec.intMin 64

/-- 和が溢れずに最小値に着き、`!_` の項が無い(仕様) -/
def legitAdd (lw rw : Bool) (x y : W) : Bool :=
  !x.saddOverflow y && x + y == MINW && (lw || x != MINW) && (rw || y != MINW)

/-- 差が溢れずに最小値に着き、`!_` の項が無い(仕様) -/
def legitSub (lw rw : Bool) (x y : W) : Bool :=
  !x.ssubOverflow y && x - y == MINW && (lw || x != MINW) && (rw || y != MINW)

/-- 答えを見る最後の 2 行: 1 語の値の項があれば `sub x12, x9, x13; cbz`(ちょうど最小値)、無ければ `add x12, x9, x9; cbz` -/
def tailAdd (lw rw : Bool) (r : W) : Bool := if lw || rw then r == MINW else r + r == 0

/-- 和(右も左も変数)の見張り。`tbz/tbnz x10, #63`・`add x12, x10, x10; cbz`・`cbnz x10` の並び -/
def guardAdd (lw rw : Bool) (x y : W) : Bool :=
  let ry := !rw && y + y == 0                          -- 右が `!_`(印のビット列。左は 0)
  let r := x + y
  if lw then
    (if y.msb then (if ry then false else tailAdd lw rw r) else (if y != 0 then false else tailAdd lw rw r))
  else
    (if !y.msb then false else (if ry then false else tailAdd lw rw r))

/-- 和の見張りは、冷たい道に来た時、仕様と同じ答えを出す -/
theorem guardAdd_ok (lw rw : Bool) (x y : W) (h : x.saddOverflow y = true ∨ x + y = MINW) :
    guardAdd lw rw x y = legitAdd lw rw x y := by
  cases lw <;> cases rw <;> simp only [guardAdd, legitAdd, tailAdd] <;> bv_decide

/-- 差(右も左も変数)の見張り。`tbnz x10, #63, 溢れ`、左が 1 語の値でなければ `cbz x10, 溢れ`、最後に `add x12, x9, x9; cbz` -/
def guardSub (lw _rw : Bool) (x y : W) : Bool :=
  let r := x - y
  if y.msb then false else (if !lw && y == 0 then false else r + r == 0)

theorem guardSub_ok (lw rw : Bool) (x y : W) (h : x.ssubOverflow y = true ∨ x - y = MINW) :
    guardSub lw rw x y = legitSub lw rw x y := by
  cases lw <;> cases rw <;> simp only [guardSub, legitSub] <;> bv_decide

/-- 右が字面 c の和(c は字面なので印のビット列でない)。c ≥ 0 なら、左が 1 語の値で c = 0 の時だけ答えを見る。c < 0 なら答えを見る -/
def guardAddR (lw : Bool) (c x : W) : Bool :=
  if !c.msb then (if c == 0 && lw then x + c + (x + c) == 0 else false) else x + c + (x + c) == 0

theorem guardAddR_ok (lw : Bool) (c x : W) (hc : c ≠ MINW) (h : x.saddOverflow c = true ∨ x + c = MINW) :
    guardAddR lw c x = legitAdd lw true x c := by
  cases lw <;> simp only [guardAddR, legitAdd] <;> bv_decide

/-- 右が字面 c の差。c ≤ 0 なら、左が 1 語の値で c = 0 の時だけ答えを見る。c > 0 なら答えを見る -/
def guardSubR (lw : Bool) (c x : W) : Bool :=
  if c.msb || c == 0 then (if c == 0 && lw then x - c + (x - c) == 0 else false) else x - c + (x - c) == 0

theorem guardSubR_ok (lw : Bool) (c x : W) (hc : c ≠ MINW) (h : x.ssubOverflow c = true ∨ x - c = MINW) :
    guardSubR lw c x = legitSub lw true x c := by
  cases lw <;> simp only [guardSubR, legitSub] <;> bv_decide

/-- 左が字面 c の差。c ≥ 0 なら見張りは無い(最小値には着かない)。c < 0 なら答えを見る。
前の版は c ≥ 0 でも答えを見ていて、`1 - (0 - MAX)` の溢れ(答えのビット列が印と同じ)を最小値と読んでいた -/
def guardSubL (c y : W) : Bool := if !c.msb then false else c - y + (c - y) == 0

theorem guardSubL_ok (rw : Bool) (c y : W) (hc : c ≠ MINW) (h : c.ssubOverflow y = true ∨ c - y = MINW) :
    guardSubL c y = legitSub true rw c y := by
  cases rw <;> simp only [guardSubL, legitSub] <;> bv_decide

/-- 前の版の左が字面の差の見張りは、c = 1・y = -MAX で誤る(溢れを最小値と読む) -/
example : (1 - (-(BitVec.ofInt 64 (2 ^ 63 - 1))) : W) + (1 - (-(BitVec.ofInt 64 (2 ^ 63 - 1)))) = 0 ∧
    legitSub true false 1 (-(BitVec.ofInt 64 (2 ^ 63 - 1))) = false := by
  constructor <;> decide

/-! ## 積: 片方が 1 なら、答えが最小値なのはもう片方が最小値の時だけ
`!_` の項(1 語の値でない印のビット列)の × 1 は `!_` なので、その項が 1 語の値でない時だけ `sub x12, xN, #1; cbz` で外す。
1 語の値なら、最小値 × 1 は最小値(値)。上の語を見る `smulh` の見分けは SirZT.mul_core と同じ。 -/
theorem mul_one_min (x y : W) (h1 : x.toInt = 1) (hp : x.toInt * y.toInt = -(2 ^ 63)) : y = MINW := by
  apply BitVec.eq_of_toInt_eq
  rw [h1, Int.one_mul] at hp
  rw [hp]; simp [BitVec.toInt_intMin]

/-! ## 割り算: 最小値 ÷ -1 だけが溢れる。最小値 ÷ 1 だけが最小値になる -/
theorem tdiv_range (a b : Int) (ha : -(2 ^ 63 : Int) ≤ a ∧ a < 2 ^ 63) (hb : b ≠ 0) (hn : ¬ (a = -(2 ^ 63) ∧ b = -1)) :
    -(2 ^ 63 : Int) ≤ a.tdiv b ∧ a.tdiv b < 2 ^ 63 := by
  have hq : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  have hbn : b.natAbs ≠ 0 := by omega
  by_cases h1 : b.natAbs = 1
  · have : b = 1 ∨ b = -1 := by omega
    rcases this with e | e
    · subst e; simp [Int.tdiv_one]; omega
    · subst e; simp [Int.tdiv_neg, Int.tdiv_one]; omega
  · have h2 : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left (by omega) (by omega)
    have h3 : a.natAbs ≤ 2 ^ 63 := by omega
    have : a.natAbs / 2 ≤ 2 ^ 62 := by omega
    omega

/-- 最小値 ÷ -1 は 2^63 で、Int の外(溢れ) -/
theorem tdiv_min_neg_one : (-(2 ^ 63 : Int)).tdiv (-1) = 2 ^ 63 := by decide

end SirZW1
