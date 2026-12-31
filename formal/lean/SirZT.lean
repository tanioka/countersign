/-
  SIR-Z → AArch64 の翻訳の意味保存。今の処理系(根の sign_asm.py)の命令列について。
  前の版の処理系(old/)の old/formal/lean/SirZAsm.lean を写し、今の処理系の命令の形に合わせて改めた物。Mathlib なし。

  前の版から改めた所(2026-12-21):
  * 溢れ: 前の版は `adds; csel x0, x13, x9, vs`(溢れたら `!_` の印を選ぶ)。今の版は `adds; ccmp xzr, x9, #1, vc; b.vs 冷; mov x0, x9`
    (掛け算は `cmp x12, x11, asr #63; ccmp xzr, x11, #1, eq`)。`ccmp` で「溢れた・`INT64_MIN` に着いた」を V にまとめ、
    冷たい道(関数の後ろの `adrp; mov x13, #1; str x13, [_sign_iovf]; movz x0, #0x8000, lsl #48; b 戻り`)で `!_` と溢れた印を置く。
    命令 `ccmpVc`・`ccmpEq` と、`b.vs` を「冷たい道を通って 2 つ先へ戻る」1 歩にした `bvsC` を足し、状態に溢れた印 `iovf` を足した。
    冷たい道を本当に後ろに置いた配置でも同じに動くことは SirZTOut.lean(`lower_steps`)。
  * テンプレート(GENERATED の 24 個)は今の処理系の出力から sirzt_gen.py が作る。溢れの所の 12 個だけが前の版と違う。
  * 行(`Rows`): 条件の成り立った最初の行の値が、`!_` でも答え(2026-12-31 の設計者の決め。前の alpha1 の R128 では、値が `!_` なら次の行へ進み、
    `compileR` に見張り `rguard` があった)。
  * 枝の文脈の範囲(2026-12-21): 今の処理系は `!_` になりうるかの見積もりで、仮引数の範囲(枝の条件で絞った物)から
    `+ - *` が溢れないと分かれば見張りを省く。範囲の文脈 `Ctx`・式の範囲 `rng`(`+ - * / %`)・条件で絞る `condUpd`・
    次の行へ渡す `rowNext` を今の処理系と同じ規則で定め、`compileR` は文脈を持つ。正しさは `rng_sound`・`novG_sound`・
    `condUpd_sound`。そのため式・条件・行の 5 つの定理(`mb_sound`・`compileS_ok`・`cmpPre_ok`・`compileC_ok`・`compileR_ok`)の
    前提 `hnov` を「どの環境でも溢れない」から「今の環境 ρ で溢れない」に弱めた(呼び・再帰の定理は前のまま、呼ぶ所で当てる)。
  * 実 asm との照合は test_sirzt_lean.py(--no-peephole --no-opt --no-range、深さの検査なし)。
  ほかの定義・定理(式・条件・呼び・再帰のループの橋)は前の版のまま、改めた命令の上でそのまま通る。

  * 値の表し方(value_representation.md): `!_` は `INT64_MIN`(niche)。値は 2 の補数の 64 ビット。
  * 範囲: Int の値域は `[-M, M]`、`M = 2^63 - 1`。溢れ・`INT64_MIN` に着く結果は `!_`(設計者の答え 2026-11-25)。
-/

namespace SirZT

def M : Int := 2 ^ 63 - 1
def clamp (z : Int) : Option Int := if -M ≤ z ∧ z ≤ M then some z else none

inductive AOp | add | sub | mul | div | mod
  deriving DecidableEq, Repr

def arithInt : AOp → Int → Int → Option Int
  | .add, a, b => clamp (a + b)
  | .sub, a, b => clamp (a - b)
  | .mul, a, b => clamp (a * b)
  | .div, a, b => if b = 0 then none else clamp (a.tdiv b)
  | .mod, a, b => if b = 0 then none else clamp (a - a.tdiv b * b)

/-- `!_` は算術の単位元(operator_table.md の爆発律) -/
def arith (o : AOp) : Option Int → Option Int → Option Int
  | some a, some b => arithInt o a b
  | some a, none   => some a
  | none,   some b => some b
  | none,   none   => none

/-! ## 値の表し方 -/

abbrev W := BitVec 64
def NICHE : W := BitVec.intMin 64

def decode (x : W) : Option Int := if x = NICHE then none else some x.toInt
def encode : Option Int → W
  | none => NICHE
  | some z => BitVec.ofInt 64 z

theorem toInt_niche : NICHE.toInt = -(2 ^ 63) := by
  simp [NICHE, BitVec.toInt_intMin]

theorem toInt_bounds (x : W) : -(2 ^ 63 : Int) ≤ x.toInt ∧ x.toInt < 2 ^ 63 := by
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  simp at h1 h2
  omega

theorem ne_niche_iff (x : W) : x ≠ NICHE ↔ x.toInt ≠ -(2 ^ 63) := by
  constructor
  · intro h e; apply h; apply BitVec.eq_of_toInt_eq; rw [e, toInt_niche]
  · intro h e; apply h; rw [e, toInt_niche]

/-- `ofInt` の `toInt` -/
theorem toInt_ofInt' (z : Int) (h : -(2 ^ 63 : Int) ≤ z ∧ z < 2 ^ 63) : (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-- 結果の語 `v` の符号つきの値が `z`(64 ビットに収まる)なら、`v` は `clamp z` の表し方 -/
theorem result_ok (v : W) (z : Int) (hv : v.toInt = z) (hz : -(2 ^ 63 : Int) ≤ z ∧ z < 2 ^ 63) :
    v = encode (clamp z) := by
  unfold clamp
  by_cases h : -M ≤ z ∧ z ≤ M
  · simp only [h, and_self, ite_true, encode]
    apply BitVec.eq_of_toInt_eq
    rw [hv, toInt_ofInt' z hz]
  · simp only [h, ite_false, encode]
    have : z = -(2 ^ 63) := by unfold M at h; omega
    apply BitVec.eq_of_toInt_eq
    rw [hv, this, toInt_niche]

/-- 溢れた結果は `clamp` で `none` -/
theorem clamp_out (z : Int) (h : z < -(2 ^ 63) ∨ z ≥ 2 ^ 63) : clamp z = none := by
  unfold clamp M; simp; omega

/-! ## 核: 入力は両方とも `!_` ではない -/

theorem add_core (x y : W) :
    (if x.saddOverflow y then NICHE else x + y) = encode (clamp (x.toInt + y.toInt)) := by
  by_cases h : x.saddOverflow y = true
  · simp only [h, ite_true]
    have : x.toInt + y.toInt ≥ 2 ^ 63 ∨ x.toInt + y.toInt < -(2 ^ 63) := by
      simp [BitVec.saddOverflow] at h; omega
    rw [clamp_out _ (by omega)]; rfl
  · have h' : ¬ x.saddOverflow y = true := h
    simp only [h, Bool.false_eq_true, ite_false]
    have h2 := BitVec.toInt_add_of_not_saddOverflow h'
    have : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2 ^ 63 := by
      simp [BitVec.saddOverflow] at h; omega
    exact result_ok _ _ h2 this

theorem sub_core (x y : W) :
    (if x.ssubOverflow y then NICHE else x - y) = encode (clamp (x.toInt - y.toInt)) := by
  by_cases h : x.ssubOverflow y = true
  · simp only [h, ite_true]
    have : x.toInt - y.toInt ≥ 2 ^ 63 ∨ x.toInt - y.toInt < -(2 ^ 63) := by
      simp [BitVec.ssubOverflow] at h; omega
    rw [clamp_out _ (by omega)]; rfl
  · have h' : ¬ x.ssubOverflow y = true := h
    simp only [h, Bool.false_eq_true, ite_false]
    have h2 := BitVec.toInt_sub_of_not_ssubOverflow h'
    have : -(2 ^ 63 : Int) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2 ^ 63 := by
      simp [BitVec.ssubOverflow] at h; omega
    exact result_ok _ _ h2 this

/-- SDIV(simp が中身を展開しないように、別の名前にしておく) -/
def sdivW (a b : W) : W := a.sdiv b

/-- SMULH: 128 ビットの符号つきの積の上の 64 ビット(ARM ARM: `result<127:64>`) -/
def smulh (x y : W) : W := BitVec.ofInt 64 ((x.toInt * y.toInt) / 2 ^ 64)

theorem prod_bound (x y : W) : (x.toInt * y.toInt) ≤ 2 ^ 126 ∧ -(2 ^ 126 : Int) ≤ x.toInt * y.toInt := by
  have hx := toInt_bounds x
  have hy := toInt_bounds y
  have h1 : (x.toInt * y.toInt).natAbs = x.toInt.natAbs * y.toInt.natAbs := Int.natAbs_mul _ _
  have h2 : x.toInt.natAbs ≤ 2 ^ 63 := by omega
  have h3 : y.toInt.natAbs ≤ 2 ^ 63 := by omega
  have h4 : x.toInt.natAbs * y.toInt.natAbs ≤ 2 ^ 63 * 2 ^ 63 := Nat.mul_le_mul h2 h3
  omega

/-- `cmp x12, x11, asr #63` が等しい ⇔ 積が 64 ビットの符号つきに収まる -/
theorem mul_core (x y : W) :
    (if smulh x y = (x * y).sshiftRight 63 then x * y else NICHE) = encode (clamp (x.toInt * y.toInt)) := by
  have hb := prod_bound x y
  generalize hP : x.toInt * y.toInt = P at hb
  have hlo : (x * y).toInt = P.bmod (2 ^ 64) := by rw [BitVec.toInt_mul, hP]
  have hsh : ((x * y).sshiftRight 63).toInt = (x * y).toInt >>> 63 := by
    rw [BitVec.toInt_sshiftRight]
  have hhi : (smulh x y).toInt = (P / 2 ^ 64).bmod (2 ^ 64) := by
    unfold smulh; rw [hP, BitVec.toInt_ofInt]
  have hlb := toInt_bounds (x * y)
  rw [Int.shiftRight_eq_div_pow] at hsh
  by_cases hc : smulh x y = (x * y).sshiftRight 63
  · simp only [hc, ite_true]
    have e := congrArg BitVec.toInt hc
    rw [hhi, hsh, hlo] at e
    have hr : -(2 ^ 63 : Int) ≤ P ∧ P < 2 ^ 63 := by
      simp only [Int.bmod_def] at e hlo ⊢; omega
    have : (x * y).toInt = P := by rw [hlo]; exact Int.bmod_eq_of_le (by omega) (by omega)
    exact result_ok _ _ this hr
  · simp only [hc, Bool.false_eq_true, ite_false]
    have : P < -(2 ^ 63) ∨ P ≥ 2 ^ 63 := by
      refine Classical.byContradiction fun hn => ?_
      apply hc
      apply BitVec.eq_of_toInt_eq
      rw [hhi, hsh, hlo]
      simp only [Int.bmod_def]; omega
    rw [clamp_out _ (by omega)]; rfl

/-- 商は被除数を超えない。被除数が `INT64_MIN` でなければ、値域の中。 -/
theorem tdiv_in_range (a b : Int) (ha : -(2 ^ 63 : Int) < a ∧ a < 2 ^ 63) : clamp (a.tdiv b) = some (a.tdiv b) := by
  have h := Int.natAbs_tdiv_le_natAbs a b
  have : -(2 ^ 63 - 1 : Int) ≤ a.tdiv b ∧ a.tdiv b ≤ 2 ^ 63 - 1 := by omega
  unfold clamp M
  have h3 : -(2 ^ 63 - 1 : Int) ≤ a.tdiv b ∧ a.tdiv b ≤ 2 ^ 63 - 1 := this
  simp only [h3, and_self, ite_true]

/-- `/`: `cmp x10, #0; b.ne ok; (niche); b done; ok: sdiv x0, x9, x10` -/
theorem div_core (x y : W) (hx : x ≠ NICHE) :
    (if y = 0 then NICHE else x.sdiv y) = encode (if y.toInt = 0 then none else clamp (x.toInt.tdiv y.toInt)) := by
  have hb := toInt_bounds x
  have hxn := (ne_niche_iff x).1 hx
  by_cases h : y = 0
  · subst h; simp [encode]
  · have hy : y.toInt ≠ 0 := fun e => h (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
    simp only [h, ite_false, hy]
    have hq := tdiv_in_range x.toInt y.toInt (by omega)
    have h2 : (x.sdiv y).toInt = x.toInt.tdiv y.toInt := by
      rw [BitVec.toInt_sdiv]
      have := Int.natAbs_tdiv_le_natAbs x.toInt y.toInt
      exact Int.bmod_eq_of_le (by omega) (by omega)
    exact result_ok _ _ h2 (by have := Int.natAbs_tdiv_le_natAbs x.toInt y.toInt; omega)

/-- `%`: `sdiv x11, x9, x10; msub x0, x11, x10, x9`(`x0 = x9 - x11 * x10`) -/
theorem mod_core (x y : W) (hx : x ≠ NICHE) :
    (if y = 0 then NICHE else x - x.sdiv y * y) =
      encode (if y.toInt = 0 then none else clamp (x.toInt - x.toInt.tdiv y.toInt * y.toInt)) := by
  have hb := toInt_bounds x
  have hxn := (ne_niche_iff x).1 hx
  by_cases h : y = 0
  · subst h; simp [encode]
  · have hy : y.toInt ≠ 0 := fun e => h (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
    simp only [h, ite_false, hy]
    have hq : (x.sdiv y).toInt = x.toInt.tdiv y.toInt := by
      rw [BitVec.toInt_sdiv]
      have := Int.natAbs_tdiv_le_natAbs x.toInt y.toInt
      exact Int.bmod_eq_of_le (by omega) (by omega)
    -- |q| * |b| ≤ |a|
    have hqb : (x.toInt.tdiv y.toInt * y.toInt).natAbs ≤ x.toInt.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_tdiv]
      exact Nat.div_mul_le_self _ _
    have hprod : (x.sdiv y * y).toInt = x.toInt.tdiv y.toInt * y.toInt := by
      rw [BitVec.toInt_mul, hq]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have htm : x.toInt - x.toInt.tdiv y.toInt * y.toInt = x.toInt.tmod y.toInt := by
      rw [Int.tmod_def]; rw [Int.mul_comm y.toInt]
    have hab : (x.toInt.tmod y.toInt).natAbs ≤ x.toInt.natAbs := by
      rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
    have hv : (x - x.sdiv y * y).toInt = x.toInt - x.toInt.tdiv y.toInt * y.toInt := by
      rw [BitVec.toInt_sub, hprod, htm]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    exact result_ok _ _ hv (by rw [htm]; omega)

/-! ## 機械(AArch64 の部分集合) -/

inductive Cond | ne | eq | vs | lt | ge | gt | le
  deriving DecidableEq

inductive I
  | movz (d : Nat)                     -- movz xd, #0x8000, lsl #48(`!_` の印)
  | mov (d s : Nat)
  | cmpR (a b : Nat)
  | cmpI (a n : Nat)                   -- cmp xa, #n
  | cmpAsr (a b sh : Nat)              -- cmp xa, xb, asr #sh
  | adds (d a b : Nat)
  | subs (d a b : Nat)
  | mul (d a b : Nat)
  | smulh (d a b : Nat)
  | sdiv (d a b : Nat)
  | msub (d a b c : Nat)               -- xd = xc - xa * xb
  | csel (d a b : Nat) (c : Cond)      -- xd = c ? xa : xb
  | bc (c : Cond) (t : Nat)            -- 相対(今の命令から t 先。前向きだけ)
  | b (t : Nat)
  | movi (d : Nat) (n : Int)           -- mov xd, #n(リテラル)
  | str (a k : Nat)                    -- str xa, [x29, #16+8k]
  | ldr (d k : Nat)                    -- ldr xd, [x29, #16+8k]
  | neg (d a : Nat)                    -- neg xd, xa(= 0 - xa。旗は変えない)
  | ccmpVc (a : Nat)                   -- ccmp xzr, xa, #1, vc(V が立っていなければ 0 - xa の旗、立っていれば NZCV = 0001)
  | ccmpEq (a : Nat)                   -- ccmp xzr, xa, #1, eq(Z が立っていれば 0 - xa の旗、立っていなければ NZCV = 0001)
  | bvsC                               -- `b.vs 冷`。冷 = 関数の後ろの `adrp x12, _sign_iovf; mov x13, #1; str x13, [..]; movz x0, #0x8000, lsl #48; b 戻り`、
                                       -- 戻り = この命令の 2 つ先。冷たい道を通り抜けた後の状態に 1 歩で移る形(後ろに置いた実の配置と同じに動くことは SirZTOut.lean)
  | adrpI                              -- adrp x12, _sign_iovf(冷たい道の中だけ)
  | strF                               -- str x13, [x12, :lo12:_sign_iovf](冷たい道の中だけ。印は x13 が 0 でなければ立つ)
  | minG                               -- 冷たい道の頭の、Int の最小値の見張り(sign_asm.min_guard_cold の 2〜6 命令。2026-12-24)。
                                       -- 旗を変えず x12・x13 だけを書き、最小値に着いていれば罠 7 で止まる。止まった実行は終わらないので、
                                       -- 終わった実行だけを見る証明では、x12・x13 を何かの値にして次へ進む命令(部分正当性)

structure St where
  r : Nat → W
  m : Nat → W                          -- フレームの枠(x29 からの位置 k)
  z : Bool
  n : Bool
  v : Bool
  pc : Nat
  lr : Nat                             -- x30(戻り先)
  stk : List ((Nat → W) × Nat)         -- 積んだフレーム(呼ぶ側の枠と x30)
  iovf : Bool := false                 -- 溢れた印 `_sign_iovf`(V11 の information を終わりに出すため。値の意味には関わらない)
  out : Nat → W := fun _ => 0          -- 呼ぶ側の出力引数領域 `[sp, #8j]`(9 語目以降の実引数。呼び先からは `[x29, #frame+8j]`)

def St.set (s : St) (d : Nat) (x : W) : St := { s with r := fun i => if i = d then x else s.r i }

def Cond.holds (c : Cond) (s : St) : Bool :=
  match c with
  | .ne => !s.z
  | .eq => s.z
  | .vs => s.v
  | .lt => s.n != s.v
  | .ge => s.n == s.v
  | .gt => !s.z && (s.n == s.v)
  | .le => s.z || (s.n != s.v)

/-- `_sign_iovf` の番地(リンクで決まる。値の意味には関わらない) -/
opaque IOVF : W

/-- 最小値の見張り `minG` が x12・x13 に残す値(実の値は読んだレジスタで決まるが、すぐ後の冷たい道が置き直すので、模型では決まった値にする) -/
opaque MG12 : W
opaque MG13 : W

/-- 即値(simp が具体的な 64 ビットの値を展開しないよう、別の名前にしておく) -/
@[irreducible] def immW (n : Nat) : W := BitVec.ofNat 64 n

theorem immW_zero : immW 0 = (0 : W) := by unfold immW; rfl

/-- 比べの V 旗。分岐が見るのは Z だけなので、simp が具体的な値で展開しないよう、別の名前にしておく -/
@[irreducible] def cmpV (a b : W) : Bool := a.ssubOverflow b

/-- 減算の旗(cmp・subs): Z は差が 0、V は符号つきの溢れ -/
def St.flagsSub (s : St) (a b : W) : St := { s with z := decide (a = b), n := (a - b).msb, v := cmpV a b }

def step (i : I) (s : St) : St :=
  let s' := { s with pc := s.pc + 1 }
  match i with
  | .movz d => s'.set d NICHE
  | .mov d a => s'.set d (s.r a)
  | .cmpR a b => s'.flagsSub (s.r a) (s.r b)
  | .cmpI a n => s'.flagsSub (s.r a) (immW n)
  | .cmpAsr a b sh => s'.flagsSub (s.r a) ((s.r b).sshiftRight sh)
  | .adds d a b => { (s'.set d (s.r a + s.r b)) with z := decide (s.r a + s.r b = 0), n := (s.r a + s.r b).msb, v := (s.r a).saddOverflow (s.r b) }
  | .subs d a b => { (s'.set d (s.r a - s.r b)) with z := decide (s.r a - s.r b = 0), n := (s.r a - s.r b).msb, v := (s.r a).ssubOverflow (s.r b) }
  | .mul d a b => s'.set d (s.r a * s.r b)
  | .smulh d a b => s'.set d (smulh (s.r a) (s.r b))
  | .sdiv d a b => s'.set d (sdivW (s.r a) (s.r b))
  | .msub d a b c => s'.set d (s.r c - s.r a * s.r b)
  | .csel d a b c => s'.set d (if c.holds s then s.r a else s.r b)
  | .bc c t => if c.holds s then { s with pc := s.pc + t } else s'
  | .b t => { s with pc := s.pc + t }
  | .movi d n => s'.set d (BitVec.ofInt 64 n)
  | .str a k => { s' with m := fun i => if i = k then s.r a else s.m i }
  | .ldr d k => s'.set d (s.m k)
  | .neg d a => s'.set d (0 - s.r a)
  | .ccmpVc a => if s.v then { s' with z := false, n := false, v := true } else s'.flagsSub 0 (s.r a)
  | .ccmpEq a => if s.z then s'.flagsSub 0 (s.r a) else { s' with z := false, n := false, v := true }
  | .bvsC => if s.v then { ((s.set 12 IOVF).set 13 (BitVec.ofInt 64 1)).set 0 NICHE with iovf := true, pc := s.pc + 2 } else s'
  | .adrpI => s'.set 12 IOVF
  | .strF => { s' with iovf := s.r 13 != 0 }
  | .minG => (s'.set 12 MG12).set 13 MG13

/-- 燃料つきの実行。`pc` が終わりに着いたら止まる -/
def run (p : Array I) : Nat → St → St
  | 0, s => s
  | n + 1, s => if h : s.pc < p.size then run p n (step p[s.pc] s) else s

def init (x y : W) : St := { r := fun i => if i = 9 then x else if i = 10 then y else 0, m := fun _ => 0, z := false, n := false, v := false, pc := 0, lr := 0, stk := [] }

/-- 符号つきの `<` は、`cmp` の旗の N と V が違うこと -/
theorem flag_lt (a b : BitVec 64) : ((a - b).msb != a.ssubOverflow b) = decide (a.toInt < b.toInt) := by
  have h1 := BitVec.le_toInt a
  have h2 := BitVec.toInt_lt (x := a)
  have h3 := BitVec.le_toInt b
  have h4 := BitVec.toInt_lt (x := b)
  simp only [BitVec.msb_eq_toInt, BitVec.toInt_sub, BitVec.ssubOverflow]
  simp at h1 h2 h3 h4
  generalize a.toInt = A at *
  generalize b.toInt = B at *
  have e0 : -9223372036854775808 ≤ A - B → A - B < 9223372036854775808 → (A - B).bmod 18446744073709551616 = A - B := fun h h' =>
    Int.bmod_eq_of_le (by omega) (by omega)
  have e1 : A - B ≥ 9223372036854775808 → (A - B).bmod 18446744073709551616 = A - B - 18446744073709551616 := by
    intro h; simp only [Int.bmod]; split <;> omega
  have e2 : A - B < -9223372036854775808 → (A - B).bmod 18446744073709551616 = A - B + 18446744073709551616 := by
    intro h; simp only [Int.bmod]; split <;> omega
  have p : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by decide
  have p2 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  simp only [p, p2]
  rw [← Bool.decide_or]
  by_cases c1 : A - B ≥ 9223372036854775808
  · rw [e1 c1]
    by_cases hR : A < B <;> by_cases hX : A - B - 18446744073709551616 < 0 <;> simp [hR, hX] <;> omega
  · by_cases c2 : A - B < -9223372036854775808
    · rw [e2 c2]
      by_cases hR : A < B <;> by_cases hX : A - B + 18446744073709551616 < 0 <;> simp [hR, hX] <;> omega
    · rw [e0 (by omega) (by omega)]
      by_cases hR : A < B <;> by_cases hX : A - B < 0 <;> simp [hR, hX] <;> omega


theorem hold_lt (s : St) (a b : W) : Cond.lt.holds (s.flagsSub a b) = decide (a.toInt < b.toInt) := by
  simp only [Cond.holds, St.flagsSub, cmpV]; exact flag_lt a b

theorem hold_ge (s : St) (a b : W) : Cond.ge.holds (s.flagsSub a b) = decide (b.toInt ≤ a.toInt) := by
  have h := flag_lt a b
  simp only [Cond.holds, St.flagsSub, cmpV]
  cases hm : (a - b).msb <;> cases ho : a.ssubOverflow b <;> simp [hm, ho] at h ⊢ <;> omega

theorem hold_gt (s : St) (a b : W) : Cond.gt.holds (s.flagsSub a b) = decide (b.toInt < a.toInt) := by
  have h := flag_lt a b
  have hab : (a = b) ↔ a.toInt = b.toInt := ⟨fun e => by rw [e], fun e => BitVec.eq_of_toInt_eq e⟩
  simp only [Cond.holds, St.flagsSub, cmpV]
  cases hm : (a - b).msb <;> cases ho : a.ssubOverflow b <;> by_cases he : a = b <;> simp [hm, ho, he] at h hab ⊢ <;> omega

theorem hold_le (s : St) (a b : W) : Cond.le.holds (s.flagsSub a b) = decide (a.toInt ≤ b.toInt) := by
  have h := flag_lt a b
  have hab : (a = b) ↔ a.toInt = b.toInt := ⟨fun e => by rw [e], fun e => BitVec.eq_of_toInt_eq e⟩
  simp only [Cond.holds, St.flagsSub, cmpV]
  cases hm : (a - b).msb <;> cases ho : a.ssubOverflow b <;> by_cases he : a = b <;> simp [hm, ho, he] at h hab ⊢ <;> omega

theorem hold_eq (s : St) (a b : W) : Cond.eq.holds (s.flagsSub a b) = decide (a.toInt = b.toInt) := by
  have hab : (a = b) ↔ a.toInt = b.toInt := ⟨fun e => by rw [e], fun e => BitVec.eq_of_toInt_eq e⟩
  simp only [Cond.holds, St.flagsSub]
  by_cases he : a = b <;> simp [he] at hab ⊢ <;> omega

theorem hold_ne (s : St) (a b : W) : Cond.ne.holds (s.flagsSub a b) = decide (a.toInt ≠ b.toInt) := by
  have hab : (a = b) ↔ a.toInt = b.toInt := ⟨fun e => by rw [e], fun e => BitVec.eq_of_toInt_eq e⟩
  simp only [Cond.holds, St.flagsSub]
  by_cases he : a = b <;> simp [he] at hab ⊢ <;> omega

-- BEGIN GENERATED
def tpl_add : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 9),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 5),
  (I.adds 9 9 10),
  (I.ccmpVc 9),
  (I.bvsC),
  (I.mov 0 9)]

def tpl_sub : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 9),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 5),
  (I.subs 9 9 10),
  (I.ccmpVc 9),
  (I.bvsC),
  (I.mov 0 9)]

def tpl_mul : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 11),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 7),
  (I.mul 11 9 10),
  (I.smulh 12 9 10),
  (I.cmpAsr 12 11 63),
  (I.ccmpEq 11),
  (I.bvsC),
  (I.mov 0 11)]

def tpl_div : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 10),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 6),
  (I.cmpI 10 0),
  (I.bc Cond.ne 3),
  (I.movz 0),
  (I.b 2),
  (I.sdiv 0 9 10)]

def tpl_mod : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 11),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 7),
  (I.cmpI 10 0),
  (I.bc Cond.ne 3),
  (I.movz 0),
  (I.b 3),
  (I.sdiv 11 9 10),
  (I.msub 0 11 10 9)]

def tplN_add : Array I := #[
  (I.adds 9 9 10),
  (I.ccmpVc 9),
  (I.bvsC),
  (I.mov 0 9)]

def tplN_sub : Array I := #[
  (I.subs 9 9 10),
  (I.ccmpVc 9),
  (I.bvsC),
  (I.mov 0 9)]

def tplN_mul : Array I := #[
  (I.mul 11 9 10),
  (I.smulh 12 9 10),
  (I.cmpAsr 12 11 63),
  (I.ccmpEq 11),
  (I.bvsC),
  (I.mov 0 11)]

def tplN_div : Array I := #[
  (I.cmpI 10 0),
  (I.bc Cond.ne 3),
  (I.movz 0),
  (I.b 2),
  (I.sdiv 0 9 10)]

def tplN_mod : Array I := #[
  (I.cmpI 10 0),
  (I.bc Cond.ne 3),
  (I.movz 0),
  (I.b 3),
  (I.sdiv 11 9 10),
  (I.msub 0 11 10 9)]

def tplL_add : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 5),
  (I.adds 9 9 10),
  (I.ccmpVc 9),
  (I.bvsC),
  (I.mov 0 9)]

def tplL_sub : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 5),
  (I.subs 9 9 10),
  (I.ccmpVc 9),
  (I.bvsC),
  (I.mov 0 9)]

def tplL_mul : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 7),
  (I.mul 11 9 10),
  (I.smulh 12 9 10),
  (I.cmpAsr 12 11 63),
  (I.ccmpEq 11),
  (I.bvsC),
  (I.mov 0 11)]

def tplL_div : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 6),
  (I.cmpI 10 0),
  (I.bc Cond.ne 3),
  (I.movz 0),
  (I.b 2),
  (I.sdiv 0 9 10)]

def tplL_mod : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 7),
  (I.cmpI 10 0),
  (I.bc Cond.ne 3),
  (I.movz 0),
  (I.b 3),
  (I.sdiv 11 9 10),
  (I.msub 0 11 10 9)]

def tplR_add : Array I := #[
  (I.movz 13),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 5),
  (I.adds 9 9 10),
  (I.ccmpVc 9),
  (I.bvsC),
  (I.mov 0 9)]

def tplR_sub : Array I := #[
  (I.movz 13),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 5),
  (I.subs 9 9 10),
  (I.ccmpVc 9),
  (I.bvsC),
  (I.mov 0 9)]

def tplR_mul : Array I := #[
  (I.movz 13),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 7),
  (I.mul 11 9 10),
  (I.smulh 12 9 10),
  (I.cmpAsr 12 11 63),
  (I.ccmpEq 11),
  (I.bvsC),
  (I.mov 0 11)]

def tplR_div : Array I := #[
  (I.movz 13),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 6),
  (I.cmpI 10 0),
  (I.bc Cond.ne 3),
  (I.movz 0),
  (I.b 2),
  (I.sdiv 0 9 10)]

def tplR_mod : Array I := #[
  (I.movz 13),
  (I.cmpR 10 13),
  (I.bc Cond.ne 3),
  (I.mov 0 9),
  (I.b 7),
  (I.cmpI 10 0),
  (I.bc Cond.ne 3),
  (I.movz 0),
  (I.b 3),
  (I.sdiv 11 9 10),
  (I.msub 0 11 10 9)]

def tplZN_div : Array I := #[
  (I.sdiv 0 9 10)]

def tplZN_mod : Array I := #[
  (I.sdiv 11 9 10),
  (I.msub 0 11 10 9)]

def tplZL_div : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 2),
  (I.sdiv 0 9 10)]

def tplZL_mod : Array I := #[
  (I.movz 13),
  (I.cmpR 9 13),
  (I.bc Cond.ne 3),
  (I.mov 0 10),
  (I.b 3),
  (I.sdiv 11 9 10),
  (I.msub 0 11 10 9)]

-- END GENERATED

theorem decode_ne (x : W) (h : x ≠ NICHE) : decode x = some x.toInt := by simp [decode, h]

theorem encode_decode (y : W) : encode (decode y) = y := by
  by_cases h : y = NICHE
  · subst h; simp [decode, encode]
  · simp only [decode, h, ite_false, encode]
    apply BitVec.eq_of_toInt_eq
    rw [toInt_ofInt' _ (toInt_bounds y)]

theorem arith_none_left (o : AOp) (d : Option Int) : arith o none d = d := by cases d <;> rfl
theorem arith_none_right (o : AOp) (d : Option Int) : arith o d none = d := by cases d <;> rfl


/-! ### 溢れの道(`ccmp` と冷たい道 `ovf`)の核 -/

/-- `ccmp xzr, xa, …` の V: `0 - a` が溢れるのは `a` が `INT64_MIN`(`!_` の印)の時だけ -/
theorem cmpV_zero (a : W) : cmpV 0#64 a = decide (a = NICHE) := by
  unfold cmpV NICHE
  by_cases h : a = BitVec.intMin 64
  · subst h; decide
  · simp only [h, decide_false]
    simp only [BitVec.ssubOverflow]
    have hb := toInt_bounds a
    have : a.toInt ≠ -(2 ^ 63) := by
      intro e; apply h; apply BitVec.eq_of_toInt_eq; rw [e]; exact toInt_niche.symm
    simp; omega

theorem ite_niche (c : Bool) (v : W) : (if c = true then NICHE else (if v = NICHE then NICHE else v)) = (if c = true then NICHE else v) := by
  by_cases h : c = true <;> by_cases h2 : v = NICHE <;> simp [h, h2]

theorem tpl_add_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    (run tpl_add 30 s).r 0 = encode (arith .add (decode x) (decode y)) ∧ (run tpl_add 30 s).pc = tpl_add.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tpl_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · by_cases hy : y = NICHE
    · subst hy
      have : decode NICHE = none := by simp [decode]
      simp [run, tpl_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
    · have hdx := decode_ne x hx
      have hdy := decode_ne y hy
      rw [hdx, hdy]; simp only [arith, arithInt]; rw [← add_core]
      by_cases hov : BitVec.saddOverflow x y = true
      · simp [run, tpl_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov]
      · by_cases h2 : x + y = NICHE
        · simp [run, tpl_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]
        · simp [run, tpl_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]


theorem tpl_sub_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    (run tpl_sub 30 s).r 0 = encode (arith .sub (decode x) (decode y)) ∧ (run tpl_sub 30 s).pc = tpl_sub.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tpl_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · by_cases hy : y = NICHE
    · subst hy
      have : decode NICHE = none := by simp [decode]
      simp [run, tpl_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
    · have hdx := decode_ne x hx
      have hdy := decode_ne y hy
      rw [hdx, hdy]; simp only [arith, arithInt]; rw [← sub_core]
      by_cases hov : BitVec.ssubOverflow x y = true
      · simp [run, tpl_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov]
      · by_cases h2 : x - y = NICHE
        · simp [run, tpl_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]
        · simp [run, tpl_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]

theorem tpl_mul_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    (run tpl_mul 30 s).r 0 = encode (arith .mul (decode x) (decode y)) ∧ (run tpl_mul 30 s).pc = tpl_mul.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tpl_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · by_cases hy : y = NICHE
    · subst hy
      have : decode NICHE = none := by simp [decode]
      simp [run, tpl_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
    · have hdx := decode_ne x hx
      have hdy := decode_ne y hy
      rw [hdx, hdy]; simp only [arith, arithInt]; rw [← mul_core]
      by_cases hz : smulh x y = (x * y).sshiftRight 63
      · by_cases h2 : x * y = NICHE
        · simp [run, tpl_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz, cmpV_zero, h2]
        · simp [run, tpl_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz, cmpV_zero, h2]
      · simp [run, tpl_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz]

theorem tpl_div_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    (run tpl_div 30 s).r 0 = encode (arith .div (decode x) (decode y)) ∧ (run tpl_div 30 s).pc = tpl_div.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tpl_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · by_cases hy : y = NICHE
    · subst hy
      have : decode NICHE = none := by simp [decode]
      simp [run, tpl_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
    · have hdx := decode_ne x hx
      have hdy := decode_ne y hy
      by_cases hy0 : y = 0
      · have hz : decide (y = immW 0) = true := by rw [immW_zero]; exact decide_eq_true hy0
        have h0 : (0 : W).toInt = 0 := by decide
        have hyt : y.toInt = 0 := by rw [hy0]; exact h0
        have hdy0 : decode y = some 0 := by rw [hdy, hyt]
        simp [run, tpl_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hz]
        rw [hdx, hdy0]; simp [arith, arithInt, encode]
      · have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
        have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
        simp [run, tpl_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
        have h := div_core x y hx
        simp only [hy0, hyz, ite_false, if_false] at h
        exact h

theorem tpl_mod_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    (run tpl_mod 30 s).r 0 = encode (arith .mod (decode x) (decode y)) ∧ (run tpl_mod 30 s).pc = tpl_mod.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tpl_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · by_cases hy : y = NICHE
    · subst hy
      have : decode NICHE = none := by simp [decode]
      simp [run, tpl_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
    · have hdx := decode_ne x hx
      have hdy := decode_ne y hy
      by_cases hy0 : y = 0
      · have hz : decide (y = immW 0) = true := by rw [immW_zero]; exact decide_eq_true hy0
        have h0 : (0 : W).toInt = 0 := by decide
        have hyt : y.toInt = 0 := by rw [hy0]; exact h0
        have hdy0 : decode y = some 0 := by rw [hdy, hyt]
        simp [run, tpl_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hz]
        rw [hdx, hdy0]; simp [arith, arithInt, encode]
      · have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
        have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
        simp [run, tpl_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
        have h := mod_core x y hx
        simp only [hy0, hyz, ite_false, if_false] at h
        exact h

/-- 5 つの演算の命令列 -/
def tpl : AOp → Array I
  | .add => tpl_add | .sub => tpl_sub | .mul => tpl_mul | .div => tpl_div | .mod => tpl_mod

/-- 段階 (c)(整数の核): `sign_asm.py` の `bin_tail` の命令列は、`x9`・`x10` が 64 ビットのどんな語でも(`!_` の印を含めて)、
    最後に `x0` に `arith o (decode x9) (decode x10)` の表し方を置き、終わりまで走る。 -/
theorem tpl_ok (o : AOp) (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    (run (tpl o) 30 s).r 0 = encode (arith o (decode x) (decode y)) ∧ (run (tpl o) 30 s).pc = (tpl o).size := by
  cases o
  · exact tpl_add_ok s hs x y h9 h10
  · exact tpl_sub_ok s hs x y h9 h10
  · exact tpl_mul_ok s hs x y h9 h10
  · exact tpl_div_ok s hs x y h9 h10
  · exact tpl_mod_ok s hs x y h9 h10

/-! ### `!_` にならないと分かっている所の短い形(N: 両方、L: 左だけ `!_` になりうる、R: 右だけ) -/

theorem tplN_add_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) (hy : y ≠ NICHE) :
    (run tplN_add 30 s).r 0 = encode (arith .add (decode x) (decode y)) ∧ (run tplN_add 30 s).pc = tplN_add.size := by
  have hdx := decode_ne x hx
  have hdy := decode_ne y hy
  rw [hdx, hdy]; simp only [arith, arithInt]; rw [← add_core]
  by_cases hov : BitVec.saddOverflow x y = true
  · simp [run, tplN_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov]
  · by_cases h2 : x + y = NICHE
    · simp [run, tplN_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]
    · simp [run, tplN_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]

theorem tplN_sub_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) (hy : y ≠ NICHE) :
    (run tplN_sub 30 s).r 0 = encode (arith .sub (decode x) (decode y)) ∧ (run tplN_sub 30 s).pc = tplN_sub.size := by
  have hdx := decode_ne x hx
  have hdy := decode_ne y hy
  rw [hdx, hdy]; simp only [arith, arithInt]; rw [← sub_core]
  by_cases hov : BitVec.ssubOverflow x y = true
  · simp [run, tplN_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov]
  · by_cases h2 : x - y = NICHE
    · simp [run, tplN_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]
    · simp [run, tplN_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]

theorem tplN_mul_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) (hy : y ≠ NICHE) :
    (run tplN_mul 30 s).r 0 = encode (arith .mul (decode x) (decode y)) ∧ (run tplN_mul 30 s).pc = tplN_mul.size := by
  have hdx := decode_ne x hx
  have hdy := decode_ne y hy
  rw [hdx, hdy]; simp only [arith, arithInt]; rw [← mul_core]
  by_cases hz : smulh x y = (x * y).sshiftRight 63
  · by_cases h2 : x * y = NICHE
    · simp [run, tplN_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz, cmpV_zero, h2]
    · simp [run, tplN_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz, cmpV_zero, h2]
  · simp [run, tplN_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz]

theorem tplN_div_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) (hy : y ≠ NICHE) :
    (run tplN_div 30 s).r 0 = encode (arith .div (decode x) (decode y)) ∧ (run tplN_div 30 s).pc = tplN_div.size := by
  have hdx := decode_ne x hx
  have hdy := decode_ne y hy
  by_cases hy0 : y = 0
  · have hz : decide (y = immW 0) = true := by rw [immW_zero]; exact decide_eq_true hy0
    have h0 : (0 : W).toInt = 0 := by decide
    have hyt : y.toInt = 0 := by rw [hy0]; exact h0
    have hdy0 : decode y = some 0 := by rw [hdy, hyt]
    simp [run, tplN_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hz]
    rw [hdx, hdy0]; simp [arith, arithInt, encode]
  · have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
    have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
    simp [run, tplN_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
    have h := div_core x y hx
    simp only [hy0, hyz, ite_false, if_false] at h
    exact h

theorem tplN_mod_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) (hy : y ≠ NICHE) :
    (run tplN_mod 30 s).r 0 = encode (arith .mod (decode x) (decode y)) ∧ (run tplN_mod 30 s).pc = tplN_mod.size := by
  have hdx := decode_ne x hx
  have hdy := decode_ne y hy
  by_cases hy0 : y = 0
  · have hz : decide (y = immW 0) = true := by rw [immW_zero]; exact decide_eq_true hy0
    have h0 : (0 : W).toInt = 0 := by decide
    have hyt : y.toInt = 0 := by rw [hy0]; exact h0
    have hdy0 : decode y = some 0 := by rw [hdy, hyt]
    simp [run, tplN_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hz]
    rw [hdx, hdy0]; simp [arith, arithInt, encode]
  · have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
    have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
    simp [run, tplN_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
    have h := mod_core x y hx
    simp only [hy0, hyz, ite_false, if_false] at h
    exact h

theorem tplL_add_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) :
    (run tplL_add 30 s).r 0 = encode (arith .add (decode x) (decode y)) ∧ (run tplL_add 30 s).pc = tplL_add.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tplL_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    rw [hdx, hdy]; simp only [arith, arithInt]; rw [← add_core]
    by_cases hov : BitVec.saddOverflow x y = true
    · simp [run, tplL_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov]
    · by_cases h2 : x + y = NICHE
      · simp [run, tplL_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]
      · simp [run, tplL_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]

theorem tplL_sub_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) :
    (run tplL_sub 30 s).r 0 = encode (arith .sub (decode x) (decode y)) ∧ (run tplL_sub 30 s).pc = tplL_sub.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tplL_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    rw [hdx, hdy]; simp only [arith, arithInt]; rw [← sub_core]
    by_cases hov : BitVec.ssubOverflow x y = true
    · simp [run, tplL_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov]
    · by_cases h2 : x - y = NICHE
      · simp [run, tplL_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]
      · simp [run, tplL_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]

theorem tplL_mul_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) :
    (run tplL_mul 30 s).r 0 = encode (arith .mul (decode x) (decode y)) ∧ (run tplL_mul 30 s).pc = tplL_mul.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tplL_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    rw [hdx, hdy]; simp only [arith, arithInt]; rw [← mul_core]
    by_cases hz : smulh x y = (x * y).sshiftRight 63
    · by_cases h2 : x * y = NICHE
      · simp [run, tplL_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz, cmpV_zero, h2]
      · simp [run, tplL_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz, cmpV_zero, h2]
    · simp [run, tplL_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz]

theorem tplL_div_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) :
    (run tplL_div 30 s).r 0 = encode (arith .div (decode x) (decode y)) ∧ (run tplL_div 30 s).pc = tplL_div.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tplL_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    by_cases hy0 : y = 0
    · have hz : decide (y = immW 0) = true := by rw [immW_zero]; exact decide_eq_true hy0
      have h0 : (0 : W).toInt = 0 := by decide
      have hyt : y.toInt = 0 := by rw [hy0]; exact h0
      have hdy0 : decode y = some 0 := by rw [hdy, hyt]
      simp [run, tplL_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hz]
      rw [hdx, hdy0]; simp [arith, arithInt, encode]
    · have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
      have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
      simp [run, tplL_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
      have h := div_core x y hx
      simp only [hy0, hyz, ite_false, if_false] at h
      exact h

theorem tplL_mod_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) :
    (run tplL_mod 30 s).r 0 = encode (arith .mod (decode x) (decode y)) ∧ (run tplL_mod 30 s).pc = tplL_mod.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tplL_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    by_cases hy0 : y = 0
    · have hz : decide (y = immW 0) = true := by rw [immW_zero]; exact decide_eq_true hy0
      have h0 : (0 : W).toInt = 0 := by decide
      have hyt : y.toInt = 0 := by rw [hy0]; exact h0
      have hdy0 : decode y = some 0 := by rw [hdy, hyt]
      simp [run, tplL_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hz]
      rw [hdx, hdy0]; simp [arith, arithInt, encode]
    · have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
      have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
      simp [run, tplL_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
      have h := mod_core x y hx
      simp only [hy0, hyz, ite_false, if_false] at h
      exact h

theorem tplR_add_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) :
    (run tplR_add 30 s).r 0 = encode (arith .add (decode x) (decode y)) ∧ (run tplR_add 30 s).pc = tplR_add.size := by
  by_cases hy : y = NICHE
  · subst hy
    have : decode NICHE = none := by simp [decode]
    simp [run, tplR_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    rw [hdx, hdy]; simp only [arith, arithInt]; rw [← add_core]
    by_cases hov : BitVec.saddOverflow x y = true
    · simp [run, tplR_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov]
    · by_cases h2 : x + y = NICHE
      · simp [run, tplR_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]
      · simp [run, tplR_add, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]

theorem tplR_sub_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) :
    (run tplR_sub 30 s).r 0 = encode (arith .sub (decode x) (decode y)) ∧ (run tplR_sub 30 s).pc = tplR_sub.size := by
  by_cases hy : y = NICHE
  · subst hy
    have : decode NICHE = none := by simp [decode]
    simp [run, tplR_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    rw [hdx, hdy]; simp only [arith, arithInt]; rw [← sub_core]
    by_cases hov : BitVec.ssubOverflow x y = true
    · simp [run, tplR_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov]
    · by_cases h2 : x - y = NICHE
      · simp [run, tplR_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]
      · simp [run, tplR_sub, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hov, cmpV_zero, h2]

theorem tplR_mul_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) :
    (run tplR_mul 30 s).r 0 = encode (arith .mul (decode x) (decode y)) ∧ (run tplR_mul 30 s).pc = tplR_mul.size := by
  by_cases hy : y = NICHE
  · subst hy
    have : decode NICHE = none := by simp [decode]
    simp [run, tplR_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    rw [hdx, hdy]; simp only [arith, arithInt]; rw [← mul_core]
    by_cases hz : smulh x y = (x * y).sshiftRight 63
    · by_cases h2 : x * y = NICHE
      · simp [run, tplR_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz, cmpV_zero, h2]
      · simp [run, tplR_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz, cmpV_zero, h2]
    · simp [run, tplR_mul, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, hz]

theorem tplR_div_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) :
    (run tplR_div 30 s).r 0 = encode (arith .div (decode x) (decode y)) ∧ (run tplR_div 30 s).pc = tplR_div.size := by
  by_cases hy : y = NICHE
  · subst hy
    have : decode NICHE = none := by simp [decode]
    simp [run, tplR_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    by_cases hy0 : y = 0
    · have hz : decide (y = immW 0) = true := by rw [immW_zero]; exact decide_eq_true hy0
      have h0 : (0 : W).toInt = 0 := by decide
      have hyt : y.toInt = 0 := by rw [hy0]; exact h0
      have hdy0 : decode y = some 0 := by rw [hdy, hyt]
      simp [run, tplR_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hz]
      rw [hdx, hdy0]; simp [arith, arithInt, encode]
    · have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
      have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
      simp [run, tplR_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
      have h := div_core x y hx
      simp only [hy0, hyz, ite_false, if_false] at h
      exact h

theorem tplR_mod_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) :
    (run tplR_mod 30 s).r 0 = encode (arith .mod (decode x) (decode y)) ∧ (run tplR_mod 30 s).pc = tplR_mod.size := by
  by_cases hy : y = NICHE
  · subst hy
    have : decode NICHE = none := by simp [decode]
    simp [run, tplR_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_right, encode_decode, hx]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    by_cases hy0 : y = 0
    · have hz : decide (y = immW 0) = true := by rw [immW_zero]; exact decide_eq_true hy0
      have h0 : (0 : W).toInt = 0 := by decide
      have hyt : y.toInt = 0 := by rw [hy0]; exact h0
      have hdy0 : decode y = some 0 := by rw [hdy, hyt]
      simp [run, tplR_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hz]
      rw [hdx, hdy0]; simp [arith, arithInt, encode]
    · have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
      have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
      simp [run, tplR_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
      have h := mod_core x y hx
      simp only [hy0, hyz, ite_false, if_false] at h
      exact h


/-! ### 右が 0 でない字面: 0 割りの検査を省いた形 -/

theorem tplZN_div_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) (hy0 : y ≠ 0) (hx : x ≠ NICHE) :
    (run tplZN_div 30 s).r 0 = encode (arith .div (decode x) (decode y)) ∧ (run tplZN_div 30 s).pc = tplZN_div.size := by
  have hdx := decode_ne x hx
  have hdy := decode_ne y hy
  have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
  have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
  simp [run, tplZN_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
  have h := div_core x y hx
  simp only [hy0, hyz, ite_false, if_false] at h
  exact h

theorem tplZN_mod_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) (hy0 : y ≠ 0) (hx : x ≠ NICHE) :
    (run tplZN_mod 30 s).r 0 = encode (arith .mod (decode x) (decode y)) ∧ (run tplZN_mod 30 s).pc = tplZN_mod.size := by
  have hdx := decode_ne x hx
  have hdy := decode_ne y hy
  have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
  have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
  simp [run, tplZN_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
  have h := mod_core x y hx
  simp only [hy0, hyz, ite_false, if_false] at h
  exact h

theorem tplZL_div_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) (hy0 : y ≠ 0) :
    (run tplZL_div 30 s).r 0 = encode (arith .div (decode x) (decode y)) ∧ (run tplZL_div 30 s).pc = tplZL_div.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tplZL_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
    have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
    simp [run, tplZL_div, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
    have h := div_core x y hx
    simp only [hy0, hyz, ite_false, if_false] at h
    exact h

theorem tplZL_mod_ok (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hy : y ≠ NICHE) (hy0 : y ≠ 0) :
    (run tplZL_mod 30 s).r 0 = encode (arith .mod (decode x) (decode y)) ∧ (run tplZL_mod 30 s).pc = tplZL_mod.size := by
  by_cases hx : x = NICHE
  · subst hx
    have : decode NICHE = none := by simp [decode]
    simp [run, tplZL_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, this, arith_none_left, encode_decode]
  · have hdx := decode_ne x hx
    have hdy := decode_ne y hy
    have hz : decide (y = immW 0) = false := by rw [immW_zero]; exact decide_eq_false hy0
    have hyz : y.toInt ≠ 0 := fun e => hy0 (by apply BitVec.eq_of_toInt_eq; rw [e]; simp)
    simp [run, tplZL_mod, step, St.set, St.flagsSub, hs, h9, h10, Cond.holds, hx, hy, hdx, hdy, arith, arithInt, hz, hyz]
    have h := mod_core x y hx
    simp only [hy0, hyz, ite_false, if_false] at h
    exact h


/-! ### 命令列をつなげる -/

/-- 1 歩ずつ進んだ道(`pc` が列の中にある間だけ進める) -/
inductive Steps (p : Array I) : St → St → Prop
  | refl (s) : Steps p s s
  | step (s s2) (h : s.pc < p.size) : Steps p (step p[s.pc] s) s2 → Steps p s s2

theorem run_steps (p : Array I) : ∀ (n : Nat) (s : St), Steps p s (run p n s)
  | 0, s => Steps.refl s
  | n + 1, s => by
      by_cases h : s.pc < p.size
      · have : run p (n + 1) s = run p n (step p[s.pc] s) := by simp [run, h]
        rw [this]; exact Steps.step s _ h (run_steps p n _)
      · have : run p (n + 1) s = s := by simp [run, h]
        rw [this]; exact Steps.refl s

theorem Steps.trans {p : Array I} {a b c : St} (h1 : Steps p a b) (h2 : Steps p b c) : Steps p a c := by
  induction h1 with
  | refl s => exact h2
  | step s s2 h _ ih => exact Steps.step s c h (ih h2)

/-- 前に別の列があっても、同じ命令を同じ位置で実行する -/
theorem Steps.left {p : Array I} (q : Array I) {a b : St} (h : Steps p a b) : Steps (p ++ q) a b := by
  induction h with
  | refl s => exact Steps.refl s
  | step s s2 h _ ih =>
      refine Steps.step s s2 (by simp; omega) ?_
      have : (p ++ q)[s.pc]'(by simp; omega) = p[s.pc] := Array.getElem_append_left h
      simpa [this] using ih

theorem holds_pc (c : Cond) (s : St) (x : Nat) : c.holds { s with pc := x } = c.holds s := by cases c <;> rfl

theorem step_shift (i : I) (s : St) (k : Nat) :
    step i { s with pc := s.pc + k } = { step i s with pc := (step i s).pc + k } := by
  cases i <;> simp only [step, St.set, St.flagsSub, holds_pc] <;> (try split) <;> (try simp) <;> (try omega)

/-- 後ろに置いた列は、`pc` を長さぶんずらして実行する -/
theorem Steps.shift (p : Array I) {q : Array I} {a b : St} (h : Steps q a b) :
    Steps (p ++ q) { a with pc := a.pc + p.size } { b with pc := b.pc + p.size } := by
  induction h with
  | refl s => exact Steps.refl _
  | step s s2 h _ ih =>
      refine Steps.step _ _ (by simp; omega) ?_
      have e : (p ++ q)[s.pc + p.size]'(by simp; omega) = q[s.pc] := by
        rw [Array.getElem_append_right (by omega)]; simp
      simp only [e]
      rw [step_shift]
      simpa using ih

/-- つなげる: `p` が終わりまで走り、その後 `q` が終わりまで走るなら、`p ++ q` が終わりまで走る -/
theorem Steps.append {p q : Array I} {a b c : St} (h1 : Steps p a b) (hb : b.pc = p.size)
    (h2 : Steps q { b with pc := 0 } c) :
    Steps (p ++ q) a { c with pc := c.pc + p.size } := by
  have h1' := h1.left q
  have h2' := h2.shift p
  simp only [Nat.zero_add] at h2'
  have : ({ b with pc := p.size } : St) = b := by cases b; simp at hb ⊢; exact hb.symm
  rw [this] at h2'
  exact h1'.trans h2'

/-! ### 式木から命令列へ(整数の `+ - * / %`、字面、変数) -/

inductive CmpOp | lt | le | gt | ge | eq
  deriving DecidableEq

def CmpOp.holds : CmpOp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)

/-- 比べ(実装 V6 の読み): 両方が値で成り立てば左の値、そうでなければ `!_` -/
def cmpSem (c : CmpOp) : Option Int → Option Int → Option Int
  | some a, some b => if c.holds a b then some a else none
  | _, _ => none

inductive E
  | lit (n : Int)
  | var (k : Nat)
  | op (o : AOp) (l r : E)
  | neg (e : E)
  | cmp (c : CmpOp) (l r : E)
  | call1 (f : Nat) (a : E)           -- 呼び(引数 1 個)。意味は `sem2`(関数表 Φ を取る)。`sem`(呼びの無い式の意味)では使わない(`E.lits` が偽)
  | call2 (f : Nat) (a b : E)         -- 呼び(引数 2 個)
  | anil                               -- 実引数の鎖の終わり(`callN` の中だけで使う)
  | acons (a rest : E)                 -- 実引数の鎖(`callN` の中だけで使う)
  | callN (f : Nat) (args : E)         -- 呼び(引数 n 個。`args` は `acons`/`anil` の鎖)

/-- 意味(`!_` を含む)。変数の値は環境 `ρ` -/
def sem (ρ : Nat → Option Int) : E → Option Int
  | .lit n => clamp n
  | .var k => ρ k
  | .op o l r => arith o (sem ρ l) (sem ρ r)
  | .neg e => (sem ρ e).map (fun a => -a)
  | .cmp c l r => cmpSem c (sem ρ l) (sem ρ r)
  | .call1 _ _ => none                 -- 呼びは `sem2` で。ここは使わない(`E.lits` が偽)
  | .call2 _ _ _ => none
  | .anil => none
  | .acons _ _ => none
  | .callN _ _ => none

def E.lits : E → Prop
  | .lit n => -M ≤ n ∧ n ≤ M
  | .var _ => True
  | .op _ l r => l.lits ∧ r.lits
  | .neg e => e.lits
  | .cmp _ l r => l.lits ∧ r.lits
  | .call1 _ _ => False
  | .call2 _ _ _ => False
  | .anil => False
  | .acons _ _ => False
  | .callN _ _ => False

def E.maxVar : E → Nat
  | .lit _ => 0
  | .var k => k + 1
  | .op _ l r => max l.maxVar r.maxVar
  | .neg e => e.maxVar
  | .cmp _ l r => max l.maxVar r.maxVar
  | .call1 _ a => a.maxVar
  | .call2 _ a b => max a.maxVar b.maxVar
  | .anil => 0
  | .acons a r => max a.maxVar r.maxVar
  | .callN _ a => a.maxVar

def InR (v : Option Int) : Prop := ∀ z, v = some z → -M ≤ z ∧ z ≤ M

theorem InR_clamp (z : Int) : InR (clamp z) := by
  intro w h; unfold clamp at h; split at h <;> simp_all

theorem InR_arithInt (o : AOp) (a b : Int) : InR (arithInt o a b) := by
  cases o <;> simp only [arithInt] <;> (try split) <;> first | exact InR_clamp _ | (intro z h; cases h)

theorem InR_arith (o : AOp) (a b : Option Int) (ha : InR a) (hb : InR b) : InR (arith o a b) := by
  cases a <;> cases b <;> simp only [arith]
  · intro z h; cases h
  · exact hb
  · exact ha
  · exact InR_arithInt o _ _

theorem InR_neg (v : Option Int) (h : InR v) : InR (v.map (fun a => -a)) := by
  cases v with
  | none => intro z hz; cases hz
  | some a =>
      intro z hz
      have := h a rfl
      simp only [Option.map_some, Option.some.injEq] at hz
      subst hz; unfold M at *; omega

theorem InR_cmp (c : CmpOp) (u v : Option Int) (hu : InR u) : InR (cmpSem c u v) := by
  cases u <;> cases v <;> simp only [cmpSem]
  · intro z h; cases h
  · intro z h; cases h
  · intro z h; cases h
  · split
    · exact hu
    · intro z h; cases h

theorem decode_encode (v : Option Int) (h : InR v) : decode (encode v) = v := by
  cases v with
  | none => simp [encode, decode]
  | some z =>
      obtain ⟨h1, h2⟩ := h z rfl
      have hb : -(2 ^ 63 : Int) ≤ z ∧ z < 2 ^ 63 := by unfold M at h1 h2; omega
      have e : (BitVec.ofInt 64 z).toInt = z := toInt_ofInt' z hb
      have hne : BitVec.ofInt 64 z ≠ NICHE := by
        rw [ne_niche_iff, e]; unfold M at h1; omega
      simp [encode, decode, hne, e]

def I.isStr : I → Bool
  | .str _ _ => true
  | _ => false

theorem step_m (i : I) (s : St) (h : i.isStr = false) : (step i s).m = s.m := by
  cases i <;> simp [I.isStr] at h <;> simp [step, St.set, St.flagsSub] <;> split <;> rfl

theorem Steps.m_eq {p : Array I} {a b : St} (hp : ∀ i ∈ p, i.isStr = false) (h : Steps p a b) : b.m = a.m := by
  induction h with
  | refl s => rfl
  | step s s2 h _ ih =>
      rw [ih, step_m _ _ (hp _ (Array.getElem_mem h))]

theorem tpl_nostr (o : AOp) : ∀ i ∈ tpl o, i.isStr = false := by
  cases o <;> decide

theorem single (i : I) (s : St) (hs : s.pc = 0) : Steps #[i] s (step i s) :=
  Steps.step s _ (by simp [hs]) (by
    have : (#[i] : Array I)[s.pc]'(by simp [hs]) = i := by simp [hs]
    simp only [this]; exact Steps.refl _)

/-- `append` の結果の状態を、`pc` が `(p ++ q).size` の形で言う -/
theorem Steps.append' {p q : Array I} {a b c : St} (h1 : Steps p a b) (hb : b.pc = p.size)
    (h2 : Steps q { b with pc := 0 } c) (hc : c.pc = q.size) :
    Steps (p ++ q) a { c with pc := (p ++ q).size } := by
  have := Steps.append h1 hb h2
  simpa [hc, Nat.add_comm] using this

/-! ### `maybe`(`!_` になりうるか)の健全性と、省略形を使う `compile` -/

def tplN : AOp → Array I
  | .add => tplN_add | .sub => tplN_sub | .mul => tplN_mul | .div => tplN_div | .mod => tplN_mod
def tplL : AOp → Array I
  | .add => tplL_add | .sub => tplL_sub | .mul => tplL_mul | .div => tplL_div | .mod => tplL_mod
def tplR : AOp → Array I
  | .add => tplR_add | .sub => tplR_sub | .mul => tplR_mul | .div => tplR_div | .mod => tplR_mod

/-- 左・右が `!_` になりうるか(`ml`・`mr`)で形を選ぶ。 -/
def tplV (o : AOp) : Bool → Bool → Array I
  | true, true => tpl o
  | false, false => tplN o
  | true, false => tplL o
  | false, true => tplR o

theorem tplV_ok (o : AOp) (ml mr : Bool) (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y)
    (hx : ml = false → x ≠ NICHE) (hy : mr = false → y ≠ NICHE) :
    (run (tplV o ml mr) 30 s).r 0 = encode (arith o (decode x) (decode y)) ∧
      (run (tplV o ml mr) 30 s).pc = (tplV o ml mr).size := by
  cases ml <;> cases mr <;> cases o <;> simp only [tplV, tplN, tplL, tplR]
  all_goals first
    | exact tplN_add_ok s hs x y h9 h10 (hx rfl) (hy rfl) | exact tplN_sub_ok s hs x y h9 h10 (hx rfl) (hy rfl)
    | exact tplN_mul_ok s hs x y h9 h10 (hx rfl) (hy rfl) | exact tplN_div_ok s hs x y h9 h10 (hx rfl) (hy rfl)
    | exact tplN_mod_ok s hs x y h9 h10 (hx rfl) (hy rfl)
    | exact tplL_add_ok s hs x y h9 h10 (hy rfl) | exact tplL_sub_ok s hs x y h9 h10 (hy rfl)
    | exact tplL_mul_ok s hs x y h9 h10 (hy rfl) | exact tplL_div_ok s hs x y h9 h10 (hy rfl)
    | exact tplL_mod_ok s hs x y h9 h10 (hy rfl)
    | exact tplR_add_ok s hs x y h9 h10 (hx rfl) | exact tplR_sub_ok s hs x y h9 h10 (hx rfl)
    | exact tplR_mul_ok s hs x y h9 h10 (hx rfl) | exact tplR_div_ok s hs x y h9 h10 (hx rfl)
    | exact tplR_mod_ok s hs x y h9 h10 (hx rfl)
    | exact tpl_ok _ s hs x y h9 h10

theorem tplV_nostr (o : AOp) (ml mr : Bool) : ∀ i ∈ tplV o ml mr, i.isStr = false := by
  cases ml <;> cases mr <;> cases o <;> decide

/-- 両辺が値なら、答えも必ず値だと言える(値域の解析。`+ - *` は溢れない、`/ %` は 0 で割らない)ことを、抽象の述語 `nov` で受ける -/
def nzlit : E → Bool
  | .lit n => decide (n ≠ 0)
  | .neg (.lit n) => decide (n ≠ 0)
  | _ => false

/-- `sign_asm.py` の `maybe`(仮引数は `!_` にならない) -/
def mb (nov : AOp → E → E → Bool) : E → Bool
  | .lit _ => false
  | .var _ => false
  | .neg e => mb nov e
  | .cmp _ _ _ => true
  | .call1 _ _ => true
  | .call2 _ _ _ => true
  | .anil => true
  | .acons _ _ => true
  | .callN _ _ => true
  | .op o l r =>
      match o with
      | .add | .sub | .mul => !nov o l r || (mb nov l && mb nov r)
      | .div | .mod => (mb nov l && mb nov r) || !(nov o l r || nzlit r)          -- 割る数が 0 でない字面か、範囲に 0 が無い(`nov`)

theorem sem_inR (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) : ∀ e : E, e.lits → InR (sem ρ e)
  | .lit n, _ => InR_clamp n
  | .var k, _ => hρ k
  | .op o l r, h => InR_arith o _ _ (sem_inR ρ hρ l h.1) (sem_inR ρ hρ r h.2)
  | .neg e, h => InR_neg _ (sem_inR ρ hρ e h)
  | .cmp c l r, h => InR_cmp c _ _ (sem_inR ρ hρ l h.1)

theorem arithInt_nz (o : AOp) (a n : Int) (ha : InR (some a)) (hn : n ≠ 0) (ho : o = .div ∨ o = .mod) :
    ∃ z, arithInt o a n = some z := by
  obtain ⟨h1, h2⟩ := ha a rfl
  have hb : -(2 ^ 63 : Int) < a ∧ a < 2 ^ 63 := by unfold M at h1 h2; omega
  rcases ho with rfl | rfl
  · simp only [arithInt, hn, ite_false]
    exact ⟨_, tdiv_in_range a n hb⟩
  · simp only [arithInt, hn, ite_false]
    have hq : (a.tdiv n * n).natAbs ≤ a.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_tdiv]; exact Nat.div_mul_le_self _ _
    have htm : a - a.tdiv n * n = a.tmod n := by rw [Int.tmod_def]; rw [Int.mul_comm n]
    have hab : (a.tmod n).natAbs ≤ a.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
    refine ⟨a - a.tdiv n * n, ?_⟩
    unfold clamp M
    rw [htm] at *
    unfold M at h1 h2
    have : -(2 ^ 63 - 1 : Int) ≤ a.tmod n ∧ a.tmod n ≤ 2 ^ 63 - 1 := by omega
    simpa [clamp, M] using this

theorem nz_sem (ρ : Nat → Option Int) (r : E) (hr : r.lits) (hf : nzlit r = true) :
    ∃ n, sem ρ r = some n ∧ n ≠ 0 ∧ -M ≤ n ∧ n ≤ M := by
  cases r with
  | call1 f a => simp [nzlit] at hf
  | call2 f a b => simp [nzlit] at hf
  | anil => first | (intro hh; exact hh.elim) | (simp [nzlit] at hf)
  | acons x y => simp [nzlit] at hf
  | callN f1 x => simp [nzlit] at hf
  | lit n =>
      have hn : n ≠ 0 := by simpa [nzlit] using hf
      have h2 : -M ≤ n ∧ n ≤ M := hr
      exact ⟨n, by simp [sem, clamp, h2], hn, h2⟩
  | var _ => simp [nzlit] at hf
  | op _ _ _ => simp [nzlit] at hf
  | cmp _ _ _ => simp [nzlit] at hf
  | neg e =>
      cases e with
      | call1 f a => simp [nzlit] at hf
      | call2 f a b => simp [nzlit] at hf
      | anil => first | (intro hh; exact hh.elim) | (simp [nzlit] at hf)
      | acons x y => simp [nzlit] at hf
      | callN f1 x => simp [nzlit] at hf
      | lit n =>
          have hn : n ≠ 0 := by simpa [nzlit] using hf
          have h2 : -M ≤ n ∧ n ≤ M := hr
          exact ⟨-n, by simp [sem, clamp, h2], by omega, by unfold M at *; omega, by unfold M at *; omega⟩
      | var _ => simp [nzlit] at hf
      | op _ _ _ => simp [nzlit] at hf
      | cmp _ _ _ => simp [nzlit] at hf
      | neg _ => simp [nzlit] at hf

/-- `mb` が偽なら、`!_` ではない(変数は `!_` ではないとき) -/
theorem mb_sound (nov : AOp → E → E → Bool)
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hv : ∀ k, ∃ z, ρ k = some z) :
    ∀ e : E, e.lits → mb nov e = false → ∃ z, sem ρ e = some z
  | .lit n, h, _ => by
      have h' : -M ≤ n ∧ n ≤ M := h
      exact ⟨n, by simp [sem, clamp, h']⟩
  | .var k, _, _ => hv k
  | .neg e, h, hm => by
      obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hv e h (by simpa [mb] using hm)
      exact ⟨-z, by simp [sem, hz]⟩
  | .op o l r, h, hm => by
      have hl' := h.1
      have hr' := h.2
      by_cases hd' : (o = .div ∨ o = .mod) ∧ nov o l r = false
      · obtain ⟨hd, hnf⟩ := hd'
        have hm' : (mb nov l && mb nov r || !nzlit r) = false := by rcases hd with rfl | rfl <;> simpa [mb, hnf] using hm
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hm'
        obtain ⟨_, hnz⟩ := hm'
        obtain ⟨n, hn', hn, _⟩ := nz_sem ρ r hr' hnz
        cases hsl : sem ρ l with
        | none => exact ⟨n, by show arith o (sem ρ l) (sem ρ r) = some n; rw [hsl, hn']; rfl⟩
        | some a =>
            obtain ⟨z, hz⟩ := arithInt_nz o a n (hsl ▸ sem_inR ρ hρ l hl') hn hd
            exact ⟨z, by show arith o (sem ρ l) (sem ρ r) = some z; rw [hsl, hn']; simpa [arith] using hz⟩
      · have hm' : (!nov o l r || (mb nov l && mb nov r)) = false := by
          cases hno : nov o l r <;> cases o <;> simp_all [mb]
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.not_not] at hm'
        obtain ⟨hn, hlr⟩ := hm'
        have hk := hnov o l r hn
        by_cases hml : mb nov l = false
        · obtain ⟨a, ha⟩ := mb_sound nov ρ hnov hρ hv l hl' hml
          cases hsr : sem ρ r with
          | none => exact ⟨a, by simp [sem, ha, hsr, arith]⟩
          | some b => obtain ⟨z, hz⟩ := hk a b ha hsr; exact ⟨z, by simp [sem, ha, hsr, arith, hz]⟩
        · have hmr : mb nov r = false := by simpa [hml] using hlr
          obtain ⟨b, hb⟩ := mb_sound nov ρ hnov hρ hv r hr' hmr
          cases hsl : sem ρ l with
          | none => exact ⟨b, by simp [sem, hb, hsl, arith]⟩
          | some a => obtain ⟨z, hz⟩ := hk a b hsl hb; exact ⟨z, by simp [sem, hb, hsl, arith, hz]⟩

theorem encode_ne_niche (z : Int) (h : InR (some z)) : encode (some z) ≠ NICHE := by
  obtain ⟨h1, h2⟩ := h z rfl
  have hb : -(2 ^ 63 : Int) ≤ z ∧ z < 2 ^ 63 := by unfold M at h1 h2; omega
  rw [ne_niche_iff]; simp only [encode]; rw [toInt_ofInt' z hb]; unfold M at h1; omega

def tplZ (o : AOp) : Bool → Array I
  | false => match o with | .mod => tplZN_mod | _ => tplZN_div
  | true => match o with | .mod => tplZL_mod | _ => tplZL_div

/-- 右が 0 でない字面(`nz`)の `/` `%` は 0 割りの検査を省く形、それ以外は `tplV` -/
def tplW (o : AOp) (ml mr nz : Bool) : Array I :=
  if nz = true ∧ (o = .div ∨ o = .mod) ∧ mr = false then tplZ o ml else tplV o ml mr

theorem tplW_ok (o : AOp) (ml mr nz : Bool) (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y)
    (hx : ml = false → x ≠ NICHE) (hy : mr = false → y ≠ NICHE) (hnz : nz = true → y ≠ 0) :
    (run (tplW o ml mr nz) 30 s).r 0 = encode (arith o (decode x) (decode y)) ∧
      (run (tplW o ml mr nz) 30 s).pc = (tplW o ml mr nz).size := by
  unfold tplW
  by_cases hc : nz = true ∧ (o = .div ∨ o = .mod) ∧ mr = false
  · rw [if_pos hc]
    obtain ⟨hn, ho, hm⟩ := hc
    have hy' := hy hm
    have hy0 := hnz hn
    cases ml <;> rcases ho with rfl | rfl <;> simp only [tplZ]
    · exact tplZN_div_ok s hs x y h9 h10 hy' hy0 (hx rfl)
    · exact tplZN_mod_ok s hs x y h9 h10 hy' hy0 (hx rfl)
    · exact tplZL_div_ok s hs x y h9 h10 hy' hy0
    · exact tplZL_mod_ok s hs x y h9 h10 hy' hy0
  · rw [if_neg hc]; exact tplV_ok o ml mr s hs x y h9 h10 hx hy

theorem tplW_nostr (o : AOp) (ml mr nz : Bool) : ∀ i ∈ tplW o ml mr nz, i.isStr = false := by
  unfold tplW
  split
  · cases ml <;> cases o <;> decide
  · exact tplV_nostr o ml mr

theorem nz_enc (ρ : Nat → Option Int) (r : E) (hr : r.lits) (hf : nzlit r = true) : encode (sem ρ r) ≠ 0 := by
  obtain ⟨n, hn', hn, h1, h2⟩ := nz_sem ρ r hr hf
  have hb : -(2 ^ 63 : Int) ≤ n ∧ n < 2 ^ 63 := by unfold M at h1 h2; omega
  intro e
  rw [hn'] at e
  simp only [encode] at e
  have := toInt_ofInt' n hb
  rw [e] at this
  simp at this; omega

/-! ### 符号反転 -/

theorem neg_enc (a : Int) (h : InR (some a)) : 0 - encode (some a) = encode (some (-a)) := by
  obtain ⟨h1, h2⟩ := h a rfl
  have hb : -(2 ^ 63 : Int) ≤ a ∧ a < 2 ^ 63 := by unfold M at h1 h2; omega
  have hb' : -(2 ^ 63 : Int) ≤ -a ∧ -a < 2 ^ 63 := by unfold M at h1 h2; omega
  simp only [encode]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, toInt_ofInt' _ hb']
  have : (0 : W).toInt = 0 := by decide
  rw [this, show ((BitVec.ofInt 64 a).toInt) = a from toInt_ofInt' a hb]
  have h3 : (0 : Int) - a = -a := by omega
  rw [h3]
  exact Int.bmod_eq_of_le (by unfold M at h1 h2; omega) (by unfold M at h1 h2; omega)

theorem neg_enc' (a : Int) (h : InR (some a)) : -encode (some a) = encode (some (-a)) := by
  simpa using neg_enc a h

/-- `-e` の尾: `e` が `!_` になりうるなら、印を見て飛ばす(`b.eq`) -/
def negTail (m : Bool) : Array I :=
  if m then #[I.movz 13, I.cmpR 0 13, I.bc Cond.eq 2, I.neg 0 0] else #[I.neg 0 0]

theorem negTail_ok (m : Bool) (s : St) (hs : s.pc = 0) (v : Option Int) (hv : InR v) (h0 : s.r 0 = encode v)
    (hm : m = false → ∃ a, v = some a) :
    (run (negTail m) 10 s).r 0 = encode (v.map (fun a => -a)) ∧ (run (negTail m) 10 s).pc = (negTail m).size ∧
      (run (negTail m) 10 s).m = s.m := by
  cases m
  · obtain ⟨a, rfl⟩ := hm rfl
    have := neg_enc' a hv
    simp [run, negTail, step, St.set, hs, h0, this]
  · cases v with
    | none => simp [run, negTail, step, St.set, St.flagsSub, hs, h0, Cond.holds, encode]
    | some a =>
        have hne := encode_ne_niche a hv
        have := neg_enc' a hv
        simp [run, negTail, step, St.set, St.flagsSub, hs, h0, Cond.holds, hne, this]

theorem negTail_nostr (m : Bool) : ∀ i ∈ negTail m, i.isStr = false := by
  cases m <;> decide

def simpleR : E → Bool
  | .lit _ => true
  | .var _ => true
  | .neg (.lit _) => true
  | .neg _ => false
  | .op _ _ _ => false
  | .cmp _ _ _ => false
  | .call1 _ _ => false
  | .call2 _ _ _ => false
  | .anil => false
  | .acons _ _ => false
  | .callN _ _ => false

/-- 字面・変数を、レジスタ `d` に置く命令(`sign_asm.py` の `load`) -/
def rldD (d : Nat) : E → I
  | .lit n => I.movi d n
  | .var k => I.ldr d k
  | .neg (.lit n) => I.movi d (-n)
  | .neg _ => I.movi d 0
  | .op _ _ _ => I.movi d 0
  | .cmp _ _ _ => I.movi d 0
  | .call1 _ _ => I.movi d 0
  | .call2 _ _ _ => I.movi d 0
  | .anil => I.movi d 0
  | .acons _ _ => I.movi d 0
  | .callN _ _ => I.movi d 0

def rld (e : E) : I := rldD 10 e

/-! ### 比べ -/

def invCond : CmpOp → Cond
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne

/-- 比べの尾(`sign_asm.py` の `gen_cmp` の値の形): `x9`・`x10` に項を置いた後、`!_` の印を見て外れへ、`cmp` で外れへ、
    成り立てば `vi`(左の値を `x0` へ)、外れは `!_` -/
def cmpTail (c : CmpOp) (ml mr : Bool) (vi : I) : Array I :=
  let n0 := if ml || mr then 1 else 0
  let gl := if ml then 2 else 0
  let gr := if mr then 2 else 0
  let T := n0 + gl + gr + 5
  (if ml || mr then #[I.movz 13] else #[])
    ++ (if ml then #[I.cmpR 9 13, I.bc Cond.eq (T - 1 - (n0 + 1))] else #[])
    ++ (if mr then #[I.cmpR 10 13, I.bc Cond.eq (T - 1 - (n0 + gl + 1))] else #[])
    ++ #[I.cmpR 9 10, I.bc (invCond c) (T - 1 - (n0 + gl + gr + 1)), vi, I.b 2, I.movz 0]

theorem enc_toInt (x : W) (hx : x ≠ NICHE) : encode (some x.toInt) = x := by
  simp only [encode]
  exact BitVec.ofInt_toInt

theorem inv_holds (c : CmpOp) (s : St) (a b : W) :
    (invCond c).holds (s.flagsSub a b) = !(c.holds a.toInt b.toInt) := by
  cases c <;> simp only [invCond, CmpOp.holds, hold_lt, hold_ge, hold_gt, hold_le, hold_ne] <;>
    (rw [Bool.eq_iff_iff]; simp)

@[simp] theorem fs_z (s : St) (a b : W) : (s.flagsSub a b).z = decide (a = b) := rfl
@[simp] theorem fs_pc (s : St) (a b : W) : (s.flagsSub a b).pc = s.pc := rfl
@[simp] theorem fs_r (s : St) (a b : W) : (s.flagsSub a b).r = s.r := rfl
@[simp] theorem fs_m (s : St) (a b : W) : (s.flagsSub a b).m = s.m := rfl
@[simp] theorem set_pc (s : St) (d : Nat) (x : W) : (s.set d x).pc = s.pc := rfl
@[simp] theorem set_m (s : St) (d : Nat) (x : W) : (s.set d x).m = s.m := rfl
@[simp] theorem set_stk (s : St) (d : Nat) (x : W) : (s.set d x).stk = s.stk := rfl
@[simp] theorem set_lr (s : St) (d : Nat) (x : W) : (s.set d x).lr = s.lr := rfl

theorem Steps.go {p : Array I} {s s2 : St} (i : I) (h : s.pc < p.size) (hi : p[s.pc] = i)
    (h2 : Steps p (SirZT.step i s) s2) : Steps p s s2 := Steps.step s s2 h (by rw [hi]; exact h2)

theorem L_fail (p : Array I) (k : Nat) (hk : k < p.size) (hp : p[k] = I.movz 0) (s : St) (hs : s.pc = k) :
    ∃ s', Steps p s s' ∧ s'.pc = k + 1 ∧ s'.r 0 = NICHE ∧ s'.m = s.m := by
  refine ⟨step (I.movz 0) s, ?_, ?_, ?_, ?_⟩
  · exact Steps.go _ (by omega) (by simp only [hs]; exact hp) (Steps.refl _)
  · simp [step, St.set, hs]
  · simp [step, St.set]
  · simp [step, St.set]

theorem L_guard (p : Array I) (k : Nat) (a t : Nat) (hk : k + 1 < p.size) (h1 : p[k] = I.cmpR a 13)
    (h2 : p[k+1] = I.bc Cond.eq t) (s : St) (hs : s.pc = k) (x : W) (ha : s.r a = x) (h13 : s.r 13 = NICHE) :
    ∃ s', Steps p s s' ∧ s'.m = s.m ∧ s'.r = s.r ∧ (x = NICHE → s'.pc = k + 1 + t) ∧ (x ≠ NICHE → s'.pc = k + 2) := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step (I.cmpR a 13) s := ⟨_, rfl⟩
  have e1 : s1.z = decide (x = NICHE) := by simp [hs1, step, St.flagsSub, ha, h13]
  have e2 : s1.pc = k + 1 := by simp [hs1, step, St.flagsSub, hs]
  have e3 : s1.r = s.r := by simp [hs1, step, St.flagsSub]
  have e4 : s1.m = s.m := by simp [hs1, step, St.flagsSub]
  have ebt : s1.z = true → step (I.bc Cond.eq t) s1 = { s1 with pc := s1.pc + t } := by
    intro h; simp [step, Cond.holds, h]
  have ebf : s1.z = false → step (I.bc Cond.eq t) s1 = { s1 with pc := s1.pc + 1 } := by
    intro h; simp [step, Cond.holds, h]
  have hp2 : p[s1.pc]'(by omega) = I.bc Cond.eq t := by
    have : s1.pc = k + 1 := e2
    simp only [this]; exact h2
  refine ⟨step (I.bc Cond.eq t) s1, ?_, ?_, ?_, ?_, ?_⟩
  · exact Steps.go _ (by omega) (by subst hs; exact h1) (by rw [← hs1]; exact Steps.go _ (by omega) hp2 (Steps.refl _))
  · by_cases hx : x = NICHE
    · rw [ebt (by simp [e1, hx])]; simp [e4]
    · rw [ebf (by simp [e1, hx])]; simp [e4]
  · by_cases hx : x = NICHE
    · rw [ebt (by simp [e1, hx])]; simp [e3]
    · rw [ebf (by simp [e1, hx])]; simp [e3]
  · intro hx
    rw [ebt (by simp [e1, hx])]; simp [e2]
  · intro hx
    rw [ebf (by simp [e1, hx])]; simp [e2]

theorem L_core (p : Array I) (k : Nat) (c : CmpOp) (vi : I) (hk : k + 4 < p.size)
    (h0 : p[k] = I.cmpR 9 10) (h1 : p[k+1] = I.bc (invCond c) 3) (h2 : p[k+2] = vi)
    (h3 : p[k+3] = I.b 2) (h4 : p[k+4] = I.movz 0)
    (s : St) (hs : s.pc = k) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : x ≠ NICHE) (hy : y ≠ NICHE)
    (hvi : ∀ st : St, st.m = s.m → step vi st = ({ st with pc := st.pc + 1 } : St).set 0 x) :
    ∃ s', Steps p s s' ∧ s'.pc = k + 5 ∧ s'.r 0 = encode (cmpSem c (some x.toInt) (some y.toInt)) ∧ s'.m = s.m := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step (I.cmpR 9 10) s := ⟨_, rfl⟩
  have e1 : s1 = ({ s with pc := s.pc + 1 } : St).flagsSub x y := by simp [hs1, step, h9, h10]
  have e2 : s1.pc = k + 1 := by simp [e1, hs]
  have e3 : s1.m = s.m := by simp [e1]
  have e4 : (invCond c).holds s1 = !(c.holds x.toInt y.toInt) := by rw [e1]; exact inv_holds c _ x y
  have hp1 : p[s1.pc]'(by omega) = I.bc (invCond c) 3 := by
    have : s1.pc = k + 1 := e2
    simp only [this]; exact h1
  by_cases hc : c.holds x.toInt y.toInt = true
  · -- 成り立つ: 分岐せず vi, b 2
    have eb : step (I.bc (invCond c) 3) s1 = { s1 with pc := s1.pc + 1 } := by
      simp [step, e4, hc]
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = { s1 with pc := s1.pc + 1 } := ⟨_, rfl⟩
    have f2 : s2.pc = k + 2 := by simp [hs2, e2]
    have hp2 : p[s2.pc]'(by omega) = vi := by
      have : s2.pc = k + 2 := f2
      simp only [this]; exact h2
    have f3 := hvi s2 (by simp [hs2, e3])
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = step vi s2 := ⟨_, rfl⟩
    have g3 : s3.pc = k + 3 := by simp [hs3, f3, f2]
    have hp3 : p[s3.pc]'(by omega) = I.b 2 := by
      have : s3.pc = k + 3 := g3
      simp only [this]; exact h3
    refine ⟨step (I.b 2) s3, ?_, ?_, ?_, ?_⟩
    · refine Steps.go _ (by omega) (by subst hs; exact h0) ?_
      rw [← hs1]
      refine Steps.go _ (by omega) hp1 ?_
      rw [eb, ← hs2]
      refine Steps.go _ (by omega) hp2 ?_
      rw [← hs3]
      exact Steps.go _ (by omega) hp3 (Steps.refl _)
    · simp [step, g3]
    · have : s3.r 0 = x := by rw [hs3, f3]; simp [St.set]
      simp [step, this, cmpSem, hc, enc_toInt x hx]
    · have : s3.m = s.m := by rw [hs3, f3]; simp [St.set, hs2, e3]
      simp [step, this]
  · -- 外れ: 分岐して `movz 0`
    have hc' : c.holds x.toInt y.toInt = false := by simpa using hc
    have eb : step (I.bc (invCond c) 3) s1 = { s1 with pc := s1.pc + 3 } := by
      simp [step, e4, hc']
    have f2 : ({ s1 with pc := s1.pc + 3 } : St).pc = k + 4 := by simp [e2]
    obtain ⟨s4, hs4, hp, hr, hm⟩ := L_fail p (k + 4) (by omega) h4 { s1 with pc := s1.pc + 3 } f2
    refine ⟨s4, ?_, ?_, ?_, ?_⟩
    · refine Steps.go _ (by omega) (by subst hs; exact h0) ?_
      rw [← hs1]
      refine Steps.go _ (by omega) hp1 ?_
      rw [eb]; exact hs4
    · omega
    · simp [hr, cmpSem, hc', encode]
    · simp [hm, e3]

theorem L_movz13 (p : Array I) (h : 0 < p.size) (hp : p[0] = I.movz 13) (s : St) (hs : s.pc = 0) :
    ∃ s', Steps p s s' ∧ s'.pc = 1 ∧ s'.r 13 = NICHE ∧ (∀ i, i ≠ 13 → s'.r i = s.r i) ∧ s'.m = s.m := by
  refine ⟨step (I.movz 13) s, Steps.go _ (by omega) (by simp only [hs]; exact hp) (Steps.refl _), ?_, ?_, ?_, ?_⟩
  · simp [step, St.set, hs]
  · simp [step, St.set]
  · intro i hi; simp [step, St.set, hi]
  · simp [step, St.set]

theorem decode_nich : decode NICHE = none := by simp [decode]

theorem cmpTail_ok (c : CmpOp) (ml mr : Bool) (vi : I) (s : St) (hs : s.pc = 0) (x y : W)
    (h9 : s.r 9 = x) (h10 : s.r 10 = y) (hx : ml = false → x ≠ NICHE) (hy : mr = false → y ≠ NICHE)
    (hvi : ∀ st : St, st.m = s.m → step vi st = ({ st with pc := st.pc + 1 } : St).set 0 x) :
    ∃ s', Steps (cmpTail c ml mr vi) s s' ∧ s'.pc = (cmpTail c ml mr vi).size ∧
      s'.r 0 = encode (cmpSem c (decode x) (decode y)) ∧ s'.m = s.m := by
  cases ml <;> cases mr
  · -- 旗なし
    have E : cmpTail c false false vi = #[I.cmpR 9 10, I.bc (invCond c) 3, vi, I.b 2, I.movz 0] := rfl
    obtain ⟨s', h1, h2, h3, h4⟩ := L_core (cmpTail c false false vi) 0 c vi (by simp [E]) (by simp [E]) (by simp [E])
      (by simp [E]) (by simp [E]) (by simp [E]) s hs x y h9 h10 (hx rfl) (hy rfl) hvi
    exact ⟨s', h1, by simpa [E] using h2, by rw [h3, decode_ne _ (hx rfl), decode_ne _ (hy rfl)], h4⟩
  · -- 右だけ
    have E : cmpTail c false true vi = #[I.movz 13, I.cmpR 10 13, I.bc Cond.eq 5, I.cmpR 9 10, I.bc (invCond c) 3, vi, I.b 2, I.movz 0] := rfl
    obtain ⟨s1, h1, p1, r1, o1, m1⟩ := L_movz13 (cmpTail c false true vi) (by simp [E]) (by simp [E]) s hs
    obtain ⟨s2, h2, m2, r2, g1, g2⟩ := L_guard (cmpTail c false true vi) 1 10 5 (by simp [E]) (by simp [E]) (by simp [E])
      s1 p1 y (by rw [o1 10 (by omega), h10]) r1
    by_cases hy0 : y = NICHE
    · have pc2 := g1 hy0
      obtain ⟨s3, h3, p3, r3, m3⟩ := L_fail (cmpTail c false true vi) 7 (by simp [E]) (by simp [E]) s2 (by omega)
      refine ⟨s3, h1.trans (h2.trans h3), by simp [E, p3], ?_, by rw [m3, m2, m1]⟩
      rw [r3, hy0, decode_nich]; simp [cmpSem, encode]
    · have pc2 := g2 hy0
      have e9 : s2.r 9 = x := by rw [r2, o1 9 (by omega), h9]
      have e10 : s2.r 10 = y := by rw [r2, o1 10 (by omega), h10]
      obtain ⟨s3, h3, p3, r3, m3⟩ := L_core (cmpTail c false true vi) 3 c vi (by simp [E]) (by simp [E]) (by simp [E])
        (by simp [E]) (by simp [E]) (by simp [E]) s2 (by omega) x y e9 e10 (hx rfl) hy0 (by
          intro st hst; apply hvi; rw [hst, m2, m1])
      refine ⟨s3, h1.trans (h2.trans h3), by simp [E, p3], ?_, by rw [m3, m2, m1]⟩
      rw [r3, decode_ne _ (hx rfl), decode_ne _ hy0]
  · -- 左だけ
    have E : cmpTail c true false vi = #[I.movz 13, I.cmpR 9 13, I.bc Cond.eq 5, I.cmpR 9 10, I.bc (invCond c) 3, vi, I.b 2, I.movz 0] := rfl
    obtain ⟨s1, h1, p1, r1, o1, m1⟩ := L_movz13 (cmpTail c true false vi) (by simp [E]) (by simp [E]) s hs
    obtain ⟨s2, h2, m2, r2, g1, g2⟩ := L_guard (cmpTail c true false vi) 1 9 5 (by simp [E]) (by simp [E]) (by simp [E])
      s1 p1 x (by rw [o1 9 (by omega), h9]) r1
    by_cases hx0 : x = NICHE
    · have pc2 := g1 hx0
      obtain ⟨s3, h3, p3, r3, m3⟩ := L_fail (cmpTail c true false vi) 7 (by simp [E]) (by simp [E]) s2 (by omega)
      refine ⟨s3, h1.trans (h2.trans h3), by simp [E, p3], ?_, by rw [m3, m2, m1]⟩
      rw [r3, hx0, decode_nich]; simp [cmpSem, encode]
    · have pc2 := g2 hx0
      have e9 : s2.r 9 = x := by rw [r2, o1 9 (by omega), h9]
      have e10 : s2.r 10 = y := by rw [r2, o1 10 (by omega), h10]
      obtain ⟨s3, h3, p3, r3, m3⟩ := L_core (cmpTail c true false vi) 3 c vi (by simp [E]) (by simp [E]) (by simp [E])
        (by simp [E]) (by simp [E]) (by simp [E]) s2 (by omega) x y e9 e10 hx0 (hy rfl) (by
          intro st hst; apply hvi; rw [hst, m2, m1])
      refine ⟨s3, h1.trans (h2.trans h3), by simp [E, p3], ?_, by rw [m3, m2, m1]⟩
      rw [r3, decode_ne _ hx0, decode_ne _ (hy rfl)]
  · -- 両方
    have E : cmpTail c true true vi = #[I.movz 13, I.cmpR 9 13, I.bc Cond.eq 7, I.cmpR 10 13, I.bc Cond.eq 5, I.cmpR 9 10, I.bc (invCond c) 3, vi, I.b 2, I.movz 0] := rfl
    obtain ⟨s1, h1, p1, r1, o1, m1⟩ := L_movz13 (cmpTail c true true vi) (by simp [E]) (by simp [E]) s hs
    obtain ⟨s2, h2, m2, r2, g1, g2⟩ := L_guard (cmpTail c true true vi) 1 9 7 (by simp [E]) (by simp [E]) (by simp [E])
      s1 p1 x (by rw [o1 9 (by omega), h9]) r1
    by_cases hx0 : x = NICHE
    · have pc2 := g1 hx0
      obtain ⟨s3, h3, p3, r3, m3⟩ := L_fail (cmpTail c true true vi) 9 (by simp [E]) (by simp [E]) s2 (by omega)
      refine ⟨s3, h1.trans (h2.trans h3), by simp [E, p3], ?_, by rw [m3, m2, m1]⟩
      rw [r3, hx0, decode_nich]; simp [cmpSem, encode]
    · have pc2 := g2 hx0
      have r13 : s2.r 13 = NICHE := by rw [r2]; exact r1
      obtain ⟨s4, h4, m4, r4, g3, g4⟩ := L_guard (cmpTail c true true vi) 3 10 5 (by simp [E]) (by simp [E]) (by simp [E])
        s2 (by omega) y (by rw [r2, o1 10 (by omega), h10]) r13
      by_cases hy0 : y = NICHE
      · have pc4 := g3 hy0
        obtain ⟨s5, h5, p5, r5, m5⟩ := L_fail (cmpTail c true true vi) 9 (by simp [E]) (by simp [E]) s4 (by omega)
        refine ⟨s5, h1.trans (h2.trans (h4.trans h5)), by simp [E, p5], ?_, by rw [m5, m4, m2, m1]⟩
        rw [r5, hy0, decode_nich]; simp [cmpSem, encode]
      · have pc4 := g4 hy0
        have e9 : s4.r 9 = x := by rw [r4, r2, o1 9 (by omega), h9]
        have e10 : s4.r 10 = y := by rw [r4, r2, o1 10 (by omega), h10]
        obtain ⟨s5, h5, p5, r5, m5⟩ := L_core (cmpTail c true true vi) 5 c vi (by simp [E]) (by simp [E]) (by simp [E])
          (by simp [E]) (by simp [E]) (by simp [E]) s4 (by omega) x y e9 e10 hx0 hy0 (by
            intro st hst; apply hvi; rw [hst, m4, m2, m1])
        refine ⟨s5, h1.trans (h2.trans (h4.trans h5)), by simp [E, p5], ?_, by rw [m5, m4, m2, m1]⟩
        rw [r5, decode_ne _ hx0, decode_ne _ hy0]

/-- 項を取り出す命令: 字面・変数ならその場で `dst` へ、さもなくば枠 `slot` から -/
def ldOp (e : E) (dst slot : Nat) : I := if simpleR e = true then rldD dst e else I.ldr dst slot

/-- 項の用意: 字面・変数でなければ、式を計算して枠 `slot` に預ける -/
def opB (simple : Bool) (code : Array I) (slot : Nat) : Array I :=
  if simple = true then #[] else code ++ #[I.str 0 slot]

/-- `sign_asm.py` に近づけた骨組み: 右が字面・変数なら枠に預けず、左を `x9`、右を `x10` に置く -/
def compileS (nov : AOp → E → E → Bool) (base : Nat) : Nat → E → Array I
  | _, .lit n => #[I.movi 0 n]
  | _, .var k => #[I.ldr 0 k]
  | _, .neg (.lit n) => #[I.movi 0 (-n)]
  | _, .call1 _ _ => #[]               -- 呼びは `compileS2`(`I2` の列)で。ここは使わない
  | _, .call2 _ _ _ => #[]
  | _, .anil => #[]
  | _, .acons _ _ => #[]
  | _, .callN _ _ => #[]
  | d, .neg e => compileS nov base d e ++ negTail (mb nov e)
  | d, .cmp c l r =>
      let d1 := if simpleR l = true then d else d + 1
      opB (simpleR l) (compileS nov base d l) (base + d)
        ++ opB (simpleR r) (compileS nov base d1 r) (base + d1)
        ++ #[ldOp l 9 (base + d), ldOp r 10 (base + d1)]
        ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d))
  | d, .op o l r =>
      if simpleR r = true then
        compileS nov base d l ++ #[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)
      else
        compileS nov base d l ++ #[I.str 0 (base + d)] ++ compileS nov base (d + 1) r
          ++ #[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)

theorem rldD_ok (ρ : Nat → Option Int) (base : Nat) (d : Nat) (r : E) (hsr : simpleR r = true) (hlr : r.lits) (hv : r.maxVar ≤ base)
    (t : St) (hm : ∀ k < base, t.m k = encode (ρ k)) :
    (step (rldD d r) t).r d = encode (sem ρ r) ∧ (step (rldD d r) t).pc = t.pc + 1 ∧
      (∀ i, i ≠ d → (step (rldD d r) t).r i = t.r i) ∧ (step (rldD d r) t).m = t.m := by
  cases r with
  | call1 f a => simp [simpleR] at hsr
  | call2 f a b => simp [simpleR] at hsr
  | anil => first | (intro hh; exact hh.elim) | (simp [simpleR] at hsr)
  | acons x y => simp [simpleR] at hsr
  | callN f1 x => simp [simpleR] at hsr
  | lit n =>
      have h2 : -M ≤ n ∧ n ≤ M := hlr
      have hc : clamp n = some n := by simp [clamp, h2]
      simp [rldD, step, St.set, sem, hc, encode]
      intro i hi; simp [hi]
  | var k =>
      have hk : k < base := by simp [E.maxVar] at hv; omega
      simp [rldD, step, St.set, sem, hm k hk]
      intro i hi; simp [hi]
  | op _ _ _ => simp [simpleR] at hsr
  | cmp _ _ _ => simp [simpleR] at hsr
  | neg e =>
      cases e with
      | call1 f a => simp [simpleR] at hsr
      | call2 f a b => simp [simpleR] at hsr
      | anil => first | (intro hh; exact hh.elim) | (simp [simpleR] at hsr)
      | acons x y => simp [simpleR] at hsr
      | callN f1 x => simp [simpleR] at hsr
      | lit n =>
          have h2 : -M ≤ n ∧ n ≤ M := hlr
          have hc : clamp n = some n := by simp [clamp, h2]
          simp [rldD, step, St.set, sem, hc, encode]
          intro i hi; simp [hi]
      | var _ => simp [simpleR] at hsr
      | op _ _ _ => simp [simpleR] at hsr
      | cmp _ _ _ => simp [simpleR] at hsr
      | neg _ => simp [simpleR] at hsr


theorem rld_ok (ρ : Nat → Option Int) (base : Nat) (r : E) (hsr : simpleR r = true) (hlr : r.lits) (hv : r.maxVar ≤ base)
    (t : St) (hm : ∀ k < base, t.m k = encode (ρ k)) :
    (step (rld r) t).r 10 = encode (sem ρ r) ∧ (step (rld r) t).pc = t.pc + 1 ∧
      (∀ i, i ≠ 10 → (step (rld r) t).r i = t.r i) ∧ (step (rld r) t).m = t.m :=
  rldD_ok ρ base 10 r hsr hlr hv t hm

theorem ldOp_eq (ρ : Nat → Option Int) (base : Nat) (e : E) (dst slot : Nat) (hl : e.lits) (hv : e.maxVar ≤ base)
    (t : St) (hm : ∀ k < base, t.m k = encode (ρ k)) (hs : simpleR e = false → t.m slot = encode (sem ρ e)) :
    step (ldOp e dst slot) t = ({ t with pc := t.pc + 1 } : St).set dst (encode (sem ρ e)) := by
  by_cases h : simpleR e = true
  · simp only [ldOp, h, if_true]
    cases e with
    | call1 f a => simp [simpleR] at h
    | call2 f a b => simp [simpleR] at h
    | anil => first | (intro hh; exact hh.elim) | (simp [simpleR] at h)
    | acons x y => simp [simpleR] at h
    | callN f1 x => simp [simpleR] at h
    | lit n =>
        have h2 : -M ≤ n ∧ n ≤ M := hl
        have hc : clamp n = some n := by simp [clamp, h2]
        simp [rldD, step, sem, hc, encode]
    | var k =>
        have hk : k < base := by simp [E.maxVar] at hv; omega
        simp [rldD, step, sem, hm k hk]
    | op _ _ _ => simp [simpleR] at h
    | cmp _ _ _ => simp [simpleR] at h
    | neg e =>
        cases e with
        | call1 f a => simp [simpleR] at h
        | call2 f a b => simp [simpleR] at h
        | anil => first | (intro hh; exact hh.elim) | (simp [simpleR] at h)
        | acons x y => simp [simpleR] at h
        | callN f1 x => simp [simpleR] at h
        | lit n =>
            have h2 : -M ≤ n ∧ n ≤ M := hl
            have hc : clamp n = some n := by simp [clamp, h2]
            simp [rldD, step, sem, hc, encode]
        | var _ => simp [simpleR] at h
        | op _ _ _ => simp [simpleR] at h
        | cmp _ _ _ => simp [simpleR] at h
        | neg _ => simp [simpleR] at h
  · have h' : simpleR e = false := by simpa using h
    simp only [ldOp, h', Bool.false_eq_true, if_false]
    simp [step, hs h']

theorem opB_ok (nov : AOp → E → E → Bool) (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (base d : Nat) (e : E)
    (hl : e.lits)
    (ih : ∀ s : St, s.pc = 0 → (∀ k < base, s.m k = encode (ρ k)) →
      ∃ s', Steps (compileS nov base d e) s s' ∧ s'.pc = (compileS nov base d e).size ∧
        s'.r 0 = encode (sem ρ e) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ InR (sem ρ e))
    (s : St) (hs : s.pc = 0) (hm : ∀ k < base, s.m k = encode (ρ k)) :
    ∃ s', Steps (opB (simpleR e) (compileS nov base d e) (base + d)) s s' ∧
      s'.pc = (opB (simpleR e) (compileS nov base d e) (base + d)).size ∧
      (∀ j < base + d, s'.m j = s.m j) ∧ (simpleR e = false → s'.m (base + d) = encode (sem ρ e)) := by
  by_cases h : simpleR e = true
  · refine ⟨s, ?_, ?_, fun _ _ => rfl, fun hh => by simp [h] at hh⟩
    · simp only [opB, h, if_true]; exact Steps.refl s
    · simp [opB, h, hs]
  · have h' : simpleR e = false := by simpa using h
    obtain ⟨s1, h1, p1, r1, m1, i1⟩ := ih s hs hm
    let s2 : St := step (I.str 0 (base + d)) { s1 with pc := 0 }
    have h2 : Steps (compileS nov base d e ++ #[I.str 0 (base + d)]) s
        { s2 with pc := (compileS nov base d e ++ #[I.str 0 (base + d)]).size } :=
      Steps.append' h1 p1 (single _ _ rfl) (by simp [s2, step])
    refine ⟨{ s2 with pc := (compileS nov base d e ++ #[I.str 0 (base + d)]).size }, ?_, ?_, ?_, ?_⟩
    · simp only [opB, h', Bool.false_eq_true, if_false]; exact h2
    · simp [opB, h']
    · intro j hj
      have : j ≠ base + d := by omega
      simp [s2, step, this]; exact m1 j hj
    · intro _; simp [s2, step, r1]

theorem compileS_ok (nov : AOp → E → E → Bool)
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) :
    ∀ (e : E) (d : Nat) (s : St), e.lits → e.maxVar ≤ base → s.pc = 0 →
      (∀ k < base, s.m k = encode (ρ k)) →
      ∃ s', Steps (compileS nov base d e) s s' ∧ s'.pc = (compileS nov base d e).size ∧
        s'.r 0 = encode (sem ρ e) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ InR (sem ρ e) := by
  intro e
  induction e with
  | call1 f a _ => intro d s hl; exact hl.elim
  | call2 f a b _ _ => intro d s hl; exact hl.elim
  | anil => first | (intro hh; exact hh.elim) | (intro d s hl; exact hl.elim)
  | acons x y _ _ => intro d s hl; exact hl.elim
  | callN f1 x _ => intro d s hl; exact hl.elim
  | lit n =>
      intro d s hl _ hs _
      have hl' : -M ≤ n ∧ n ≤ M := hl
      refine ⟨step (I.movi 0 n) s, single _ s hs, ?_, ?_, ?_, InR_clamp n⟩
      · simp [step, St.set, hs, compileS]
      · have hc : clamp n = some n := by simp [clamp, hl']
        simp [step, St.set, sem, hc, encode]
      · intro j _; simp [step, St.set]
  | var k =>
      intro d s _ hv hs hm
      refine ⟨step (I.ldr 0 k) s, single _ s hs, ?_, ?_, ?_, hρ k⟩
      · simp [step, St.set, hs, compileS]
      · simp [step, St.set, sem, hm k (by simp [E.maxVar] at hv; omega)]
      · intro j _; simp [step, St.set]
  | neg e ih =>
      intro d s hl hv hs hm
      by_cases hlit : ∃ n, e = .lit n
      · obtain ⟨n, rfl⟩ := hlit
        have hl' : -M ≤ n ∧ n ≤ M := hl
        have hc : clamp n = some n := by simp [clamp, hl']
        refine ⟨step (I.movi 0 (-n)) s, ?_, ?_, ?_, ?_, sem_inR ρ hρ _ hl⟩
        · simpa [compileS] using single (I.movi 0 (-n)) s hs
        · simp [step, St.set, hs, compileS]
        · simp [step, St.set, sem, hc, encode]
        · intro j _; simp [step, St.set]
      · have hG : compileS nov base d (.neg e) = compileS nov base d e ++ negTail (mb nov e) := by
          cases e <;> simp_all [compileS]
        obtain ⟨s1, h1, p1, r1, m1, i1⟩ := ih d s hl hv hs hm
        have hT := negTail_ok (mb nov e) { s1 with pc := 0 } rfl (sem ρ e) i1 r1
          (fun hf => mb_sound nov ρ hnov hρ hvs e hl hf)
        have h5 : Steps (negTail (mb nov e)) { s1 with pc := 0 } (run (negTail (mb nov e)) 10 { s1 with pc := 0 }) :=
          run_steps _ _ _
        refine ⟨{ run (negTail (mb nov e)) 10 { s1 with pc := 0 } with pc := (compileS nov base d (.neg e)).size }, ?_, rfl, ?_, ?_, InR_neg _ i1⟩
        · rw [hG]; exact Steps.append' h1 p1 h5 hT.2.1
        · simp only []; rw [hT.1]; rfl
        · intro j hj; simp only []; rw [hT.2.2]; exact m1 j hj
  | cmp c l r ihl ihr =>
      intro d s hl hv hs hm
      obtain ⟨hll, hlr⟩ := hl
      have hv1 : l.maxVar ≤ base := by simp only [E.maxVar] at hv; omega
      have hv2 : r.maxVar ≤ base := by simp only [E.maxVar] at hv; omega
      have hl_in : InR (sem ρ l) := sem_inR ρ hρ l hll
      have hr_in : InR (sem ρ r) := sem_inR ρ hρ r hlr
      -- 左の用意
      obtain ⟨sA, hA, pA, mA, eA⟩ := opB_ok nov ρ hρ base d l hll (fun t ht hmt => ihl d t hll hv1 ht hmt) s hs hm
      -- 右の用意
      obtain ⟨sB, hB, pB, mB, eB⟩ := opB_ok nov ρ hρ base (if simpleR l = true then d else d + 1) r hlr
        (fun t ht hmt => ihr _ t hlr hv2 ht hmt) { sA with pc := 0 } rfl (by
          intro k hk; show sA.m k = _; rw [mA k (by omega)]; exact hm k hk)
      have hAB := Steps.append' hA pA hB pB
      let tB : St := { sB with pc := (opB (simpleR l) (compileS nov base d l) (base + d)
        ++ opB (simpleR r) (compileS nov base (if simpleR l = true then d else d + 1) r)
          (base + (if simpleR l = true then d else d + 1))).size }
      -- 枠の中身
      have hmB : ∀ k < base, tB.m k = encode (ρ k) := by
        intro k hk
        show sB.m k = _
        rw [mB k (by split <;> omega)]; show sA.m k = _; rw [mA k (by omega)]; exact hm k hk
      have hslotL : simpleR l = false → tB.m (base + d) = encode (sem ρ l) := by
        intro hf
        show sB.m (base + d) = _
        have hd1 : (if simpleR l = true then d else d + 1) = d + 1 := by simp [hf]
        rw [mB (base + d) (by rw [hd1]; omega)]
        exact eA hf
      have hslotR : simpleR r = false → tB.m (base + (if simpleR l = true then d else d + 1)) = encode (sem ρ r) := by
        intro hf; exact eB hf
      -- 二つの取り出し
      have eq9 := ldOp_eq ρ base l 9 (base + d) hll hv1 { tB with pc := 0 } hmB hslotL
      let u1 : St := step (ldOp l 9 (base + d)) { tB with pc := 0 }
      have hu1 : u1 = ({ { tB with pc := 0 } with pc := 0 + 1 } : St).set 9 (encode (sem ρ l)) := eq9
      have hmu1 : ∀ k < base, u1.m k = encode (ρ k) := by
        intro k hk; rw [hu1]; simpa using hmB k hk
      have hslotR1 : simpleR r = false → ({ u1 with pc := 0 } : St).m (base + (if simpleR l = true then d else d + 1)) = encode (sem ρ r) := by
        intro hf; rw [hu1]; simpa using hslotR hf
      have eq10 := ldOp_eq ρ base r 10 (base + (if simpleR l = true then d else d + 1)) hlr hv2 { u1 with pc := 0 }
        (by intro k hk; exact hmu1 k hk) hslotR1
      let u2 : St := step (ldOp r 10 (base + (if simpleR l = true then d else d + 1))) { u1 with pc := 0 }
      have hu2 : u2 = ({ { u1 with pc := 0 } with pc := 0 + 1 } : St).set 10 (encode (sem ρ r)) := eq10
      have h4 : Steps #[ldOp l 9 (base + d), ldOp r 10 (base + (if simpleR l = true then d else d + 1))]
          { tB with pc := 0 } { u2 with pc := 2 } := by
        have := Steps.append' (single (ldOp l 9 (base + d)) { tB with pc := 0 } rfl) (by show u1.pc = 1; rw [hu1]; rfl)
          (single (ldOp r 10 (base + (if simpleR l = true then d else d + 1))) { u1 with pc := 0 } rfl) (by show u2.pc = 1; rw [hu2]; rfl)
        simpa using this
      have hABC := Steps.append' hAB (by simp [tB]) h4 (by simp [hu2])
      -- 比べの尾
      let s5 : St := { u2 with pc := 0 }
      have h9' : s5.r 9 = encode (sem ρ l) := by simp [s5, hu2, hu1, St.set]
      have h10' : s5.r 10 = encode (sem ρ r) := by simp [s5, hu2, St.set]
      have hmu2 : s5.m = tB.m := by simp [s5, hu2, hu1, St.set]
      have hvi : ∀ st : St, st.m = s5.m →
          step (ldOp l 0 (base + d)) st = ({ st with pc := st.pc + 1 } : St).set 0 (encode (sem ρ l)) := by
        intro st hst
        apply ldOp_eq ρ base l 0 (base + d) hll hv1 st
        · intro k hk; rw [hst, hmu2]; exact hmB k hk
        · intro hf; rw [hst, hmu2]; exact hslotL hf
      obtain ⟨sD, hD, pD, rD, mD⟩ := cmpTail_ok c (mb nov l) (mb nov r) (ldOp l 0 (base + d)) s5 rfl
        (encode (sem ρ l)) (encode (sem ρ r)) h9' h10'
        (fun hf => by
          obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs l hll hf
          rw [hz]; exact encode_ne_niche z (hz ▸ hl_in))
        (fun hf => by
          obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs r hlr hf
          rw [hz]; exact encode_ne_niche z (hz ▸ hr_in))
        hvi
      refine ⟨{ sD with pc := (compileS nov base d (.cmp c l r)).size }, ?_, rfl, ?_, ?_, InR_cmp c _ _ hl_in⟩
      · have := Steps.append' hABC (by simp [hu2]) hD pD
        simpa [compileS, Array.append_assoc] using this
      · show sD.r 0 = _
        rw [rD, decode_encode _ hl_in, decode_encode _ hr_in]; rfl
      · intro j hj
        show sD.m j = s.m j
        have hd1 : base + d ≤ base + (if simpleR l = true then d else d + 1) := by split <;> omega
        rw [mD, hmu2]
        show sB.m j = _
        rw [mB j (by omega)]; show sA.m j = _; exact mA j hj
  | op o l r ihl ihr =>
      intro d s hl hv hs hm
      obtain ⟨hll, hlr⟩ := hl
      by_cases hsr : simpleR r = true
      · have hv1 : l.maxVar ≤ base := by simp only [E.maxVar] at hv; omega
        have hv2 : r.maxVar ≤ base := by simp only [E.maxVar] at hv; omega
        obtain ⟨s1, h1, p1, r1, m1, i1⟩ := ihl d s hll hv1 hs hm
        let s2 : St := step (I.mov 9 0) { s1 with pc := 0 }
        have h2 : Steps (compileS nov base d l ++ #[I.mov 9 0]) s
            { s2 with pc := (compileS nov base d l ++ #[I.mov 9 0]).size } :=
          Steps.append' h1 p1 (single _ _ rfl) (by simp [s2, step, St.set])
        let t2 : St := { s2 with pc := (compileS nov base d l ++ #[I.mov 9 0]).size }
        let s3 : St := step (rld r) { t2 with pc := 0 }
        have hR := rld_ok ρ base r hsr hlr hv2 { t2 with pc := 0 } (by
          intro k hk
          have : t2.m k = s.m k := by simp [t2, s2, step, St.set]; exact m1 k (by omega)
          exact this.trans (hm k hk))
        have hpc3 : s3.pc = 1 := by simpa using hR.2.1
        have h3 : Steps (compileS nov base d l ++ #[I.mov 9 0] ++ #[rld r]) s
            { s3 with pc := (compileS nov base d l ++ #[I.mov 9 0] ++ #[rld r]).size } :=
          Steps.append' h2 (by simp [t2]) (single _ _ rfl) hpc3
        have hr_in : InR (sem ρ r) := sem_inR ρ hρ r hlr
        have hl_in : InR (sem ρ l) := i1
        have hs9 : s3.r 9 = encode (sem ρ l) := by
          rw [show s3.r 9 = _ from hR.2.2.1 9 (by omega)]
          simp [t2, s2, step, St.set, r1]
        have hs10 : s3.r 10 = encode (sem ρ r) := hR.1
        have hs3m : ∀ j, j < base + d → s3.m j = s.m j := by
          intro j hj
          rw [show s3.m = _ from hR.2.2.2]
          simp [t2, s2, step, St.set]; exact m1 j hj
        let s5 : St := { s3 with pc := 0 }
        have h9' : s5.r 9 = encode (sem ρ l) := hs9
        have h10' : s5.r 10 = encode (sem ρ r) := hs10
        have hT := tplW_ok o (mb nov l) (mb nov r) (nzlit r) s5 rfl (s5.r 9) (s5.r 10) rfl rfl
          (fun hf => by
            obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs l hll hf
            rw [h9', hz]; exact encode_ne_niche z (hz ▸ hl_in))
          (fun hf => by
            obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs r hlr hf
            rw [h10', hz]; exact encode_ne_niche z (hz ▸ hr_in))
          (fun hf => by rw [h10']; exact nz_enc ρ r hlr hf)
        have h5 : Steps (tplW o (mb nov l) (mb nov r) (nzlit r)) s5 (run (tplW o (mb nov l) (mb nov r) (nzlit r)) 30 s5) := run_steps _ _ _
        have hmm : (run (tplW o (mb nov l) (mb nov r) (nzlit r)) 30 s5).m = s5.m := Steps.m_eq (tplW_nostr o _ _ _) h5
        refine ⟨{ run (tplW o (mb nov l) (mb nov r) (nzlit r)) 30 s5 with pc := (compileS nov base d (.op o l r)).size }, ?_, rfl, ?_, ?_, InR_arith o _ _ hl_in hr_in⟩
        · have := Steps.append' h3 (by simp [hpc3]) h5 hT.2
          simpa [compileS, hsr, Array.append_assoc] using this
        · simp only []
          rw [hT.1, h9', h10', decode_encode _ hl_in, decode_encode _ hr_in]; rfl
        · intro j hj
          simp only []
          rw [hmm]
          exact hs3m j (by omega)
      · have hsr' : simpleR r = false := by simpa using hsr
        have hv1 : l.maxVar ≤ base := by simp only [E.maxVar] at hv; omega
        have hv2 : r.maxVar ≤ base := by simp only [E.maxVar] at hv; omega
        obtain ⟨s1, h1, p1, r1, m1, i1⟩ := ihl d s hll hv1 hs hm
        let s2 : St := step (I.str 0 (base + d)) { s1 with pc := 0 }
        have h2 : Steps (compileS nov base d l ++ #[I.str 0 (base + d)]) s
            { s2 with pc := (compileS nov base d l ++ #[I.str 0 (base + d)]).size } :=
          Steps.append' h1 p1 (single _ _ rfl) (by simp [s2, step])
        let t2 : St := { s2 with pc := (compileS nov base d l ++ #[I.str 0 (base + d)]).size }
        have t2m : ∀ j, t2.m j = if j = base + d then s1.r 0 else s1.m j := by
          intro j; simp [t2, s2, step]
        obtain ⟨s3, h3, p3, r3, m3, i3⟩ := ihr (d + 1) { t2 with pc := 0 } hlr hv2 rfl (by
          intro k hk
          have : k ≠ base + d := by omega
          show t2.m k = _
          rw [t2m, if_neg this, m1 k (by omega)]; exact hm k hk)
        have h23 := Steps.append' h2 (by simp [t2]) h3 p3
        let t3 : St := { s3 with pc := (compileS nov base d l ++ #[I.str 0 (base + d)] ++ compileS nov base (d + 1) r).size }
        let u : St := step (I.mov 10 0) { t3 with pc := 0 }
        let s4 : St := step (I.ldr 9 (base + d)) { u with pc := 0 }
        have h4 : Steps #[I.mov 10 0, I.ldr 9 (base + d)] { t3 with pc := 0 } { s4 with pc := 2 } := by
          have := Steps.append' (single (I.mov 10 0) { t3 with pc := 0 } rfl) (by simp [step, St.set])
            (single (I.ldr 9 (base + d)) { u with pc := 0 } rfl) (by simp [s4, step, St.set])
          simpa using this
        have hm9 : s4.r 9 = encode (sem ρ l) := by
          have a1 : s3.m (base + d) = t2.m (base + d) := m3 (base + d) (by omega)
          simp only [s4, u, step, St.set, t3]
          simp [a1, t2m, r1]
        have hm10 : s4.r 10 = encode (sem ρ r) := by
          simp [s4, u, step, St.set, t3, r3]
        have h234 := Steps.append' h23 (by simp [t3]) h4 (by simp [s4, step, St.set])
        have hl_in : InR (sem ρ l) := i1
        have hr_in : InR (sem ρ r) := i3
        let s5 : St := { s4 with pc := 0 }
        have h9' : s5.r 9 = encode (sem ρ l) := hm9
        have h10' : s5.r 10 = encode (sem ρ r) := hm10
        have hT := tplW_ok o (mb nov l) (mb nov r) (nzlit r) s5 rfl (s5.r 9) (s5.r 10) rfl rfl
          (fun hf => by
            obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs l hll hf
            rw [h9', hz]; exact encode_ne_niche z (hz ▸ hl_in))
          (fun hf => by
            obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs r hlr hf
            rw [h10', hz]; exact encode_ne_niche z (hz ▸ hr_in))
          (fun hf => by rw [h10']; exact nz_enc ρ r hlr hf)
        have h5 : Steps (tplW o (mb nov l) (mb nov r) (nzlit r)) s5 (run (tplW o (mb nov l) (mb nov r) (nzlit r)) 30 s5) := run_steps _ _ _
        have hmm : (run (tplW o (mb nov l) (mb nov r) (nzlit r)) 30 s5).m = s5.m := Steps.m_eq (tplW_nostr o _ _ _) h5
        refine ⟨{ run (tplW o (mb nov l) (mb nov r) (nzlit r)) 30 s5 with pc := (compileS nov base d (.op o l r)).size }, ?_, rfl, ?_, ?_, InR_arith o _ _ hl_in hr_in⟩
        · have := Steps.append' h234 (by simp [s4, step, St.set]) h5 hT.2
          simpa [compileS, hsr', Array.append_assoc] using this
        · simp only []
          rw [hT.1, h9', h10', decode_encode _ hl_in, decode_encode _ hr_in]; rfl
        · intro j hj
          simp only []
          rw [hmm]
          have a1 : s3.m j = t2.m j := m3 j (by omega)
          simp only [s5, s4, u, step, St.set, t3, a1, t2m]
          have : j ≠ base + d := by omega
          rw [if_neg this]; exact m1 j (by omega)

/-! ### 値域の解析 `no_overflow`(`sign_asm.py` の `const_int` + `no_overflow`)の写し -/

/-- 定数の整数の式の値(字面・`+ - *` の定数。`sign_asm.py` の `const_int`)。範囲の外は定数としない -/
def cst : E → Option Int
  | .lit n => clamp n
  | .var _ => none
  | .cmp _ _ _ => none
  | .call1 _ _ => none
  | .call2 _ _ _ => none
  | .anil => none
  | .acons _ _ => none
  | .callN _ _ => none
  | .neg e => (cst e).map (fun a => -a)
  | .op o l r =>
      match o with
      | .add | .sub | .mul =>
          match cst l, cst r with
          | some a, some b => arithInt o a b
          | _, _ => none
      | _ => none

/-- `l op r` は溢れず、結果が `INT64_MIN` にもならないと静的に言えるか(両辺が定数のとき、その値で) -/
def novR (o : AOp) (l r : E) : Bool :=
  match cst l, cst r with
  | some a, some b => (arithInt o a b).isSome
  | _, _ => false

theorem cst_sound (ρ : Nat → Option Int) : ∀ (e : E) (v : Int), cst e = some v → sem ρ e = some v
  | .lit n, v, h => by simpa [cst, sem] using h
  | .var _, v, h => by simp [cst] at h
  | .cmp _ _ _, v, h => by simp [cst] at h
  | .call1 _ _, v, h => by simp [cst] at h
  | .call2 _ _ _, v, h => by simp [cst] at h
  | .neg e, v, h => by
      simp only [cst] at h
      cases hc : cst e with
      | none => simp [hc] at h
      | some a =>
          simp only [hc, Option.map_some, Option.some.injEq] at h
          have := cst_sound ρ e a hc
          simp [sem, this, h]
  | .op o l r, v, h => by
      cases o <;> simp only [cst] at h
      all_goals first
        | (simp at h; done)
        | (cases hl : cst l with
            | none => simp [hl] at h
            | some a =>
                cases hr : cst r with
                | none => simp [hl, hr] at h
                | some b =>
                    simp only [hl, hr] at h
                    have e1 := cst_sound ρ l a hl
                    have e2 := cst_sound ρ r b hr
                    simp [sem, e1, e2, arith, h])

/-- 値域の解析の健全性: `novR` が真なら、両辺が値のとき演算は溢れない -/
theorem novR_sound : ∀ o l r, novR o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b →
    ∃ z, arithInt o a b = some z := by
  intro o l r h ρ a b ha hb
  unfold novR at h
  cases hl : cst l with
  | none => simp [hl] at h
  | some a' =>
      cases hr : cst r with
      | none => simp [hl, hr] at h
      | some b' =>
          simp only [hl, hr] at h
          have e1 := cst_sound ρ l a' hl
          have e2 := cst_sound ρ r b' hr
          rw [ha] at e1; rw [hb] at e2
          cases e1; cases e2
          cases hz : arithInt o a b with
          | none => simp [hz] at h
          | some z => exact ⟨z, rfl⟩

/-- 実際の値域の解析 `novR` を使った `compileS` の保存(仮定は、変数が `!_` でない整数であることだけ) -/
theorem compileS_ok_real (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) :
    ∀ (e : E) (d : Nat) (s : St), e.lits → e.maxVar ≤ base → s.pc = 0 →
      (∀ k < base, s.m k = encode (ρ k)) →
      ∃ s', Steps (compileS novR base d e) s s' ∧ s'.pc = (compileS novR base d e).size ∧
        s'.r 0 = encode (sem ρ e) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ InR (sem ρ e) :=
  compileS_ok novR ρ (fun o l r h => novR_sound o l r h ρ) hρ hvs base

/-- 条件の尾: 値の形から `vi`・`b`・`movz 0` を除き、外れは `fo`(尾の先頭から数えた飛び先)へ飛ぶ -/
def condTail (c : CmpOp) (ml mr : Bool) (fo : Nat) : Array I :=
  let n0 := if ml || mr then 1 else 0
  let gl := if ml then 2 else 0
  let gr := if mr then 2 else 0
  (if ml || mr then #[I.movz 13] else #[])
    ++ (if ml then #[I.cmpR 9 13, I.bc Cond.eq (fo - (n0 + 1))] else #[])
    ++ (if mr then #[I.cmpR 10 13, I.bc Cond.eq (fo - (n0 + gl + 1))] else #[])
    ++ #[I.cmpR 9 10, I.bc (invCond c) (fo - (n0 + gl + gr + 1))]

theorem L_brk (p : Array I) (k : Nat) (c : CmpOp) (t : Nat) (hk : k + 1 < p.size)
    (h0 : p[k] = I.cmpR 9 10) (h1 : p[k+1] = I.bc (invCond c) t)
    (s : St) (hs : s.pc = k) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y) :
    ∃ s', Steps p s s' ∧ s'.m = s.m ∧ (c.holds x.toInt y.toInt = true → s'.pc = k + 2) ∧
      (c.holds x.toInt y.toInt = false → s'.pc = k + 1 + t) := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step (I.cmpR 9 10) s := ⟨_, rfl⟩
  have e1 : s1 = ({ s with pc := s.pc + 1 } : St).flagsSub x y := by simp [hs1, step, h9, h10]
  have e2 : s1.pc = k + 1 := by simp [e1, hs]
  have e3 : s1.m = s.m := by simp [e1]
  have e4 : (invCond c).holds s1 = !(c.holds x.toInt y.toInt) := by rw [e1]; exact inv_holds c _ x y
  have hp1 : p[s1.pc]'(by omega) = I.bc (invCond c) t := by
    have : s1.pc = k + 1 := e2
    simp only [this]; exact h1
  have ebt : (invCond c).holds s1 = true → step (I.bc (invCond c) t) s1 = { s1 with pc := s1.pc + t } := by
    intro h; simp [step, h]
  have ebf : (invCond c).holds s1 = false → step (I.bc (invCond c) t) s1 = { s1 with pc := s1.pc + 1 } := by
    intro h; simp [step, h]
  refine ⟨step (I.bc (invCond c) t) s1, ?_, ?_, ?_, ?_⟩
  · exact Steps.go _ (by omega) (by simp only [hs]; exact h0)
      (by rw [← hs1]; exact Steps.go _ (by omega) hp1 (Steps.refl _))
  · by_cases h : (invCond c).holds s1 = true
    · rw [ebt h]; simp [e3]
    · rw [ebf (by simpa using h)]; simp [e3]
  · intro hc; rw [ebf (by rw [e4, hc]; rfl)]; simp [e2]
  · intro hc; rw [ebt (by rw [e4, hc]; rfl)]; simp [e2]

theorem isSome_cmpSem (c : CmpOp) (a b : Int) : (cmpSem c (some a) (some b)).isSome = c.holds a b := by
  simp only [cmpSem]; split <;> simp_all

theorem condTail_ok (c : CmpOp) (ml mr : Bool) (fo : Nat) (hfo : (condTail c ml mr fo).size ≤ fo)
    (s : St) (hs : s.pc = 0) (x y : W) (h9 : s.r 9 = x) (h10 : s.r 10 = y)
    (hx : ml = false → x ≠ NICHE) (hy : mr = false → y ≠ NICHE) :
    ∃ s', Steps (condTail c ml mr fo) s s' ∧
      ((cmpSem c (decode x) (decode y)).isSome = true → s'.pc = (condTail c ml mr fo).size) ∧
      ((cmpSem c (decode x) (decode y)).isSome = false → s'.pc = fo) ∧ s'.m = s.m := by
  cases ml <;> cases mr
  · have E : condTail c false false fo = #[I.cmpR 9 10, I.bc (invCond c) (fo - 1)] := rfl
    obtain ⟨s', h1, m1, t1, t2⟩ := L_brk (condTail c false false fo) 0 c (fo - 1) (by simp [E]) (by simp [E]) (by simp [E])
      s hs x y h9 h10
    have dx := decode_ne x (hx rfl); have dy := decode_ne y (hy rfl)
    refine ⟨s', h1, ?_, ?_, m1⟩
    · intro h; rw [dx, dy, isSome_cmpSem] at h; have := t1 h; simpa [E] using this
    · intro h; rw [dx, dy, isSome_cmpSem] at h; have := t2 h; simp [E] at hfo; omega
  · have E : condTail c false true fo = #[I.movz 13, I.cmpR 10 13, I.bc Cond.eq (fo - 2), I.cmpR 9 10, I.bc (invCond c) (fo - 4)] := rfl
    have hsz : (condTail c false true fo).size = 5 := by rw [E]; rfl
    have hf5 : 5 ≤ fo := by omega
    obtain ⟨s1, h1, p1, r1, o1, m1⟩ := L_movz13 (condTail c false true fo) (by simp [E]) (by simp [E]) s hs
    obtain ⟨s2, h2, m2, r2, g1, g2⟩ := L_guard (condTail c false true fo) 1 10 (fo - 2) (by simp [E]) (by simp [E]) (by simp [E])
      s1 p1 y (by rw [o1 10 (by omega), h10]) r1
    by_cases hy0 : y = NICHE
    · have pc2 := g1 hy0
      refine ⟨s2, h1.trans h2, ?_, ?_, by rw [m2, m1]⟩
      · intro h; rw [hy0, decode_nich] at h; simp [cmpSem] at h
      · intro _; omega
    · have pc2 := g2 hy0
      have e9 : s2.r 9 = x := by rw [r2, o1 9 (by omega), h9]
      have e10 : s2.r 10 = y := by rw [r2, o1 10 (by omega), h10]
      obtain ⟨s3, h3, m3, t1, t2⟩ := L_brk (condTail c false true fo) 3 c (fo - 4) (by simp [E]) (by simp [E]) (by simp [E])
        s2 (by omega) x y e9 e10
      have dx := decode_ne x (hx rfl); have dy := decode_ne y hy0
      refine ⟨s3, h1.trans (h2.trans h3), ?_, ?_, by rw [m3, m2, m1]⟩
      · intro h; rw [dx, dy, isSome_cmpSem] at h; have := t1 h; omega
      · intro h; rw [dx, dy, isSome_cmpSem] at h; have := t2 h; omega
  · have E : condTail c true false fo = #[I.movz 13, I.cmpR 9 13, I.bc Cond.eq (fo - 2), I.cmpR 9 10, I.bc (invCond c) (fo - 4)] := rfl
    have hsz : (condTail c true false fo).size = 5 := by rw [E]; rfl
    have hf5 : 5 ≤ fo := by omega
    obtain ⟨s1, h1, p1, r1, o1, m1⟩ := L_movz13 (condTail c true false fo) (by simp [E]) (by simp [E]) s hs
    obtain ⟨s2, h2, m2, r2, g1, g2⟩ := L_guard (condTail c true false fo) 1 9 (fo - 2) (by simp [E]) (by simp [E]) (by simp [E])
      s1 p1 x (by rw [o1 9 (by omega), h9]) r1
    by_cases hx0 : x = NICHE
    · have pc2 := g1 hx0
      refine ⟨s2, h1.trans h2, ?_, ?_, by rw [m2, m1]⟩
      · intro h; rw [hx0, decode_nich] at h; simp [cmpSem] at h
      · intro _; omega
    · have pc2 := g2 hx0
      have e9 : s2.r 9 = x := by rw [r2, o1 9 (by omega), h9]
      have e10 : s2.r 10 = y := by rw [r2, o1 10 (by omega), h10]
      obtain ⟨s3, h3, m3, t1, t2⟩ := L_brk (condTail c true false fo) 3 c (fo - 4) (by simp [E]) (by simp [E]) (by simp [E])
        s2 (by omega) x y e9 e10
      have dx := decode_ne x hx0; have dy := decode_ne y (hy rfl)
      refine ⟨s3, h1.trans (h2.trans h3), ?_, ?_, by rw [m3, m2, m1]⟩
      · intro h; rw [dx, dy, isSome_cmpSem] at h; have := t1 h; omega
      · intro h; rw [dx, dy, isSome_cmpSem] at h; have := t2 h; omega
  · have E : condTail c true true fo = #[I.movz 13, I.cmpR 9 13, I.bc Cond.eq (fo - 2), I.cmpR 10 13, I.bc Cond.eq (fo - 4), I.cmpR 9 10, I.bc (invCond c) (fo - 6)] := rfl
    have hsz : (condTail c true true fo).size = 7 := by rw [E]; rfl
    have hf5 : 7 ≤ fo := by omega
    obtain ⟨s1, h1, p1, r1, o1, m1⟩ := L_movz13 (condTail c true true fo) (by simp [E]) (by simp [E]) s hs
    obtain ⟨s2, h2, m2, r2, g1, g2⟩ := L_guard (condTail c true true fo) 1 9 (fo - 2) (by simp [E]) (by simp [E]) (by simp [E])
      s1 p1 x (by rw [o1 9 (by omega), h9]) r1
    by_cases hx0 : x = NICHE
    · have pc2 := g1 hx0
      refine ⟨s2, h1.trans h2, ?_, ?_, by rw [m2, m1]⟩
      · intro h; rw [hx0, decode_nich] at h; simp [cmpSem] at h
      · intro _; omega
    · have pc2 := g2 hx0
      have r13 : s2.r 13 = NICHE := by rw [r2]; exact r1
      obtain ⟨s4, h4, m4, r4, g3, g4⟩ := L_guard (condTail c true true fo) 3 10 (fo - 4) (by simp [E]) (by simp [E]) (by simp [E])
        s2 (by omega) y (by rw [r2, o1 10 (by omega), h10]) r13
      by_cases hy0 : y = NICHE
      · have pc4 := g3 hy0
        refine ⟨s4, h1.trans (h2.trans h4), ?_, ?_, by rw [m4, m2, m1]⟩
        · intro h; rw [hy0, decode_nich] at h; simp [cmpSem] at h
        · intro _; omega
      · have pc4 := g4 hy0
        have e9 : s4.r 9 = x := by rw [r4, r2, o1 9 (by omega), h9]
        have e10 : s4.r 10 = y := by rw [r4, r2, o1 10 (by omega), h10]
        obtain ⟨s5, h5, m5, t1, t2⟩ := L_brk (condTail c true true fo) 5 c (fo - 6) (by simp [E]) (by simp [E]) (by simp [E])
          s4 (by omega) x y e9 e10
        have dx := decode_ne x hx0; have dy := decode_ne y hy0
        refine ⟨s5, h1.trans (h2.trans (h4.trans h5)), ?_, ?_, by rw [m5, m4, m2, m1]⟩
        · intro h; rw [dx, dy, isSome_cmpSem] at h; have := t1 h; omega
        · intro h; rw [dx, dy, isSome_cmpSem] at h; have := t2 h; omega


/-! ### 条件(`false_label`)-/

def cmpPre (nov : AOp → E → E → Bool) (base d : Nat) (l r : E) : Array I :=
  opB (simpleR l) (compileS nov base d l) (base + d)
    ++ opB (simpleR r) (compileS nov base (if simpleR l = true then d else d + 1) r)
      (base + (if simpleR l = true then d else d + 1))
    ++ #[ldOp l 9 (base + d), ldOp r 10 (base + (if simpleR l = true then d else d + 1))]

theorem compileS_cmp (nov : AOp → E → E → Bool) (base d : Nat) (c : CmpOp) (l r : E) :
    compileS nov base d (.cmp c l r) = cmpPre nov base d l r ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d)) := by
  simp [compileS, cmpPre]

theorem cmpPre_ok (nov : AOp → E → E → Bool)
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) (c : CmpOp) (l r : E)
    (ihl : ∀ (d : Nat) (s : St), l.lits → l.maxVar ≤ base → s.pc = 0 → (∀ k < base, s.m k = encode (ρ k)) →
      ∃ s', Steps (compileS nov base d l) s s' ∧ s'.pc = (compileS nov base d l).size ∧
        s'.r 0 = encode (sem ρ l) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ InR (sem ρ l))
    (ihr : ∀ (d : Nat) (s : St), r.lits → r.maxVar ≤ base → s.pc = 0 → (∀ k < base, s.m k = encode (ρ k)) →
      ∃ s', Steps (compileS nov base d r) s s' ∧ s'.pc = (compileS nov base d r).size ∧
        s'.r 0 = encode (sem ρ r) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ InR (sem ρ r))
    (d : Nat) (s : St) (hl : (E.cmp c l r).lits) (hv : (E.cmp c l r).maxVar ≤ base) (hs : s.pc = 0)
    (hm : ∀ k < base, s.m k = encode (ρ k)) :
    ∃ u : St, Steps (cmpPre nov base d l r) s u ∧ u.pc = (cmpPre nov base d l r).size ∧
      u.r 9 = encode (sem ρ l) ∧ u.r 10 = encode (sem ρ r) ∧ (∀ k < base, u.m k = encode (ρ k)) ∧
      (∀ j < base + d, u.m j = s.m j) ∧ (simpleR l = false → u.m (base + d) = encode (sem ρ l)) := by
    obtain ⟨hll, hlr⟩ := hl
    have hv1 : l.maxVar ≤ base := by simp only [E.maxVar] at hv; omega
    have hv2 : r.maxVar ≤ base := by simp only [E.maxVar] at hv; omega
    have hl_in : InR (sem ρ l) := sem_inR ρ hρ l hll
    have hr_in : InR (sem ρ r) := sem_inR ρ hρ r hlr
    -- 左の用意
    obtain ⟨sA, hA, pA, mA, eA⟩ := opB_ok nov ρ hρ base d l hll (fun t ht hmt => ihl d t hll hv1 ht hmt) s hs hm
    -- 右の用意
    obtain ⟨sB, hB, pB, mB, eB⟩ := opB_ok nov ρ hρ base (if simpleR l = true then d else d + 1) r hlr
      (fun t ht hmt => ihr _ t hlr hv2 ht hmt) { sA with pc := 0 } rfl (by
        intro k hk; show sA.m k = _; rw [mA k (by omega)]; exact hm k hk)
    have hAB := Steps.append' hA pA hB pB
    let tB : St := { sB with pc := (opB (simpleR l) (compileS nov base d l) (base + d)
      ++ opB (simpleR r) (compileS nov base (if simpleR l = true then d else d + 1) r)
        (base + (if simpleR l = true then d else d + 1))).size }
    -- 枠の中身
    have hmB : ∀ k < base, tB.m k = encode (ρ k) := by
      intro k hk
      show sB.m k = _
      rw [mB k (by split <;> omega)]; show sA.m k = _; rw [mA k (by omega)]; exact hm k hk
    have hslotL : simpleR l = false → tB.m (base + d) = encode (sem ρ l) := by
      intro hf
      show sB.m (base + d) = _
      have hd1 : (if simpleR l = true then d else d + 1) = d + 1 := by simp [hf]
      rw [mB (base + d) (by rw [hd1]; omega)]
      exact eA hf
    have hslotR : simpleR r = false → tB.m (base + (if simpleR l = true then d else d + 1)) = encode (sem ρ r) := by
      intro hf; exact eB hf
    -- 二つの取り出し
    have eq9 := ldOp_eq ρ base l 9 (base + d) hll hv1 { tB with pc := 0 } hmB hslotL
    let u1 : St := step (ldOp l 9 (base + d)) { tB with pc := 0 }
    have hu1 : u1 = ({ { tB with pc := 0 } with pc := 0 + 1 } : St).set 9 (encode (sem ρ l)) := eq9
    have hmu1 : ∀ k < base, u1.m k = encode (ρ k) := by
      intro k hk; rw [hu1]; simpa using hmB k hk
    have hslotR1 : simpleR r = false → ({ u1 with pc := 0 } : St).m (base + (if simpleR l = true then d else d + 1)) = encode (sem ρ r) := by
      intro hf; rw [hu1]; simpa using hslotR hf
    have eq10 := ldOp_eq ρ base r 10 (base + (if simpleR l = true then d else d + 1)) hlr hv2 { u1 with pc := 0 }
      (by intro k hk; exact hmu1 k hk) hslotR1
    let u2 : St := step (ldOp r 10 (base + (if simpleR l = true then d else d + 1))) { u1 with pc := 0 }
    have hu2 : u2 = ({ { u1 with pc := 0 } with pc := 0 + 1 } : St).set 10 (encode (sem ρ r)) := eq10
    have h4 : Steps #[ldOp l 9 (base + d), ldOp r 10 (base + (if simpleR l = true then d else d + 1))]
        { tB with pc := 0 } { u2 with pc := 2 } := by
      have := Steps.append' (single (ldOp l 9 (base + d)) { tB with pc := 0 } rfl) (by show u1.pc = 1; rw [hu1]; rfl)
        (single (ldOp r 10 (base + (if simpleR l = true then d else d + 1))) { u1 with pc := 0 } rfl) (by show u2.pc = 1; rw [hu2]; rfl)
      simpa using this
    have hABC := Steps.append' hAB (by simp [tB]) h4 (by simp [hu2])
    refine ⟨{ u2 with pc := (cmpPre nov base d l r).size }, hABC, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hu2, hu1, St.set]
    · simp [hu2, St.set]
    · intro k hk; show u2.m k = _; simp [hu2, hu1, St.set]; exact hmB k hk
    · intro j hj
      show u2.m j = _
      simp [hu2, hu1, St.set]
      show sB.m j = _
      rw [mB j (by split <;> omega)]; show sA.m j = _; exact mA j hj
    · intro hf; show u2.m (base + d) = _; simp [hu2, hu1, St.set]; exact hslotL hf

/-- 条件の式の木: 値の式、`a & b`(両方が成り立つ)、`a | b`(どちらかが成り立つ)。成り立つ = `!_` でない -/
inductive Cn
  | val (e : E)
  | and (a b : Cn)
  | or (a b : Cn)

def ctruth (ρ : Nat → Option Int) : Cn → Bool
  | .val e => (sem ρ e).isSome
  | .and a b => ctruth ρ a && ctruth ρ b
  | .or a b => ctruth ρ a || ctruth ρ b

def Cn.lits : Cn → Prop
  | .val e => e.lits
  | .and a b => a.lits ∧ b.lits
  | .or a b => a.lits ∧ b.lits

def Cn.maxVar : Cn → Nat
  | .val e => e.maxVar
  | .and a b => max a.maxVar b.maxVar
  | .or a b => max a.maxVar b.maxVar

/-- `sign_asm.py` の `gen_cond`: 成り立たなければ(コードの頭から数えて)`fo` へ飛び、成り立てば下へ流れる -/
def compileC (nov : AOp → E → E → Bool) (base : Nat) : Nat → Nat → Cn → Array I
  | d, fo, .val (.cmp c l r) =>
      cmpPre nov base d l r ++ condTail c (mb nov l) (mb nov r) (fo - (cmpPre nov base d l r).size)
  | d, fo, .val e =>
      if mb nov e = true then
        compileS nov base d e ++ #[I.movz 13, I.cmpR 0 13, I.bc Cond.eq (fo - ((compileS nov base d e).size + 2))]
      else compileS nov base d e
  | d, fo, .and a b =>
      compileC nov base d fo a ++ compileC nov base d (fo - (compileC nov base d fo a).size) b
  | d, fo, .or a b =>
      compileC nov base d ((compileC nov base d 0 a).size + 1) a
        ++ #[I.b ((compileC nov base d (fo - ((compileC nov base d ((compileC nov base d 0 a).size + 1) a).size + 1)) b).size + 1)]
        ++ compileC nov base d (fo - ((compileC nov base d ((compileC nov base d 0 a).size + 1) a).size + 1)) b

theorem condTail_size (c : CmpOp) (ml mr : Bool) (fo fo' : Nat) :
    (condTail c ml mr fo).size = (condTail c ml mr fo').size := by
  cases ml <;> cases mr <;> simp [condTail]

theorem compileC_size (nov : AOp → E → E → Bool) (base : Nat) :
    ∀ (cn : Cn) (d fo fo' : Nat), (compileC nov base d fo cn).size = (compileC nov base d fo' cn).size
  | .val e, d, fo, fo' => by
      cases e with
      | cmp c l r =>
          simp only [compileC, Array.size_append]
          rw [condTail_size c _ _ (fo - _) (fo' - _)]
      | call1 f a => simp only [compileC]; split <;> simp
      | call2 f a b => simp only [compileC]; split <;> simp
      | anil => first | (intro hh; exact hh.elim) | (simp only [compileC]; split <;> simp)
      | acons x y => simp only [compileC]; split <;> simp
      | callN f1 x => simp only [compileC]; split <;> simp
      | lit n => simp only [compileC]; split <;> simp
      | var k => simp only [compileC]; split <;> simp
      | op o l r => simp only [compileC]; split <;> simp
      | neg e => simp only [compileC]; split <;> simp
  | .and a b, d, fo, fo' => by
      have h1 := compileC_size nov base a d fo fo'
      have h2 := compileC_size nov base b d (fo - (compileC nov base d fo' a).size) (fo' - (compileC nov base d fo' a).size)
      simp only [compileC, Array.size_append]
      rw [h1, h2]
  | .or a b, d, fo, fo' => by
      have h2 := compileC_size nov base b d (fo - ((compileC nov base d ((compileC nov base d 0 a).size + 1) a).size + 1))
        (fo' - ((compileC nov base d ((compileC nov base d 0 a).size + 1) a).size + 1))
      simp only [compileC, Array.size_append, Array.size_singleton]
      rw [h2]

theorem compileC_val (nov : AOp → E → E → Bool) (base d fo : Nat) (e : E) (hnc : ∀ c l r, e ≠ E.cmp c l r) :
    compileC nov base d fo (.val e) =
      if mb nov e = true then
        compileS nov base d e ++ #[I.movz 13, I.cmpR 0 13, I.bc Cond.eq (fo - ((compileS nov base d e).size + 2))]
      else compileS nov base d e := by
  cases e with
  | cmp c l r => exact absurd rfl (hnc c l r)
  | call1 f a => simp [compileC]
  | call2 f a b => simp [compileC]
  | anil => first | (intro hh; exact hh.elim) | (simp [compileC])
  | acons x y => simp [compileC]
  | callN f1 x => simp [compileC]
  | lit n => simp [compileC]
  | var k => simp [compileC]
  | op o l r => simp [compileC]
  | neg e => simp [compileC]

theorem compileC_ok (nov : AOp → E → E → Bool)
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) :
    ∀ (cn : Cn) (d fo : Nat) (s : St), cn.lits → cn.maxVar ≤ base → s.pc = 0 →
      (∀ k < base, s.m k = encode (ρ k)) → (compileC nov base d fo cn).size ≤ fo →
      ∃ s', Steps (compileC nov base d fo cn) s s' ∧
        (ctruth ρ cn = true → s'.pc = (compileC nov base d fo cn).size) ∧
        (ctruth ρ cn = false → s'.pc = fo) ∧ (∀ j < base + d, s'.m j = s.m j) := by
  intro cn
  induction cn with
  | val e =>
      intro d fo s hl hv hs hm hfo
      by_cases hc : ∃ c l r, e = E.cmp c l r
      · obtain ⟨c, l, r, rfl⟩ := hc
        obtain ⟨hll, hlr⟩ := hl
        have hv1 : l.maxVar ≤ base := by simp only [Cn.maxVar, E.maxVar] at hv; omega
        have hv2 : r.maxVar ≤ base := by simp only [Cn.maxVar, E.maxVar] at hv; omega
        have hl_in : InR (sem ρ l) := sem_inR ρ hρ l hll
        have hr_in : InR (sem ρ r) := sem_inR ρ hρ r hlr
        obtain ⟨u, hu, pu, r9, r10, mk, mj, _⟩ := cmpPre_ok nov ρ hnov hρ hvs base c l r
          (fun d s h1 h2 h3 h4 => compileS_ok nov ρ hnov hρ hvs base l d s h1 h2 h3 h4)
          (fun d s h1 h2 h3 h4 => compileS_ok nov ρ hnov hρ hvs base r d s h1 h2 h3 h4)
          d s ⟨hll, hlr⟩ (by simpa [Cn.maxVar] using hv) hs hm
        have hfo' : (condTail c (mb nov l) (mb nov r) (fo - (cmpPre nov base d l r).size)).size
            ≤ fo - (cmpPre nov base d l r).size := by
          simp only [compileC, Array.size_append] at hfo; omega
        obtain ⟨sT, hT, t1, t2, mT⟩ := condTail_ok c (mb nov l) (mb nov r) (fo - (cmpPre nov base d l r).size) hfo'
          { u with pc := 0 } rfl (encode (sem ρ l)) (encode (sem ρ r)) r9 r10
          (fun hf => by
            obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs l hll hf
            rw [hz]; exact encode_ne_niche z (hz ▸ hl_in))
          (fun hf => by
            obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs r hlr hf
            rw [hz]; exact encode_ne_niche z (hz ▸ hr_in))
        have hA := Steps.append hu pu hT
        have hsz : (compileC nov base d fo (.val (E.cmp c l r))).size
            = (cmpPre nov base d l r).size + (condTail c (mb nov l) (mb nov r) (fo - (cmpPre nov base d l r).size)).size := by
          simp [compileC]
        have hct : ctruth ρ (.val (E.cmp c l r)) = (cmpSem c (decode (encode (sem ρ l))) (decode (encode (sem ρ r)))).isSome := by
          rw [decode_encode _ hl_in, decode_encode _ hr_in]; rfl
        refine ⟨{ sT with pc := sT.pc + (cmpPre nov base d l r).size }, ?_, ?_, ?_, ?_⟩
        · simpa [compileC] using hA
        · intro h; rw [hct] at h; have := t1 h; simp only []; omega
        · intro h; rw [hct] at h; have := t2 h; simp only []; omega
        · intro j hj; show sT.m j = s.m j; rw [mT]; exact mj j hj
      · have hnc : ∀ c l r, e ≠ E.cmp c l r := fun c l r h => hc ⟨c, l, r, h⟩
        rw [compileC_val nov base d fo e hnc] at hfo ⊢
        obtain ⟨s1, h1, p1, r1, m1, i1⟩ := compileS_ok nov ρ hnov hρ hvs base e d s hl hv hs hm
        by_cases hmb : mb nov e = true
        · simp only [hmb, if_true] at hfo ⊢
          have hsz : (compileS nov base d e ++ #[I.movz 13, I.cmpR 0 13, I.bc Cond.eq (fo - ((compileS nov base d e).size + 2))]).size
              = (compileS nov base d e).size + 3 := by simp
          obtain ⟨s2, h2, p2, q2, o2, m2⟩ := L_movz13 #[I.movz 13, I.cmpR 0 13, I.bc Cond.eq (fo - ((compileS nov base d e).size + 2))] (by simp) (by simp) { s1 with pc := 0 } rfl
          obtain ⟨s3, h3, m3, r3, g1, g2⟩ := L_guard #[I.movz 13, I.cmpR 0 13, I.bc Cond.eq (fo - ((compileS nov base d e).size + 2))] 1 0 (fo - ((compileS nov base d e).size + 2)) (by simp) (by simp) (by simp)
            s2 p2 (encode (sem ρ e)) (by rw [o2 0 (by omega)]; exact r1) q2
          have hA := Steps.append h1 p1 (h2.trans h3)
          refine ⟨{ s3 with pc := s3.pc + (compileS nov base d e).size }, hA, ?_, ?_, ?_⟩
          · intro ht
            have hne : encode (sem ρ e) ≠ NICHE := by
              cases hse : sem ρ e with
              | none => simp [ctruth, hse] at ht
              | some z => exact encode_ne_niche z (hse ▸ i1)
            have := g2 hne; simp only []; omega
          · intro hf
            have hn : sem ρ e = none := by simpa [ctruth] using hf
            have := g1 (by rw [hn]; rfl); simp only []; omega
          · intro j hj; show s3.m j = s.m j; rw [m3, m2]; exact m1 j hj
        · have hmb' : mb nov e = false := by simpa using hmb
          simp only [hmb', Bool.false_eq_true, if_false] at hfo ⊢
          obtain ⟨z, hz⟩ := mb_sound nov ρ hnov hρ hvs e hl hmb'
          refine ⟨s1, h1, fun _ => p1, fun hf => by simp [ctruth, hz] at hf, m1⟩
  | and a b iha ihb =>
      intro d fo s hl hv hs hm hfo
      obtain ⟨hla, hlb⟩ := hl
      have hva : a.maxVar ≤ base := by simp only [Cn.maxVar] at hv; omega
      have hvb : b.maxVar ≤ base := by simp only [Cn.maxVar] at hv; omega
      have hsz : (compileC nov base d fo (.and a b)).size
          = (compileC nov base d fo a).size + (compileC nov base d (fo - (compileC nov base d fo a).size) b).size := by
        simp [compileC]
      obtain ⟨sA, hA, tA, fA, mA⟩ := iha d fo s hla hva hs hm (by omega)
      by_cases hta : ctruth ρ a = true
      · have pA := tA hta
        obtain ⟨sB, hB, tB, fB, mB⟩ := ihb d (fo - (compileC nov base d fo a).size) { sA with pc := 0 } hlb hvb rfl
          (by intro k hk; show sA.m k = _; rw [mA k (by omega)]; exact hm k hk) (by omega)
        have hAB := Steps.append hA pA hB
        refine ⟨{ sB with pc := sB.pc + (compileC nov base d fo a).size }, by simpa [compileC] using hAB, ?_, ?_, ?_⟩
        · intro h
          have hb : ctruth ρ b = true := by simpa [ctruth, hta] using h
          have := tB hb; simp only []; omega
        · intro h
          have hb : ctruth ρ b = false := by simpa [ctruth, hta] using h
          have := fB hb; simp only []; omega
        · intro j hj; show sB.m j = s.m j; rw [mB j hj]; show sA.m j = _; exact mA j hj
      · have hta' : ctruth ρ a = false := by simpa using hta
        have pA := fA hta'
        refine ⟨sA, by simpa [compileC] using hA.left (compileC nov base d (fo - (compileC nov base d fo a).size) b), ?_, ?_, mA⟩
        · intro h; simp [ctruth, hta'] at h
        · intro _; exact pA
  | or a b iha ihb =>
      intro d fo s hl hv hs hm hfo
      obtain ⟨hla, hlb⟩ := hl
      have hva : a.maxVar ≤ base := by simp only [Cn.maxVar] at hv; omega
      have hvb : b.maxVar ≤ base := by simp only [Cn.maxVar] at hv; omega
      obtain ⟨la, hla_def⟩ : ∃ la, la = (compileC nov base d 0 a).size + 1 := ⟨_, rfl⟩
      obtain ⟨fb, hfb⟩ : ∃ fb, fb = fo - ((compileC nov base d la a).size + 1) := ⟨_, rfl⟩
      have hdef : compileC nov base d fo (.or a b) =
          (compileC nov base d la a ++ #[I.b ((compileC nov base d fb b).size + 1)]) ++ compileC nov base d fb b := by
        simp only [compileC]; rw [← hla_def, ← hfb]
      have hSA : (compileC nov base d la a).size + 1 = la := by
        have := compileC_size nov base a d la 0
        omega
      rw [hdef] at hfo ⊢
      simp only [Array.size_append, Array.size_singleton] at hfo
      obtain ⟨sA, hA, tA, fA, mA⟩ := iha d la s hla hva hs hm (by omega)
      by_cases hta : ctruth ρ a = true
      · have pA := tA hta
        let s2 : St := step (I.b ((compileC nov base d fb b).size + 1)) { sA with pc := 0 }
        have h2 : Steps (compileC nov base d la a ++ #[I.b ((compileC nov base d fb b).size + 1)]) s
            { s2 with pc := s2.pc + (compileC nov base d la a).size } :=
          Steps.append hA pA (single _ _ rfl)
        have hpc2 : s2.pc = (compileC nov base d fb b).size + 1 := by simp [s2, step]
        refine ⟨{ s2 with pc := s2.pc + (compileC nov base d la a).size }, h2.left _, ?_, ?_, ?_⟩
        · intro _; show s2.pc + (compileC nov base d la a).size = _; simp only [Array.size_append, Array.size_singleton]; omega
        · intro h; simp [ctruth, hta] at h
        · intro j hj; show s2.m j = s.m j; simp [s2, step]; exact mA j hj
      · have hta' : ctruth ρ a = false := by simpa using hta
        have pA := fA hta'
        have h1 : Steps (compileC nov base d la a ++ #[I.b ((compileC nov base d fb b).size + 1)]) s sA := hA.left _
        obtain ⟨sB, hB, tB, fB, mB⟩ := ihb d fb { sA with pc := 0 } hlb hvb rfl
          (by intro k hk; show sA.m k = _; rw [mA k (by omega)]; exact hm k hk) (by omega)
        have hAB := Steps.append h1 (by simp; omega) hB
        refine ⟨{ sB with pc := sB.pc + (compileC nov base d la a ++ #[I.b ((compileC nov base d fb b).size + 1)]).size }, hAB, ?_, ?_, ?_⟩
        · intro h
          have hb : ctruth ρ b = true := by simpa [ctruth, hta'] using h
          have := tB hb; simp only [Array.size_append, Array.size_singleton] at this ⊢; omega
        · intro h
          have hb : ctruth ρ b = false := by simpa [ctruth, hta'] using h
          have := fB hb; simp only [Array.size_append, Array.size_singleton] at this ⊢; omega
        · intro j hj; show sB.m j = s.m j; rw [mB j hj]; show sA.m j = _; exact mA j hj

/-- 行の並び: `cond : value` を順に、最後に既定の行(あれば)。全部外れて既定が無ければ `!_` -/
inductive Rows
  | nil
  | dflt (e : E)
  | row (c : Cn) (v : E) (rest : Rows)

/-- 行の意味: 条件の成り立った最初の行の値が、`!_` でも答え(2026-12-31 の決め)。どの行も当たらなければ `!_` -/
def rowsSem (ρ : Nat → Option Int) : Rows → Option Int
  | .nil => none
  | .dflt e => sem ρ e
  | .row c v rest => if ctruth ρ c then sem ρ v else rowsSem ρ rest

def Rows.lits : Rows → Prop
  | .nil => True
  | .dflt e => e.lits
  | .row c v rest => c.lits ∧ v.lits ∧ rest.lits

def Rows.maxVar : Rows → Nat
  | .nil => 0
  | .dflt e => e.maxVar
  | .row c v rest => max c.maxVar (max v.maxVar rest.maxVar)

/-! ### 枝の文脈の範囲(今の処理系の `range_of`・`cond_ranges`・`side_range`・`row_ranges`)

今の処理系は、`!_` になりうるかの見積もり(`Program.maybe`)で、`+ - *` の答えの範囲が分かれば溢れないと見る。
範囲は、字面と、仮引数の範囲の文脈 `Γ`(枝の条件で絞った物)から求める。ここでは文脈を `Ctx`、式の範囲を `rng`、
溢れない演算の判定を `novG Γ` とし、文脈が今の環境と合っていれば(`GSound`)、`novG Γ` が `compileS_ok` などの前提 `hnov` を満たすことを示す。 -/

abbrev Ctx := Nat → Option (Int × Int)

/-- 文脈が今の環境と合う: 範囲の付いた変数は値を持ち、値はその範囲の中 -/
def GSound (ρ : Nat → Option Int) (Γ : Ctx) : Prop :=
  ∀ k lo hi, Γ k = some (lo, hi) → ∃ z, ρ k = some z ∧ lo ≤ z ∧ z ≤ hi

def inRng (p : Int × Int) : Option (Int × Int) := if -M ≤ p.1 ∧ p.2 ≤ M then some p else none

theorem inRng_some (p q : Int × Int) (h : inRng p = some q) : q = p ∧ -M ≤ p.1 ∧ p.2 ≤ M := by
  unfold inRng at h; split at h
  · rename_i hin; cases h; exact ⟨rfl, hin⟩
  · cases h

def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

theorem tdiv_mono_num (n x1 x2 : Int) (hn : 0 < n) (h : x1 ≤ x2) : x1.tdiv n ≤ x2.tdiv n := by
  rcases Int.le_total 0 x1 with h1 | h1
  · rw [Int.tdiv_eq_ediv_of_nonneg h1, Int.tdiv_eq_ediv_of_nonneg (by omega)]; exact Int.ediv_le_ediv hn h
  · rcases Int.le_total 0 x2 with h2 | h2
    · have a := Int.tdiv_nonneg (a := -x1) (b := n) (by omega) (by omega)
      rw [Int.neg_tdiv] at a
      have b := Int.tdiv_nonneg (a := x2) (b := n) h2 (by omega)
      omega
    · have e1 := Int.neg_tdiv x1 n
      have e2 := Int.neg_tdiv x2 n
      have m : (-x2).tdiv n ≤ (-x1).tdiv n := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
        exact Int.ediv_le_ediv hn (by omega)
      omega

theorem ediv_anti_den (x n1 n2 : Int) (hx : 0 ≤ x) (h1 : 0 < n1) (h12 : n1 ≤ n2) : x / n2 ≤ x / n1 := by
  rw [Int.le_ediv_iff_mul_le h1]
  have q0 : 0 ≤ x / n2 := Int.ediv_nonneg hx (by omega)
  have a := Int.mul_le_mul_of_nonneg_left h12 q0
  have b := Int.ediv_mul_le x (b := n2) (by omega)
  omega

theorem tdiv_mono_den (x n1 n2 : Int) (h1 : 0 < n1) (h12 : n1 ≤ n2) :
    (0 ≤ x → x.tdiv n2 ≤ x.tdiv n1) ∧ (x ≤ 0 → x.tdiv n1 ≤ x.tdiv n2) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [Int.tdiv_eq_ediv_of_nonneg hx, Int.tdiv_eq_ediv_of_nonneg hx]; exact ediv_anti_den x n1 n2 hx h1 h12
  · have e1 := Int.neg_tdiv x n1
    have e2 := Int.neg_tdiv x n2
    have m : (-x).tdiv n2 ≤ (-x).tdiv n1 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
      exact ediv_anti_den (-x) n1 n2 (by omega) h1 h12
    omega

/-- 割る数が正の箱: 商は 4 つの角の間 -/
theorem tdiv_box_pos (x al ah y bl bh : Int) (h1 : al ≤ x) (h2 : x ≤ ah) (h3 : bl ≤ y) (h4 : y ≤ bh) (hb : 0 < bl) :
    min4 (al.tdiv bl) (al.tdiv bh) (ah.tdiv bl) (ah.tdiv bh) ≤ x.tdiv y ∧ x.tdiv y ≤ max4 (al.tdiv bl) (al.tdiv bh) (ah.tdiv bl) (ah.tdiv bh) := by
  have a1 := tdiv_mono_num y al x (by omega) h1
  have a2 := tdiv_mono_num y x ah (by omega) h2
  have c1 := tdiv_mono_den al bl y hb h3
  have c2 := tdiv_mono_den al y bh (by omega) h4
  have d1 := tdiv_mono_den ah bl y hb h3
  have d2 := tdiv_mono_den ah y bh (by omega) h4
  unfold min4 max4
  rcases Int.le_total 0 al with ha | ha <;> rcases Int.le_total 0 ah with hh | hh
  · have := c1.1 ha; have := c2.1 ha; have := d1.1 hh; have := d2.1 hh; omega
  · have := c1.1 ha; have := c2.1 ha; have := d1.2 hh; have := d2.2 hh; omega
  · have := c1.2 ha; have := c2.2 ha; have := d1.1 hh; have := d2.1 hh; omega
  · have := c1.2 ha; have := c2.2 ha; have := d1.2 hh; have := d2.2 hh; omega

theorem tdiv_negd (x y : Int) : x.tdiv y = -(x.tdiv (-y)) := by
  have := Int.tdiv_neg x (-y); rw [Int.neg_neg] at this; omega

/-- 割る数の箱が 0 を含まなければ、商は 4 つの角の間 -/
theorem tdiv_box (x al ah y bl bh : Int) (h1 : al ≤ x) (h2 : x ≤ ah) (h3 : bl ≤ y) (h4 : y ≤ bh) (hz : 0 < bl ∨ bh < 0) :
    min4 (al.tdiv bl) (al.tdiv bh) (ah.tdiv bl) (ah.tdiv bh) ≤ x.tdiv y ∧ x.tdiv y ≤ max4 (al.tdiv bl) (al.tdiv bh) (ah.tdiv bl) (ah.tdiv bh) := by
  rcases hz with hz | hz
  · exact tdiv_box_pos x al ah y bl bh h1 h2 h3 h4 hz
  · have p := tdiv_box_pos x al ah (-y) (-bh) (-bl) h1 h2 (by omega) (by omega) (by omega)
    rw [tdiv_negd x y, tdiv_negd al bl, tdiv_negd al bh, tdiv_negd ah bl, tdiv_negd ah bh]
    unfold min4 max4 at p ⊢
    omega

/-- 余りの範囲(今の処理系の `%` の range_of) -/
theorem tmod_box (x al ah y bl bh : Int) (h1 : al ≤ x) (h2 : x ≤ ah) (h3 : bl ≤ y) (h4 : y ≤ bh) (hz : 0 < bl ∨ bh < 0) :
    let m : Int := ((max bl.natAbs bh.natAbs : Nat) : Int) - 1
    (if al < 0 then max (-m) al else 0) ≤ x.tmod y ∧ x.tmod y ≤ (if ah > 0 then min m ah else 0) := by
  intro m
  have hy0 : y ≠ 0 := by omega
  have hlt : (x.tmod y).natAbs < y.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
  have hle : (x.tmod y).natAbs ≤ x.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  have hyb : y.natAbs ≤ max bl.natAbs bh.natAbs := by omega
  have hpos : 0 ≤ x → 0 ≤ x.tmod y := fun h => Int.tmod_nonneg y h
  have hneg : x ≤ 0 → x.tmod y ≤ 0 := by
    intro h; have := Int.tmod_nonneg (a := -x) y (by omega); rw [Int.neg_tmod] at this; omega
  have hm : (x.tmod y).natAbs ≤ (max bl.natAbs bh.natAbs : Nat) - 1 := by omega
  constructor
  · split <;> rcases Int.le_total 0 x with hx | hx
    · have := hpos hx; omega
    · have := hneg hx; omega
    · have := hpos hx; omega
    · omega
  · split <;> rcases Int.le_total 0 x with hx | hx
    · have := hpos hx; omega
    · have := hneg hx; omega
    · omega
    · have := hneg hx; omega

/-- 式の範囲(`range_of` の `+ - * / %`・符号・字面・名前の部分。`/`・`%` は割る数の範囲が 0 を含まない時だけ) -/
def rng (Γ : Ctx) : E → Option (Int × Int)
  | .lit n => if -M ≤ n ∧ n ≤ M then some (n, n) else none
  | .var k => Γ k
  | .neg e => (rng Γ e).map (fun p => (-p.2, -p.1))
  | .op o l r =>
      match o, rng Γ l, rng Γ r with
      | .add, some a, some b => inRng (a.1 + b.1, a.2 + b.2)
      | .sub, some a, some b => inRng (a.1 - b.2, a.2 - b.1)
      | .mul, some a, some b => inRng (min4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2), max4 (a.1 * b.1) (a.1 * b.2) (a.2 * b.1) (a.2 * b.2))
      | .div, some a, some b =>
          if b.1 ≤ 0 ∧ 0 ≤ b.2 then none
          else inRng (min4 (a.1.tdiv b.1) (a.1.tdiv b.2) (a.2.tdiv b.1) (a.2.tdiv b.2), max4 (a.1.tdiv b.1) (a.1.tdiv b.2) (a.2.tdiv b.1) (a.2.tdiv b.2))
      | .mod, some a, some b =>
          if b.1 ≤ 0 ∧ 0 ≤ b.2 then none
          else inRng (if a.1 < 0 then max (-(((max b.1.natAbs b.2.natAbs : Nat) : Int) - 1)) a.1 else 0,
                      if a.2 > 0 then min (((max b.1.natAbs b.2.natAbs : Nat) : Int) - 1) a.2 else 0)
      | _, _, _ => none
  | _ => none

/-- 必ず値になる演算の判定(`maybe` の `range_of(n) is not None`)。`+ - *` は溢れない、`/ %` は割る数の範囲に 0 が無い -/
def novG (Γ : Ctx) (o : AOp) (l r : E) : Bool :=
  match o with
  | .add | .sub | .mul | .div | .mod => (rng Γ (.op o l r)).isSome

theorem lin_bound (x xl xh y : Int) (h1 : xl ≤ x) (h2 : x ≤ xh) :
    min (xl * y) (xh * y) ≤ x * y ∧ x * y ≤ max (xl * y) (xh * y) := by
  by_cases hy : 0 ≤ y
  · have a := Int.mul_le_mul_of_nonneg_right h1 hy
    have b := Int.mul_le_mul_of_nonneg_right h2 hy
    omega
  · have hy' : y ≤ 0 := by omega
    have a := Int.mul_le_mul_of_nonpos_right h1 hy'
    have b := Int.mul_le_mul_of_nonpos_right h2 hy'
    omega

theorem mul_bounds (a al ah b bl bh : Int) (h1 : al ≤ a) (h2 : a ≤ ah) (h3 : bl ≤ b) (h4 : b ≤ bh) :
    min4 (al * bl) (al * bh) (ah * bl) (ah * bh) ≤ a * b ∧ a * b ≤ max4 (al * bl) (al * bh) (ah * bl) (ah * bh) := by
  have e1 := lin_bound a al ah b h1 h2
  have e2 := lin_bound b bl bh al h3 h4
  have e3 := lin_bound b bl bh ah h3 h4
  rw [Int.mul_comm bl al, Int.mul_comm bh al, Int.mul_comm b al] at e2
  rw [Int.mul_comm bl ah, Int.mul_comm bh ah, Int.mul_comm b ah] at e3
  unfold min4 max4
  omega

theorem rng_sound (ρ : Nat → Option Int) (Γ : Ctx) (hΓ : GSound ρ Γ) :
    ∀ (e : E) (lo hi : Int), rng Γ e = some (lo, hi) → ∃ z, sem ρ e = some z ∧ lo ≤ z ∧ z ≤ hi
  | .lit n, lo, hi, h => by
      simp only [rng] at h
      split at h
      · rename_i hn; simp at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨n, by simp [sem, clamp, hn], Int.le_refl _, Int.le_refl _⟩
      · cases h
  | .var k, lo, hi, h => by simpa [sem] using hΓ k lo hi h
  | .neg e, lo, hi, h => by
      simp only [rng] at h
      cases he : rng Γ e with
      | none => rw [he] at h; cases h
      | some p =>
          rw [he] at h; simp at h
          obtain ⟨z, hz, h1, h2⟩ := rng_sound ρ Γ hΓ e p.1 p.2 he
          exact ⟨-z, by simp [sem, hz], by omega, by omega⟩
  | .op o l r, lo, hi, h => by
      cases hl : rng Γ l with
      | none => cases o <;> simp [rng, hl] at h
      | some a =>
        cases hr : rng Γ r with
        | none => cases o <;> simp [rng, hl, hr] at h
        | some b =>
          obtain ⟨x, hx, hx1, hx2⟩ := rng_sound ρ Γ hΓ l a.1 a.2 hl
          obtain ⟨y, hy, hy1, hy2⟩ := rng_sound ρ Γ hΓ r b.1 b.2 hr
          cases o with
          | add =>
              simp only [rng, hl, hr, inRng] at h; split at h
              · rename_i hin; simp at h; obtain ⟨rfl, rfl⟩ := h
                refine ⟨x + y, ?_, by omega, by omega⟩
                simp only [sem, hx, hy, arith, arithInt, clamp]; rw [if_pos (by omega)]
              · cases h
          | sub =>
              simp only [rng, hl, hr, inRng] at h; split at h
              · rename_i hin; simp at h; obtain ⟨rfl, rfl⟩ := h
                refine ⟨x - y, ?_, by omega, by omega⟩
                simp only [sem, hx, hy, arith, arithInt, clamp]; rw [if_pos (by omega)]
              · cases h
          | mul =>
              simp only [rng, hl, hr, inRng] at h; split at h
              · rename_i hin; simp at h; obtain ⟨rfl, rfl⟩ := h
                have mb := mul_bounds x a.1 a.2 y b.1 b.2 hx1 hx2 hy1 hy2
                refine ⟨x * y, ?_, mb.1, mb.2⟩
                simp only [sem, hx, hy, arith, arithInt, clamp]; rw [if_pos (by omega)]
              · cases h
          | div =>
              simp only [rng, hl, hr] at h
              split at h
              · cases h
              · rename_i hb0
                simp only [inRng] at h; split at h
                · rename_i hin; simp at h; obtain ⟨rfl, rfl⟩ := h
                  have hz : 0 < b.1 ∨ b.2 < 0 := by omega
                  have bx := tdiv_box x a.1 a.2 y b.1 b.2 hx1 hx2 hy1 hy2 hz
                  have hy0 : y ≠ 0 := by omega
                  refine ⟨x.tdiv y, ?_, bx.1, bx.2⟩
                  simp only [sem, hx, hy, arith, arithInt, hy0, ite_false, clamp]; rw [if_pos (by omega)]
                · cases h
          | mod =>
              simp only [rng, hl, hr] at h
              split at h
              · cases h
              · rename_i hb0
                obtain ⟨hq, hin⟩ := inRng_some _ _ h
                simp only [Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
                have hz : 0 < b.1 ∨ b.2 < 0 := by omega
                have bx := tmod_box x a.1 a.2 y b.1 b.2 hx1 hx2 hy1 hy2 hz
                simp only at bx
                have hy0 : y ≠ 0 := by omega
                have e : x - x.tdiv y * y = x.tmod y := by rw [Int.tmod_def, Int.mul_comm y]
                refine ⟨x.tmod y, ?_, bx.1, bx.2⟩
                simp only [sem, hx, hy, arith, arithInt, hy0, ite_false, e, clamp]
                rw [if_pos]
                simp only at hin
                constructor <;> omega
  | .cmp _ _ _, _, _, h => by simp [rng] at h
  | .call1 _ _, _, _, h => by simp [rng] at h
  | .call2 _ _ _, _, _, h => by simp [rng] at h
  | .anil, _, _, h => by simp [rng] at h
  | .acons _ _, _, _, h => by simp [rng] at h
  | .callN _ _, _, _, h => by simp [rng] at h

theorem novG_sound (ρ : Nat → Option Int) (Γ : Ctx) (hΓ : GSound ρ Γ) :
    ∀ o l r, novG Γ o l r = true → ∀ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z := by
  intro o l r h a b ha hb
  have hs : (rng Γ (.op o l r)).isSome = true := by cases o <;> simp_all [novG]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨z, hz, _⟩ := rng_sound ρ Γ hΓ (.op o l r) p.1 p.2 hp
  exact ⟨z, by simpa [sem, ha, hb, arith] using hz⟩

/-! #### 条件で絞る(`cond_ranges`・`side_range`) -/

def flipC : CmpOp → CmpOp
  | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le | .eq => .eq

/-- 条件が外れた時の比べ(`=` は分からない) -/
def negC : CmpOp → Option CmpOp
  | .lt => some .ge | .ge => some .lt | .le => some .gt | .gt => some .le | .eq => none

/-- `side_range` の相手の辺 b の範囲。分からなくても、`<`・`>` で b が Int の値なら値域全体 -/
def rbOf (Γ : Ctx) (b : E) (o : CmpOp) (truth : Bool) : Option (Int × Int) :=
  match rng Γ b with
  | some p => some p
  | none => if (o = .lt ∨ o = .gt) ∧ (truth || !mb (novG Γ) b) then some (-M, M) else none

def loOf (cur : Int × Int) (bl : Int) : CmpOp → Int
  | .gt => max cur.1 (bl + 1) | .ge => max cur.1 bl | .eq => max cur.1 bl | _ => cur.1

def hiOf (cur : Int × Int) (bh : Int) : CmpOp → Int
  | .lt => min cur.2 (bh - 1) | .le => min cur.2 bh | .eq => min cur.2 bh | _ => cur.2

/-- `side_range`: 比べ `x_k op b` から分かる x_k の範囲(今の範囲を絞る。空になれば分からないとする) -/
def sideR (Γ : Ctx) (k : Nat) (b : E) (o : CmpOp) (truth : Bool) : Option (Int × Int) :=
  match rbOf Γ b o truth with
  | none => none
  | some rb =>
      let cur := (Γ k).getD (-M, M)
      if loOf cur rb.1 o > hiOf cur rb.2 o then none else some (loOf cur rb.1 o, hiOf cur rb.2 o)

def updC (Γ : Ctx) : Option (Nat × (Int × Int)) → Ctx
  | none => Γ
  | some (k, p) => fun j => if j = k then some p else Γ j

/-- `cond_ranges`: 枝の条件が成り立った(truth)・外れた時の文脈。比べ 1 つ(`x op y`)の形の分。両辺とも、もとの文脈から求めて、右の辺の物が後に勝つ -/
def condUpd1 (Γ : Ctx) (c : Cn) (truth : Bool) : Ctx :=
  match c with
  | .val (.cmp o l r) =>
      match (if truth then some o else negC o) with
      | none => Γ
      | some op =>
          let u1 := match l with | .var k => (sideR Γ k r op truth).map (fun p => (k, p)) | _ => none
          let u2 := match r with | .var k => (sideR Γ k l (flipC op) truth).map (fun p => (k, p)) | _ => none
          updC (updC Γ u1) u2
  | _ => Γ

/-- 2 つの文脈の両方で範囲の分かる名前だけ、範囲を合わせる -/
def hullC (Γ Δ : Ctx) : Ctx := fun k =>
  match Γ k, Δ k with
  | some p, some q => some (min p.1 q.1, max p.2 q.2)
  | _, _ => none

/-- `cond_ranges` の全体: 成り立った `a & b` と外れた `a | b` は両方の絞りを順に、成り立った `a | b` は両方から分かる範囲を合わせる。外れた `a & b` は分からない -/
def condUpd (Γ : Ctx) (c : Cn) (truth : Bool) : Ctx :=
  match c, truth with
  | .val e, t => condUpd1 Γ (.val e) t
  | .and a b, true => condUpd (condUpd Γ a true) b true
  | .and _ _, false => Γ
  | .or a b, false => condUpd (condUpd Γ a false) b false
  | .or a b, true => hullC (condUpd Γ a true) (condUpd Γ b true)

theorem flip_holds (o : CmpOp) (a b : Int) : (flipC o).holds b a = o.holds a b := by
  cases o <;> simp [flipC, CmpOp.holds] <;> omega

theorem neg_holds (o o' : CmpOp) (h : negC o = some o') (a b : Int) (hn : o.holds a b = false) : o'.holds a b = true := by
  cases o <;> simp [negC] at h <;> subst h <;> simp [CmpOp.holds] at hn ⊢ <;> omega

theorem narrow_sound (cur : Int × Int) (bl bh za zb : Int) (o : CmpOp) (h1 : cur.1 ≤ za) (h2 : za ≤ cur.2)
    (h3 : bl ≤ zb) (h4 : zb ≤ bh) (ho : o.holds za zb = true) : loOf cur bl o ≤ za ∧ za ≤ hiOf cur bh o := by
  cases o <;> simp [loOf, hiOf, CmpOp.holds] at ho ⊢ <;> omega

theorem rbOf_sound (Γ : Ctx) (b : E) (o : CmpOp) (truth : Bool) (zb : Int) (hzb : -M ≤ zb ∧ zb ≤ M)
    (hb : ∀ lo hi, rng Γ b = some (lo, hi) → lo ≤ zb ∧ zb ≤ hi) (rb : Int × Int) (h : rbOf Γ b o truth = some rb) :
    rb.1 ≤ zb ∧ zb ≤ rb.2 := by
  unfold rbOf at h
  cases hr : rng Γ b with
  | some p => rw [hr] at h; cases h; exact hb _ _ hr
  | none =>
      rw [hr] at h; simp only at h
      split at h
      · cases h; exact hzb
      · cases h

/-- `sideR` が付ける範囲は、比べが成り立つ値を含む -/
theorem sideR_sound (ρ : Nat → Option Int) (Γ : Ctx) (hΓ : GSound ρ Γ) (k : Nat) (b : E) (o : CmpOp) (truth : Bool)
    (za zb : Int) (hk : ρ k = some za) (hza : -M ≤ za ∧ za ≤ M) (hzb : -M ≤ zb ∧ zb ≤ M)
    (hb : ∀ lo hi, rng Γ b = some (lo, hi) → lo ≤ zb ∧ zb ≤ hi) (ho : o.holds za zb = true)
    (lo hi : Int) (h : sideR Γ k b o truth = some (lo, hi)) : lo ≤ za ∧ za ≤ hi := by
  have hcur : ((Γ k).getD (-M, M)).1 ≤ za ∧ za ≤ ((Γ k).getD (-M, M)).2 := by
    cases hg : Γ k with
    | none => simpa using hza
    | some p =>
        obtain ⟨z, hz, h1, h2⟩ := hΓ k p.1 p.2 hg
        rw [hk] at hz; cases hz; exact ⟨by simpa using h1, by simpa using h2⟩
  unfold sideR at h
  cases hr : rbOf Γ b o truth with
  | none => rw [hr] at h; cases h
  | some rb =>
      rw [hr] at h; simp only at h
      have hrb := rbOf_sound Γ b o truth zb hzb hb rb hr
      have hn := narrow_sound ((Γ k).getD (-M, M)) rb.1 rb.2 za zb o hcur.1 hcur.2 hrb.1 hrb.2 ho
      split at h
      · cases h
      · cases h; exact hn

theorem updC_sound (ρ : Nat → Option Int) (Γ : Ctx) (hΓ : GSound ρ Γ) (u : Option (Nat × (Int × Int)))
    (hu : ∀ k p, u = some (k, p) → ∃ z, ρ k = some z ∧ p.1 ≤ z ∧ z ≤ p.2) : GSound ρ (updC Γ u) := by
  intro j lo hi h
  cases u with
  | none => exact hΓ j lo hi h
  | some kp =>
      obtain ⟨k, p⟩ := kp
      simp only [updC] at h
      by_cases hj : j = k
      · subst hj; simp at h; subst h; exact hu j (lo, hi) rfl
      · rw [if_neg hj] at h; exact hΓ j lo hi h

theorem M_eq : M = 2 ^ 63 - 1 := rfl

/-- 比べ 1 つの条件の真偽が truth なら、絞った文脈も今の環境と合う -/
theorem condUpd1_sound (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (Γ : Ctx) (hΓ : GSound ρ Γ) (c : Cn) (hl : c.lits) (truth : Bool) (ht : ctruth ρ c = truth) :
    GSound ρ (condUpd1 Γ c truth) := by
  match c, hl, ht with
  | .and _ _, _, _ => exact hΓ
  | .or _ _, _, _ => exact hΓ
  | .val e, hl, ht =>
    cases e with
    | cmp o l r =>
      have hll : l.lits := hl.1
      have hrl : r.lits := hl.2
      -- 両辺の値(使う所でだけ要る)
      have semOK : ∀ (x : E), x.lits → ∀ lo hi, rng Γ x = some (lo, hi) → ∃ z, sem ρ x = some z ∧ lo ≤ z ∧ z ≤ hi :=
        fun x _ lo hi h => rng_sound ρ Γ hΓ x lo hi h
      have inR : ∀ (x : E), x.lits → ∀ z, sem ρ x = some z → -M ≤ z ∧ z ≤ M := fun x hx z hz => sem_inR ρ hρ x hx z hz
      -- 比べの両辺が値で、truth の向きの比べ op が成り立つ
      have key : ∀ op, (if truth then some o else negC o) = some op →
          ∀ (x y : E) (op' : CmpOp), x.lits → y.lits →
          ((op' = op ∧ x = l ∧ y = r) ∨ (op' = flipC op ∧ x = r ∧ y = l)) →
          ∀ k, x = .var k → ∀ lo hi, sideR Γ k y op' truth = some (lo, hi) → ∃ z, ρ k = some z ∧ lo ≤ z ∧ z ≤ hi := by
        intro op hop x y op' hx hy hxy k hk lo hi hs
        obtain ⟨za, hza⟩ := hvs k
        -- y の値
        have hyv : ∃ zb, sem ρ y = some zb := by
          cases hry : rng Γ y with
          | some p => obtain ⟨z, hz, _⟩ := semOK y hy p.1 p.2 hry; exact ⟨z, hz⟩
          | none =>
              have hrb : ∃ rb, rbOf Γ y op' truth = some rb := by
                unfold sideR at hs
                cases hq : rbOf Γ y op' truth with
                | none => rw [hq] at hs; cases hs
                | some rb => exact ⟨rb, rfl⟩
              obtain ⟨rb, hrb⟩ := hrb
              unfold rbOf at hrb; rw [hry] at hrb; simp only at hrb
              split at hrb
              · rename_i hc
                cases truth with
                | true =>
                    -- 成り立った比べ: 両辺とも値
                    simp [ctruth, sem] at ht
                    cases hsl : sem ρ l <;> cases hsr : sem ρ r <;> simp_all [cmpSem]
                    all_goals (rcases hxy with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp_all)
                | false =>
                    have hm : mb (novG Γ) y = false := by simpa using hc.2
                    obtain ⟨z, hz⟩ := mb_sound (novG Γ) ρ (novG_sound ρ Γ hΓ) hρ hvs y hy hm
                    exact ⟨z, hz⟩
              · cases hrb
        obtain ⟨zb, hzb⟩ := hyv
        have hxv : sem ρ x = some za := by rw [hk]; simpa [sem] using hza
        -- 比べ op' x y が成り立つ
        have hold : op'.holds za zb = true := by
          have hlr : ∃ al ar, sem ρ l = some al ∧ sem ρ r = some ar ∧ op.holds al ar = true ∧
              ((op' = op ∧ al = za ∧ ar = zb) ∨ (op' = flipC op ∧ ar = za ∧ al = zb)) := by
            rcases hxy with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
            · refine ⟨za, zb, hxv, hzb, ?_, Or.inl ⟨h1, rfl, rfl⟩⟩
              cases truth with
              | true => simp at hop; subst hop; simp [ctruth, sem, hxv, hzb, cmpSem] at ht; simpa using ht
              | false =>
                  simp at hop
                  have hn : o.holds za zb = false := by
                    simp [ctruth, sem, hxv, hzb, cmpSem] at ht; simpa using ht
                  exact neg_holds o op hop za zb hn
            · refine ⟨zb, za, hzb, hxv, ?_, Or.inr ⟨h1, rfl, rfl⟩⟩
              cases truth with
              | true => simp at hop; subst hop; simp [ctruth, sem, hxv, hzb, cmpSem] at ht; simpa using ht
              | false =>
                  simp at hop
                  have hn : o.holds zb za = false := by
                    simp [ctruth, sem, hxv, hzb, cmpSem] at ht; simpa using ht
                  exact neg_holds o op hop zb za hn
          obtain ⟨al, ar, _, _, hh, hc⟩ := hlr
          rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact hh
          · rw [flip_holds]; exact hh
        have hzaR := inR x hx za hxv
        have hzbR := inR y hy zb hzb
        have := sideR_sound ρ Γ hΓ k y op' truth za zb hza hzaR hzbR
          (fun lo hi h => by obtain ⟨z, hz, h1, h2⟩ := semOK y hy lo hi h; rw [hzb] at hz; cases hz; exact ⟨h1, h2⟩) hold lo hi hs
        exact ⟨za, hza, this⟩
      unfold condUpd1
      cases hop : (if truth = true then some o else negC o) with
      | none => simp only [hop]; exact hΓ
      | some op =>
        simp only [hop]
        apply updC_sound ρ _ _ _
        · intro k p hu
          cases r with
          | var k' =>
              simp at hu; obtain ⟨hs, rfl⟩ := hu
              exact key op hop (.var k') l (flipC op) hrl hll (Or.inr ⟨rfl, rfl, rfl⟩) k' rfl p.1 p.2 hs
          | _ => simp at hu
        apply updC_sound ρ _ hΓ
        intro k p hu
        cases l with
        | var k' =>
            simp at hu; obtain ⟨hs, rfl⟩ := hu
            exact key op hop (.var k') r op hll hrl (Or.inl ⟨rfl, rfl, rfl⟩) k' rfl p.1 p.2 hs
        | _ => simp at hu
    | _ => simp [condUpd1]; exact hΓ

theorem hullC_sound (ρ : Nat → Option Int) (Γ Δ : Ctx) (h : GSound ρ Γ ∨ GSound ρ Δ) : GSound ρ (hullC Γ Δ) := by
  intro k lo hi hk
  unfold hullC at hk
  cases h1 : Γ k with
  | none => simp [h1] at hk
  | some p =>
    cases h2 : Δ k with
    | none => simp [h1, h2] at hk
    | some q =>
      simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      rcases h with h | h
      · obtain ⟨z, hz, a, b⟩ := h k p.1 p.2 h1; exact ⟨z, hz, by omega, by omega⟩
      · obtain ⟨z, hz, a, b⟩ := h k q.1 q.2 h2; exact ⟨z, hz, by omega, by omega⟩

/-- 枝の条件の真偽が truth なら、絞った文脈も今の環境と合う(`&`・`|` でつないだ条件を含む) -/
theorem condUpd_sound (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (Γ : Ctx) (hΓ : GSound ρ Γ) (c : Cn) (hl : c.lits) (truth : Bool) (ht : ctruth ρ c = truth) :
    GSound ρ (condUpd Γ c truth) := by
  induction c generalizing Γ truth with
  | val e => simp only [condUpd]; exact condUpd1_sound ρ hρ hvs Γ hΓ _ hl truth ht
  | and a b iha ihb =>
      cases truth with
      | false => simp only [condUpd]; exact hΓ
      | true =>
          simp only [ctruth, Bool.and_eq_true] at ht
          simp only [condUpd]; exact ihb _ (iha Γ hΓ hl.1 true ht.1) hl.2 true ht.2
  | or a b iha ihb =>
      cases truth with
      | false =>
          simp only [ctruth, Bool.or_eq_false_iff] at ht
          simp only [condUpd]; exact ihb _ (iha Γ hΓ hl.1 false ht.1) hl.2 false ht.2
      | true =>
          simp only [ctruth, Bool.or_eq_true] at ht
          simp only [condUpd]
          rcases ht with h | h
          · exact hullC_sound ρ _ _ (Or.inl (iha Γ hΓ hl.1 true h))
          · exact hullC_sound ρ _ _ (Or.inr (ihb Γ hΓ hl.2 true h))

/-- 次の行へ渡す文脈(`row_ranges`): 次の行へ来るのは、前の行の条件が外れた時だけなので、外れた条件で絞る -/
def rowNext (Γ : Ctx) (c : Cn) : Ctx := condUpd Γ c false

/-- `sign_asm.py` の `gen_cases`: 条件が成り立てば値を出して終わりへ(値が `!_` でも、それが答え)、外れれば次の行。
    条件は前の行までの文脈 `Γ`、値はこの行の条件でも絞った文脈で読む(`row_cond`) -/
def compileR (base d : Nat) : Ctx → Rows → Array I
  | _, .nil => #[I.movz 0]
  | Γ, .dflt e => compileS (novG Γ) base d e
  | Γ, .row c v rest =>
      compileC (novG Γ) base d ((compileC (novG Γ) base d 0 c).size + (compileS (novG (condUpd Γ c true)) base d v).size + 1) c
        ++ compileS (novG (condUpd Γ c true)) base d v
        ++ #[I.b ((compileR base d (rowNext Γ c) rest).size + 1)]
        ++ compileR base d (rowNext Γ c) rest

theorem compileR_ok (ρ : Nat → Option Int)
    (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base d : Nat) :
    ∀ (R : Rows) (Γ : Ctx) (s : St), GSound ρ Γ → R.lits → R.maxVar ≤ base → s.pc = 0 →
      (∀ k < base, s.m k = encode (ρ k)) →
      ∃ s', Steps (compileR base d Γ R) s s' ∧ s'.pc = (compileR base d Γ R).size ∧
        s'.r 0 = encode (rowsSem ρ R) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ InR (rowsSem ρ R) := by
  intro R
  induction R with
  | nil =>
      intro Γ s _ _ _ hs _
      refine ⟨step (I.movz 0) s, by simpa [compileR] using single _ s hs, ?_, ?_, ?_, ?_⟩
      · simp [step, St.set, hs, compileR]
      · simp [step, St.set, rowsSem, encode]
      · intro j _; simp [step, St.set]
      · intro z h; simp [rowsSem] at h
  | dflt e =>
      intro Γ s hΓ hl hv hs hm
      obtain ⟨s', h, p, r, m, i⟩ := compileS_ok (novG Γ) ρ (novG_sound ρ Γ hΓ) hρ hvs base e d s hl hv hs hm
      exact ⟨s', by simpa [compileR] using h, by simpa [compileR] using p, r, m, i⟩
  | row c v rest ih =>
      intro Γ s hΓ hl hv hs hm
      obtain ⟨hlc, hlv, hlr⟩ := hl
      have hvc : c.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
      have hvv : v.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
      have hvr : rest.maxVar ≤ base := by simp only [Rows.maxVar] at hv; omega
      -- 文脈: 条件は Γ、値は Γv、次の行は Γn
      obtain ⟨Γv, hΓv⟩ : ∃ Γv, Γv = condUpd Γ c true := ⟨_, rfl⟩
      obtain ⟨Γn, hΓn⟩ : ∃ Γn, Γn = rowNext Γ c := ⟨_, rfl⟩
      obtain ⟨fo, hfo⟩ : ∃ fo, fo = (compileC (novG Γ) base d 0 c).size + (compileS (novG Γv) base d v).size + 1 := ⟨_, rfl⟩
      have hdef : compileR base d Γ (.row c v rest) =
          ((compileC (novG Γ) base d fo c ++ compileS (novG Γv) base d v) ++ #[I.b ((compileR base d Γn rest).size + 1)])
            ++ compileR base d Γn rest := by
        simp only [compileR]; rw [← hΓv, ← hΓn, ← hfo]
      have hCs : (compileC (novG Γ) base d fo c).size = (compileC (novG Γ) base d 0 c).size := compileC_size (novG Γ) base c d fo 0
      obtain ⟨sC, hC, tC, fC, mC⟩ := compileC_ok (novG Γ) ρ (novG_sound ρ Γ hΓ) hρ hvs base c d fo s hlc hvc hs hm (by omega)
      rw [hdef]
      by_cases hct : ctruth ρ c = true
      · have pC := tC hct
        have hGv : GSound ρ Γv := by rw [hΓv]; exact condUpd_sound ρ hρ hvs Γ hΓ c hlc true hct
        obtain ⟨sV, hV, pV, rV, mV, iV⟩ := compileS_ok (novG Γv) ρ (novG_sound ρ Γv hGv) hρ hvs base v d { sC with pc := 0 } hlv hvv rfl
          (by intro k hk; show sC.m k = _; rw [mC k (by omega)]; exact hm k hk)
        have hCV := Steps.append hC pC hV
        let s2 : St := step (I.b ((compileR base d Γn rest).size + 1)) { { sV with pc := sV.pc + (compileC (novG Γ) base d fo c).size } with pc := 0 }
        have h2 : Steps ((compileC (novG Γ) base d fo c ++ compileS (novG Γv) base d v) ++ #[I.b ((compileR base d Γn rest).size + 1)]) s
            { s2 with pc := s2.pc + (compileC (novG Γ) base d fo c ++ compileS (novG Γv) base d v).size } := by
          refine Steps.append hCV (by simp [pV]; omega) (single _ _ rfl)
        refine ⟨{ s2 with pc := s2.pc + (compileC (novG Γ) base d fo c ++ compileS (novG Γv) base d v).size }, h2.left _, ?_, ?_, ?_, ?_⟩
        · show s2.pc + _ = _
          simp only [s2, step, Array.size_append, Array.size_singleton]; omega
        · show s2.r 0 = _
          simp [s2, step, rowsSem, hct]; exact rV
        · intro j hj; show s2.m j = s.m j; simp [s2, step]; rw [mV j hj]; exact mC j hj
        · simp [rowsSem, hct]; exact iV
      · have hcf : ctruth ρ c = false := by simpa using hct
        have pC := fC hcf
        have hGn : GSound ρ Γn := by rw [hΓn]; exact condUpd_sound ρ hρ hvs Γ hΓ c hlc false hcf
        have h1 : Steps ((compileC (novG Γ) base d fo c ++ compileS (novG Γv) base d v) ++ #[I.b ((compileR base d Γn rest).size + 1)]) s sC :=
          (hC.left (compileS (novG Γv) base d v)).left _
        obtain ⟨sR, hR, pR, rR, mR, iR⟩ := ih Γn { sC with pc := 0 } hGn hlr hvr rfl
          (by intro k hk; show sC.m k = _; rw [mC k (by omega)]; exact hm k hk)
        have hAB := Steps.append h1 (by simp; omega) hR
        refine ⟨{ sR with pc := sR.pc + ((compileC (novG Γ) base d fo c ++ compileS (novG Γv) base d v) ++ #[I.b ((compileR base d Γn rest).size + 1)]).size },
          hAB, ?_, ?_, ?_, ?_⟩
        · show sR.pc + _ = _
          rw [pR]; simp only [Array.size_append, Array.size_singleton]; omega
        · show sR.r 0 = _
          simp [rowsSem, hcf, rR]
        · intro j hj; show sR.m j = s.m j; rw [mR j hj]; show sC.m j = _; exact mC j hj
        · simp [rowsSem, hcf]; exact iR

/-! ### 呼び: フレームと `bl`・`ret`(呼びのない命令列の外側の層) -/

inductive I2
  | base (i : I)
  | enter                              -- stp x29, x30, [sp, #-F]!; mov x29, sp(新しいフレームを積む)
  | leave                              -- ldp x29, x30, [sp], #F(フレームを戻す)
  | bl (t : Int)                       -- bl(今の命令から t 先へ。x30 に戻り先を置く)
  | ret                                -- ret(x30 へ)
  | bk (t : Nat)                       -- b(今の命令から t 戻る。自分への末尾呼びの `b entry`)
  | jmp (t : Nat)                      -- b(絶対位置 t へ。兄弟への末尾呼びの `b g`)
  | alloca                             -- sub sp(作業領域を取る。Int だけを運ぶこの模型では、見える状態は変わらない)
  | sto (a j : Nat)                    -- str xa, [sp, #8j](9 語目以降の実引数を出力引数領域 `out j` へ)
  | ldo (d j : Nat)                    -- ldr xd, [x29, #frame+8j](呼び先が、呼び元の出力引数領域 `out j` を読む)

def step2 (i : I2) (s : St) : St :=
  match i with
  | .base i => step i s
  | .enter => { s with pc := s.pc + 1, stk := (s.m, s.lr) :: s.stk, m := fun _ => 0 }
  | .leave => match s.stk with
      | (m0, l0) :: rest => { s with pc := s.pc + 1, m := m0, lr := l0, stk := rest }
      | [] => { s with pc := s.pc + 1 }
  | .bl t => { s with lr := s.pc + 1, pc := (Int.ofNat s.pc + t).toNat }
  | .ret => { s with pc := s.lr }
  | .bk t => { s with pc := s.pc - t }
  | .jmp t => { s with pc := t }
  | .alloca => { s with pc := s.pc + 1 }
  | .sto a j => { s with pc := s.pc + 1, out := fun i => if i = j then s.r a else s.out i }
  | .ldo d j => { s with pc := s.pc + 1, r := fun k => if k = d then s.out j else s.r k }

inductive Steps2 (p : Array I2) : St → St → Prop
  | refl (s) : Steps2 p s s
  | step (s s2) (h : s.pc < p.size) : Steps2 p (step2 p[s.pc] s) s2 → Steps2 p s s2

theorem Steps2.go {p : Array I2} {s s2 : St} (i : I2) (h : s.pc < p.size) (hi : p[s.pc] = i)
    (h2 : Steps2 p (step2 i s) s2) : Steps2 p s s2 := Steps2.step s s2 h (by rw [hi]; exact h2)

theorem Steps2.trans {p : Array I2} {a b c : St} (h1 : Steps2 p a b) (h2 : Steps2 p b c) : Steps2 p a c := by
  induction h1 with
  | refl s => exact h2
  | step s s2 h _ ih => exact Steps2.step s c h (ih h2)

/-- 呼びのない命令列 `q` が、大きな列 `P` の `k` 番目から入っているなら、その道はそのまま `P` の中の道になる -/
theorem Steps2.embed {q : Array I} {a b : St} (h : Steps q a b) (P : Array I2) (k : Nat)
    (hP : ∀ i (hi : i < q.size), ∃ h : k + i < P.size, P[k + i] = I2.base q[i]) :
    Steps2 P { a with pc := a.pc + k } { b with pc := b.pc + k } := by
  induction h with
  | refl s => exact Steps2.refl _
  | step s s2 h _ ih =>
      obtain ⟨hk, he⟩ := hP s.pc h
      refine Steps2.step _ _ (by simpa [Nat.add_comm] using hk) ?_
      have e : P[s.pc + k]'(by simpa [Nat.add_comm] using hk) = I2.base q[s.pc] := by
        have : s.pc + k = k + s.pc := Nat.add_comm _ _
        simp only [this]; exact he
      simp only [e, step2]
      rw [step_shift]
      exact ih

def pstore : Nat → Array I
  | 0 => #[]
  | n + 1 => pstore n ++ #[I.str n n]

theorem pstore_size (n : Nat) : (pstore n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pstore, ih]

theorem pstore_nostr_m (n : Nat) (t : St) (ht : t.pc = 0) :
    ∃ t', Steps (pstore n) t t' ∧ t'.pc = n ∧ t'.r = t.r ∧ (∀ k < n, t'.m k = t.r k) ∧ (∀ j, n ≤ j → t'.m j = t.m j)
      ∧ t'.lr = t.lr ∧ t'.stk = t.stk := by
  induction n with
  | zero => exact ⟨t, Steps.refl t, ht, rfl, by simp, by simp, rfl, rfl⟩
  | succ n ih =>
      obtain ⟨t1, h1, p1, r1, m1, o1, l1, k1⟩ := ih
      let t2 : St := step (I.str n n) { t1 with pc := 0 }
      have h2 : Steps (pstore n ++ #[I.str n n]) t { t2 with pc := (pstore n ++ #[I.str n n]).size } :=
        Steps.append' h1 (by rw [p1, pstore_size]) (single _ _ rfl) (by simp [t2, step])
      refine ⟨{ t2 with pc := (pstore n ++ #[I.str n n]).size }, by simpa [pstore] using h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [pstore_size]
      · simp [t2, step, r1]
      · intro k hk
        show t2.m k = _
        by_cases hkn : k = n
        · subst hkn; simp [t2, step, r1]
        · simp [t2, step, hkn]; rw [m1 k (by omega)]
      · intro j hj
        show t2.m j = _
        have : j ≠ n := by omega
        simp [t2, step, this]; exact o1 j (by omega)
      · simp [t2, step, l1]
      · simp [t2, step, k1]

theorem step_ls (i : I) (s : St) : (step i s).lr = s.lr ∧ (step i s).stk = s.stk := by
  cases i <;> simp [step, St.set, St.flagsSub] <;> split <;> simp

theorem Steps.ls_eq {p : Array I} {a b : St} (h : Steps p a b) : b.lr = a.lr ∧ b.stk = a.stk := by
  induction h with
  | refl s => exact ⟨rfl, rfl⟩
  | step s s2 h _ ih => rw [ih.1, ih.2, (step_ls _ _).1, (step_ls _ _).2]; exact ⟨rfl, rfl⟩

def fcode (nov : AOp → E → E → Bool) (n : Nat) (e : E) : Array I2 :=
  #[I2.enter] ++ (pstore n).map I2.base ++ (compileS nov n 0 e).map I2.base ++ #[I2.leave, I2.ret]

theorem emb_hP (q : Array I) (P : Array I2) (k : Nat)
    (h : ∀ i (hi : i < q.size), P[k + i]? = some (I2.base q[i])) :
    ∀ i (hi : i < q.size), ∃ h : k + i < P.size, P[k + i] = I2.base q[i] := by
  intro i hi
  have := h i hi
  have hlt : k + i < P.size := by
    cases Nat.lt_or_ge (k + i) P.size with
    | inl h => exact h
    | inr h => simp [Array.getElem?_eq_none h] at this
  exact ⟨hlt, by simpa [Array.getElem?_eq_getElem hlt] using this⟩

theorem fc_stores (nov : AOp → E → E → Bool) (n : Nat) (e : E) :
    ∀ i (hi : i < (pstore n).size), (fcode nov n e)[1 + i]? = some (I2.base (pstore n)[i]) := by
  intro i hi
  have hi' : i < n := by simpa [pstore_size] using hi
  simp [fcode, Array.getElem?_append, pstore_size, hi', Array.getElem?_eq_getElem hi]

theorem fc_body (nov : AOp → E → E → Bool) (n : Nat) (e : E) :
    ∀ i (hi : i < (compileS nov n 0 e).size), (fcode nov n e)[(1 + n) + i]? = some (I2.base (compileS nov n 0 e)[i]) := by
  intro i hi
  have : ¬ (1 + n + i < 1 + n) := by omega
  simp [fcode, Array.getElem?_append, pstore_size]
  rw [if_neg (by omega), if_pos (by omega)]
  have e1 : 1 + n + i - 1 - n = i := by omega
  simp [e1, Array.getElem?_eq_getElem hi]

theorem fc_leave (nov : AOp → E → E → Bool) (n : Nat) (e : E) :
    (fcode nov n e)[(1 + n) + (compileS nov n 0 e).size]? = some I2.leave := by
  simp [fcode, Array.getElem?_append, pstore_size]
  rw [if_neg (by omega), if_neg (by omega)]
  have e1 : 1 + n + (compileS nov n 0 e).size - 1 - n - (compileS nov n 0 e).size = 0 := by omega
  simp [e1]

theorem fc_ret (nov : AOp → E → E → Bool) (n : Nat) (e : E) :
    (fcode nov n e)[(1 + n) + (compileS nov n 0 e).size + 1]? = some I2.ret := by
  simp [fcode, Array.getElem?_append, pstore_size]
  rw [if_neg (by omega), if_neg (by omega)]
  have e1 : 1 + n + (compileS nov n 0 e).size - n - (compileS nov n 0 e).size = 1 := by omega
  simp [e1]

theorem fc_enter (nov : AOp → E → E → Bool) (n : Nat) (e : E) : (fcode nov n e)[0]? = some I2.enter := by
  simp [fcode, Array.getElem?_append]

theorem fc_size (nov : AOp → E → E → Bool) (n : Nat) (e : E) :
    (fcode nov n e).size = 1 + n + (compileS nov n 0 e).size + 2 := by
  simp [fcode, pstore_size]; omega

theorem Steps2.go' {p : Array I2} {s s2 : St} (i : I2) (k : Nat) (hk : s.pc = k) (h : p[k]? = some i)
    (h2 : Steps2 p (step2 i s) s2) : Steps2 p s s2 := by
  have hlt : k < p.size := by
    cases Nat.lt_or_ge k p.size with
    | inl h => exact h
    | inr h' => simp [Array.getElem?_eq_none h'] at h
  refine Steps2.go i (by omega) ?_ h2
  subst hk
  simpa [Array.getElem?_eq_getElem hlt] using h

theorem fcode_ok_at (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (e : E)
    (hl : e.lits) (hv : e.maxVar ≤ n) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcode nov n e)[k]? = some x → P[a + k]? = some x)
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (ρ k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (sem ρ e) ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have g1 : Steps2 P s s1 := by
    rw [hs1]; exact Steps2.go' I2.enter a hs (by simpa using hG 0 _ (fc_enter nov n e)) (Steps2.refl _)
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1⟩ := pstore_nostr_m n { s1 with pc := 0 } rfl
  have hst := Steps2.embed ht P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fc_stores nov n e i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : Steps2 P s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢; exact this
  obtain ⟨u, hu, pu, ru, mu, iu⟩ := compileS_ok nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs n e 0 { t with pc := 0 } hl hv rfl (by
    intro k hk
    show t.m k = _
    rw [mt1 k hk]; show s1.r k = _; rw [e1r]; exact hr k hk)
  have hbd := Steps2.embed hu P (a + (1 + n)) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fc_body nov n e i hi)
    simpa [Nat.add_assoc] using this))
  have htt : ({ { t with pc := 0 } with pc := 0 + (a + (1 + n)) } : St) = { t with pc := t.pc + (a + 1) } := by
    simp [pt]; omega
  have hbd' : Steps2 P { t with pc := t.pc + (a + 1) } { u with pc := u.pc + (a + (1 + n)) } := by
    have := hbd; simp only [htt] at this; exact this
  obtain ⟨ul, uk⟩ := Steps.ls_eq hu
  let u1 : St := { u with pc := u.pc + (a + (1 + n)) }
  have hu1pc : u1.pc = a + ((1 + n) + (compileS nov n 0 e).size) := by simp [u1, pu]; omega
  have hstk : u1.stk = (s.m, s.lr) :: s.stk := by simp [u1, uk, kt1, e1k]
  let u2 := step2 I2.leave u1
  have hu2 : u2 = { u1 with pc := u1.pc + 1, m := s.m, lr := s.lr, stk := s.stk } := by
    simp [u2, step2, hstk]
  have g3 : Steps2 P u1 u2 :=
    Steps2.go' I2.leave _ hu1pc (hG _ _ (fc_leave nov n e)) (Steps2.refl _)
  have hu2pc : u2.pc = a + ((1 + n) + (compileS nov n 0 e).size + 1) := by simp [hu2, hu1pc]; omega
  have g4 : Steps2 P u2 (step2 I2.ret u2) :=
    Steps2.go' I2.ret _ hu2pc (hG _ _ (fc_ret nov n e)) (Steps2.refl _)
  refine ⟨step2 I2.ret u2, g1.trans (hst'.trans (hbd'.trans (g3.trans g4))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, u1, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]

theorem fcode_ok (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (e : E)
    (hl : e.lits) (hv : e.maxVar ≤ n) (s : St) (hs : s.pc = 0) (hr : ∀ k < n, s.r k = encode (ρ k)) :
    ∃ s', Steps2 (fcode nov n e) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (sem ρ e) ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk :=
  fcode_ok_at nov hnov ρ hρ hvs n e hl hv (fcode nov n e) 0 (fun k x h => by simpa using h) s hs hr

/-- 呼ぶ側 + 呼ばれる側: `x0` に引数 `v` を置き、`bl` で `fcode`(1 引数)へ飛び、戻り先(2 番)に戻る -/
def callProg (nov : AOp → E → E → Bool) (v : Int) (e : E) : Array I2 :=
  #[I2.base (I.movi 0 v), I2.bl 2, I2.base (I.movz 1)] ++ fcode nov 1 e

/-- 呼びの保存: `bl` で入り、`fcode` を走り、`ret` で戻り先(`bl` の次)に戻る。`x0` に答え、呼ぶ側の枠・積んだフレームはそのまま -/
theorem call_ok (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (v : Int) (hv0 : ρ 0 = some v)
    (e : E) (hl : e.lits) (hv : e.maxVar ≤ 1) (s : St) (hs : s.pc = 0) :
    ∃ s', Steps2 (callProg nov v e) s s' ∧ s'.pc = 2 ∧ s'.r 0 = encode (sem ρ e) ∧ s'.m = s.m ∧
      s'.stk = s.stk ∧ s'.lr = 2 := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 (I2.base (I.movi 0 v)) s := ⟨_, rfl⟩
  have e1 : s1.pc = 1 := by simp [hs1, step2, step, hs]
  have g1 : Steps2 (callProg nov v e) s s1 := by
    rw [hs1]; exact Steps2.go' _ 0 hs (by rw [callProg, Array.getElem?_append_left (by simp)]; rfl) (Steps2.refl _)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step2 (I2.bl 2) s1 := ⟨_, rfl⟩
  have e2 : s2.pc = 3 := by simp [hs2, step2, e1]
  have g2 : Steps2 (callProg nov v e) s1 s2 := by
    rw [hs2]; exact Steps2.go' _ 1 e1 (by rw [callProg, Array.getElem?_append_left (by simp)]; rfl) (Steps2.refl _)
  have r2 : s2.r 0 = encode (ρ 0) := by simp [hs2, hs1, step2, step, St.set, hv0, encode]
  have l2 : s2.lr = 2 := by simp [hs2, step2, e1]
  obtain ⟨s3, h3, p3, r3, m3, l3, k3⟩ := fcode_ok_at nov hnov ρ hρ hvs 1 e hl hv (callProg nov v e) 3
    (fun k x h => by simp [callProg, Array.getElem?_append, h]) s2 e2 (by
      intro k hk; have : k = 0 := by omega
      subst this; exact r2)
  refine ⟨s3, g1.trans (g2.trans h3), by rw [p3, l2], r3, ?_, ?_, ?_⟩
  · rw [m3]; simp [hs2, hs1, step2, step]
  · rw [k3]; simp [hs2, hs1, step2, step]
  · rw [l3, l2]


/-! ### 呼ぶ側(`gen_call_core` の Int 引数の呼び): 引数をスロットへ・`__` の見張り・`x0..` へ読み・`bl`・`__` の行き先 -/
def argsCode (nov : AOp → E → E → Bool) (base : Nat) : List E → Nat → Array I
  | [], _ => #[]
  | a :: as, i => compileS nov base i a ++ #[I.str 0 (base + i)] ++ argsCode nov base as (i + 1)

theorem args_ok (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) :
    ∀ (as : List E) (i : Nat) (s : St), (∀ a ∈ as, a.lits ∧ a.maxVar ≤ base) → s.pc = 0 →
      (∀ k < base, s.m k = encode (ρ k)) →
      ∃ s', Steps (argsCode nov base as i) s s' ∧ s'.pc = (argsCode nov base as i).size ∧
        (∀ j (h : j < as.length), s'.m (base + i + j) = encode (sem ρ as[j])) ∧
        (∀ k < base + i, s'.m k = s.m k) ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro as
  induction as with
  | nil =>
      intro i s _ hs _
      exact ⟨s, by simpa [argsCode] using Steps.refl s, by simp [argsCode, hs], by simp, by simp, rfl, rfl⟩
  | cons a as ih =>
      intro i s hl hs hm
      have ha := hl a (by simp)
      obtain ⟨s1, h1, p1, r1, m1, _⟩ := compileS_ok nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs base a i s ha.1 ha.2 hs hm
      have hls := Steps.ls_eq h1
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + i)) { s1 with pc := 0 } := ⟨_, rfl⟩
      have h2 : Steps (compileS nov base i a ++ #[I.str 0 (base + i)]) s
          { s2 with pc := (compileS nov base i a ++ #[I.str 0 (base + i)]).size } :=
        by rw [hs2]; exact Steps.append' h1 p1 (single _ _ rfl) (by simp [step])
      have s2m : ∀ j, s2.m j = if j = base + i then s1.r 0 else s1.m j := by
        intro j; simp [hs2, step]
      have s2ls := step_ls (I.str 0 (base + i)) { s1 with pc := 0 }
      obtain ⟨s3, h3, p3, r3, m3, l3, k3⟩ := ih (i + 1) { s2 with pc := 0 }
        (fun b hb => hl b (by simp [hb])) rfl (by
          intro k hk
          have : k ≠ base + i := by omega
          show s2.m k = _
          rw [s2m, if_neg this, m1 k (by omega)]; exact hm k hk)
      have h23 := Steps.append' h2 (by simp) h3 p3
      refine ⟨{ s3 with pc := (compileS nov base i a ++ #[I.str 0 (base + i)] ++ argsCode nov base as (i + 1)).size },
        by simpa [argsCode] using h23, by simp [argsCode], ?_, ?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
            show s3.m (base + i) = encode (sem ρ a)
            rw [m3 (base + i) (by omega)]
            show s2.m (base + i) = _
            rw [s2m, if_pos rfl, r1]
        | succ j =>
            have := r3 j (by simpa using hj)
            have e : base + i + (j + 1) = base + (i + 1) + j := by omega
            show s3.m (base + i + (j + 1)) = _
            rw [e, this]; simp
      · intro k hk
        show s3.m k = _
        have : k ≠ base + i := by omega
        rw [m3 k (by omega)]
        show s2.m k = _
        rw [s2m, if_neg this]; exact m1 k (by omega)
      · show s3.lr = _
        rw [l3]; show s2.lr = _; rw [hs2]; exact (step_ls _ _).1.trans hls.1
      · show s3.stk = _
        rw [k3]; show s2.stk = _; rw [hs2]; exact (step_ls _ _).2.trans hls.2

def guardCode (nov : AOp → E → E → Bool) (base : Nat) : List E → Nat → Nat → Array I
  | [], _, _ => #[]
  | a :: as, i, fo =>
      if mb nov a then #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] ++ guardCode nov base as (i + 1) (fo - 3)
      else guardCode nov base as (i + 1) fo

theorem guardCode_size (nov : AOp → E → E → Bool) (base : Nat) :
    ∀ (as : List E) (i fo : Nat), (guardCode nov base as i fo).size = (guardCode nov base as i 0).size := by
  intro as
  induction as with
  | nil => intro i fo; simp [guardCode]
  | cons a as ih =>
      intro i fo
      by_cases h : mb nov a = true
      · simp [guardCode, h, ih (i + 1) (fo - 3)]
      · simp [guardCode, h, ih (i + 1) fo]

theorem guard_ok (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) :
    ∀ (as : List E) (i fo : Nat) (s : St), (∀ a ∈ as, a.lits) →
      (guardCode nov base as i fo).size ≤ fo → s.pc = 0 → s.r 13 = NICHE →
      (∀ j (h : j < as.length), s.m (base + i + j) = encode (sem ρ as[j])) →
      ∃ s', Steps (guardCode nov base as i fo) s s' ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk ∧
        s'.r 13 = NICHE ∧
        ((∀ a ∈ as, ∃ z, sem ρ a = some z) → s'.pc = (guardCode nov base as i fo).size) ∧
        ((∃ a ∈ as, sem ρ a = none) → s'.pc = fo) := by
  intro as
  induction as with
  | nil =>
      intro i fo s _ _ hs h13 _
      refine ⟨s, by simpa [guardCode] using Steps.refl s, rfl, rfl, rfl, h13, by simp [guardCode, hs], by simp⟩
  | cons a as ih =>
      intro i fo s hl hsz hs h13 hm
      have hla := hl a (by simp)
      have hm0 : s.m (base + i) = encode (sem ρ a) := hm 0 (by simp)
      have hmt : ∀ j (h : j < as.length), s.m (base + (i + 1) + j) = encode (sem ρ as[j]) := by
        intro j hj
        have := hm (j + 1) (by simpa using hj)
        have e : base + i + (j + 1) = base + (i + 1) + j := by omega
        rw [e] at this; simpa using this
      by_cases hb : mb nov a = true
      · have hg : guardCode nov base (a :: as) i fo =
            #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] ++ guardCode nov base as (i + 1) (fo - 3) := by
          simp [guardCode, hb]
        have hsz' : 3 + (guardCode nov base as (i + 1) (fo - 3)).size ≤ fo := by
          rw [hg] at hsz; simpa using hsz
        obtain ⟨t1, ht1⟩ : ∃ t1, t1 = step (I.ldr 9 (base + i)) s := ⟨_, rfl⟩
        have t1pc : t1.pc = 1 := by simp [ht1, step, St.set, hs]
        have t1r9 : t1.r 9 = encode (sem ρ a) := by simp [ht1, step, St.set, hm0]
        have t1r13 : t1.r 13 = NICHE := by simp [ht1, step, St.set, h13]
        have t1m : t1.m = s.m := by simp [ht1, step, St.set]
        have hB1 : Steps #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] s t1 := by
          rw [ht1]; exact Steps.go _ (by simp [hs]) (by simp [hs]) (Steps.refl _)
        obtain ⟨t2, g2, m2, r2, hn, hne⟩ := L_guard #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] 1 9 (fo - 2)
          (by simp) rfl rfl t1 t1pc (encode (sem ρ a)) t1r9 t1r13
        have hB : Steps #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] s t2 := hB1.trans g2
        have hls := Steps.ls_eq hB
        have m2' : t2.m = s.m := m2.trans t1m
        have r13' : t2.r 13 = NICHE := by rw [r2]; exact t1r13
        cases hsa : sem ρ a with
        | none =>
            have hx : encode (sem ρ a) = NICHE := by rw [hsa]; rfl
            have hp := hn hx
            refine ⟨t2, ?_, m2', hls.1, hls.2, r13', ?_, ?_⟩
            · rw [hg]; exact Steps.left _ hB
            · intro hall; obtain ⟨z, hz⟩ := hall a (by simp); rw [hsa] at hz; cases hz
            · intro _; rw [hp]; omega
        | some z =>
            have hx : encode (sem ρ a) ≠ NICHE := by
              rw [hsa]; exact encode_ne_niche z (hsa ▸ sem_inR ρ hρ a hla)
            have hp := hne hx
            obtain ⟨s3, h3, m3, l3, k3, r3, a3, b3⟩ := ih (i + 1) (fo - 3) { t2 with pc := 0 }
              (fun b hb' => hl b (by simp [hb'])) (by omega) rfl r13' (by
                intro j hj; show t2.m _ = _; rw [m2']; exact hmt j hj)
            have hB' : Steps #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] s { t2 with pc := 3 } := by
              have : t2 = { t2 with pc := 3 } := by
                cases t2; simp at hp ⊢; exact hp
              rw [← this]; exact hB
            have hfull := Steps.append hB' (by simp) h3
            refine ⟨{ s3 with pc := s3.pc + 3 }, ?_, ?_, ?_, ?_, r3, ?_, ?_⟩
            · rw [hg]; simpa using hfull
            · show s3.m = _; rw [m3]; exact m2'
            · show s3.lr = _; rw [l3]; exact hls.1
            · show s3.stk = _; rw [k3]; exact hls.2
            · intro hall
              have := a3 (fun b hb' => hall b (by simp [hb']))
              show s3.pc + 3 = _
              rw [this, hg]; simp; omega
            · intro hex
              obtain ⟨b, hbm, hbn⟩ := hex
              have hbm' : b ∈ as := by
                simp at hbm
                cases hbm with
                | inl h => subst h; rw [hsa] at hbn; cases hbn
                | inr h => exact h
              have := b3 ⟨b, hbm', hbn⟩
              show s3.pc + 3 = _
              rw [this]; omega
      · have hb' : mb nov a = false := by simpa using hb
        have hg : guardCode nov base (a :: as) i fo = guardCode nov base as (i + 1) fo := by simp [guardCode, hb']
        obtain ⟨z, hz⟩ := mb_sound nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs a hla hb'
        obtain ⟨s3, h3, m3, l3, k3, r3, a3, b3⟩ := ih (i + 1) fo s (fun b hb'' => hl b (by simp [hb''])) (by rw [hg] at hsz; exact hsz) hs h13 hmt
        refine ⟨s3, by rw [hg]; exact h3, m3, l3, k3, r3, ?_, ?_⟩
        · intro hall; rw [hg]; exact a3 (fun b hb'' => hall b (by simp [hb'']))
        · intro hex
          obtain ⟨b, hbm, hbn⟩ := hex
          have hbm' : b ∈ as := by
            simp at hbm
            cases hbm with
            | inl h => subst h; rw [hz] at hbn; cases hbn
            | inr h => exact h
          exact b3 ⟨b, hbm', hbn⟩

def loadCode (base : Nat) : Nat → Array I
  | 0 => #[]
  | n + 1 => loadCode base n ++ #[I.ldr n (base + n)]

theorem loadCode_size (base n : Nat) : (loadCode base n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loadCode, ih]

theorem loads_ok (base : Nat) (v : Nat → Option Int) :
    ∀ (n : Nat) (s : St), s.pc = 0 → (∀ k < n, s.m (base + k) = encode (v k)) →
      ∃ s', Steps (loadCode base n) s s' ∧ s'.pc = n ∧ (∀ k < n, s'.r k = encode (v k)) ∧
        s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro n
  induction n with
  | zero => intro s hs _; exact ⟨s, by simpa [loadCode] using Steps.refl s, by simp [hs], by simp, rfl, rfl, rfl⟩
  | succ n ih =>
      intro s hs hm
      obtain ⟨t1, h1, p1, r1, m1, l1, k1⟩ := ih s hs (fun k hk => hm k (by omega))
      obtain ⟨t2, ht2⟩ : ∃ t2, t2 = step (I.ldr n (base + n)) { t1 with pc := 0 } := ⟨_, rfl⟩
      have h2 : Steps (loadCode base n ++ #[I.ldr n (base + n)]) s
          { t2 with pc := (loadCode base n ++ #[I.ldr n (base + n)]).size } := by
        rw [ht2]
        have := Steps.append' h1 (by rw [p1, loadCode_size]) (single (I.ldr n (base + n)) { t1 with pc := 0 } rfl)
          (by simp [step, St.set])
        exact this
      have t2ls := step_ls (I.ldr n (base + n)) { t1 with pc := 0 }
      refine ⟨{ t2 with pc := (loadCode base n ++ #[I.ldr n (base + n)]).size }, by simpa [loadCode] using h2,
        by simp [loadCode_size], ?_, ?_, ?_, ?_⟩
      · intro k hk
        show t2.r k = _
        by_cases hkn : k = n
        · subst hkn; rw [ht2]; simp [step, St.set, m1, hm k hk]
        · rw [ht2]; simp [step, St.set, hkn]; exact r1 k (by omega)
      · show t2.m = _; rw [ht2]; simp [step, St.set, m1]
      · show t2.lr = _; rw [ht2]; exact t2ls.1.trans l1 |>.trans rfl
      · show t2.stk = _; rw [ht2]; exact t2ls.2.trans k1

theorem guardCode_nil (nov : AOp → E → E → Bool) (base : Nat) :
    ∀ (as : List E) (i fo : Nat), (∀ a ∈ as, mb nov a = false) → guardCode nov base as i fo = #[] := by
  intro as
  induction as with
  | nil => intro i fo _; simp [guardCode]
  | cons a as ih =>
      intro i fo h
      have ha := h a (by simp)
      simp [guardCode, ha]
      exact ih (i + 1) fo (fun b hb => h b (by simp [hb]))

def siteI (nov : AOp → E → E → Bool) (base : Nat) (as : List E) : Array I :=
  argsCode nov base as 0 ++
    ((if as.any (mb nov) then #[I.movz 13] else #[]) ++
      guardCode nov base as 0 ((guardCode nov base as 0 0).size + as.length + 2) ++ loadCode base as.length)

theorem pre_ok (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits ∧ a.maxVar ≤ base) (s : St) (hs : s.pc = 0)
    (hm : ∀ k < base, s.m k = encode (ρ k)) :
    ∃ s', Steps (siteI nov base as) s s' ∧ s'.lr = s.lr ∧ s'.stk = s.stk ∧ (∀ k < base, s'.m k = s.m k) ∧
      ((∀ a ∈ as, ∃ z, sem ρ a = some z) →
        s'.pc = (siteI nov base as).size ∧ ∀ k (h : k < as.length), s'.r k = encode (sem ρ as[k])) ∧
      ((∃ a ∈ as, sem ρ a = none) → s'.pc = (siteI nov base as).size + 2) := by
  have hlits : ∀ a ∈ as, a.lits := fun a ha => (hl a ha).1
  obtain ⟨s1, h1, p1, sl1, pr1, l1, k1⟩ := args_ok nov hnov ρ hρ hvs base as 0 s hl hs hm
  obtain ⟨t, ht⟩ : ∃ t : St, t = { s1 with pc := 0 } := ⟨_, rfl⟩
  have hslot : ∀ k (h : k < as.length), t.m (base + k) = encode (sem ρ as[k]) := by
    intro k h; rw [ht]; simpa using sl1 k h
  have hmb : ∀ a ∈ as, mb nov a = false → ∃ z, sem ρ a = some z :=
    fun a ha hf => mb_sound nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs a (hlits a ha) hf
  by_cases hany : as.any (mb nov) = true
  · have hsite : siteI nov base as = argsCode nov base as 0 ++
        ((#[I.movz 13] ++ guardCode nov base as 0 ((guardCode nov base as 0 0).size + as.length + 2)) ++ loadCode base as.length) := by
      simp [siteI, hany]
    obtain ⟨u1, hu1, up, ur13, ur, um⟩ := L_movz13 #[I.movz 13] (by simp) (by simp) t (by rw [ht])
    have hu1ls := Steps.ls_eq hu1
    obtain ⟨s2, hg, gm, gl, gk, gr13, gall, gnone⟩ := guard_ok nov hnov ρ hρ hvs base as 0
      ((guardCode nov base as 0 0).size + as.length + 2) { u1 with pc := 0 } hlits
      (by rw [guardCode_size]; omega) rfl ur13 (by
        intro j hj; show u1.m _ = _; rw [um]; simpa using hslot j hj)
    have hMG := Steps.append hu1 (by simp [up]) hg
    have hGs : (guardCode nov base as 0 ((guardCode nov base as 0 0).size + as.length + 2)).size
        = (guardCode nov base as 0 0).size := guardCode_size nov base as 0 _
    by_cases hall : ∀ a ∈ as, ∃ z, sem ρ a = some z
    · have gp := gall hall
      obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_ok base (fun k => (as[k]?.map (sem ρ)).getD none) as.length
        { s2 with pc := 0 } rfl (by
          intro k hk
          show s2.m _ = _
          rw [gm]; show u1.m _ = _; rw [um]
          have := hslot k hk
          simp [List.getElem?_eq_getElem hk]; exact this)
      have hTL := Steps.append hMG (by simp [gp, hGs]; omega) hL
      rw [ht] at hTL
      have hAll := Steps.append h1 p1 hTL
      refine ⟨_, by rw [hsite]; exact hAll, ?_, ?_, ?_, ?_, ?_⟩
      · show sL.lr = _; rw [ll]; show s2.lr = _; rw [gl]; show u1.lr = _; rw [hu1ls.1]; rw [ht]; exact l1
      · show sL.stk = _; rw [lk]; show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]; rw [ht]; exact k1
      · intro k hk
        show sL.m k = _; rw [lm]; show s2.m k = _; rw [gm]; show u1.m k = _; rw [um, ht]
        show s1.m k = _; exact pr1 k (by omega)
      · intro _
        refine ⟨?_, ?_⟩
        · show sL.pc + _ + _ = _
          rw [lp, hsite]; simp [hGs, loadCode_size]; omega
        · intro k hk
          show sL.r k = _
          have := lr k hk
          rw [this]; simp [List.getElem?_eq_getElem hk]
      · intro hex
        obtain ⟨a, ha, hn⟩ := hex
        obtain ⟨z, hz⟩ := hall a ha
        rw [hn] at hz; cases hz
    · have hex : ∃ a ∈ as, sem ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
        cases h : sem ρ a with
        | none => exact absurd ⟨a, ha, h⟩ hn
        | some z => exact ⟨z, rfl⟩))
      have gp := gnone hex
      have hTL := (hMG.left (loadCode base as.length))
      rw [ht] at hTL
      have hAll := Steps.append h1 p1 hTL
      refine ⟨_, by rw [hsite]; exact hAll, ?_, ?_, ?_, ?_, ?_⟩
      · show s2.lr = _; rw [gl]; show u1.lr = _; rw [hu1ls.1]; rw [ht]; exact l1
      · show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]; rw [ht]; exact k1
      · intro k hk
        show s2.m k = _; rw [gm]; show u1.m k = _; rw [um, ht]
        show s1.m k = _; exact pr1 k (by omega)
      · intro hall'; exact absurd hall' hall
      · intro _
        show s2.pc + 1 + _ = _
        rw [gp, hsite]; simp [hGs, loadCode_size]; omega
  · have hn : ∀ a ∈ as, mb nov a = false := by
      intro a ha
      cases h : mb nov a with
      | false => rfl
      | true => exact absurd (by simp [List.any_eq_true]; exact ⟨a, ha, h⟩) hany
    have hG : guardCode nov base as 0 ((guardCode nov base as 0 0).size + as.length + 2) = #[] :=
      guardCode_nil nov base as 0 _ hn
    have hsite : siteI nov base as = argsCode nov base as 0 ++ loadCode base as.length := by
      simp [siteI, hany, hG]
    have hall : ∀ a ∈ as, ∃ z, sem ρ a = some z := fun a ha => hmb a ha (hn a ha)
    obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_ok base (fun k => (as[k]?.map (sem ρ)).getD none) as.length
      t (by rw [ht]) (by
        intro k hk
        have := hslot k hk
        simp [List.getElem?_eq_getElem hk]; exact this)
    rw [ht] at hL
    have hAll := Steps.append h1 p1 hL
    refine ⟨_, by rw [hsite]; exact hAll, ?_, ?_, ?_, ?_, ?_⟩
    · show sL.lr = _; rw [ll, ht]; exact l1
    · show sL.stk = _; rw [lk, ht]; exact k1
    · intro k hk
      show sL.m k = _; rw [lm, ht]; exact pr1 k (by omega)
    · intro _
      refine ⟨?_, ?_⟩
      · show sL.pc + _ = _
        rw [lp, hsite]; simp [loadCode_size]; omega
      · intro k hk
        show sL.r k = _
        rw [lr k hk]; simp [List.getElem?_eq_getElem hk]
    · intro hex
      obtain ⟨a, ha, hn'⟩ := hex
      obtain ⟨z, hz⟩ := hall a ha
      rw [hn'] at hz; cases hz

/-- 呼びの前処理(実引数の評価・見張り・最初の `L` 個を `x0..` へ)。`X` は、`ldr` と `bl` の間に入る命令の数(9 語目以降を積む分) -/
def siteIG (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (L X : Nat) : Array I :=
  argsCode nov base as 0 ++
    ((if as.any (mb nov) then #[I.movz 13] else #[]) ++
      guardCode nov base as 0 ((guardCode nov base as 0 0).size + L + X + 2) ++ loadCode base L)

theorem pre_okG (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits ∧ a.maxVar ≤ base) (L X : Nat) (hLle : L ≤ as.length) (s : St) (hs : s.pc = 0)
    (hm : ∀ k < base, s.m k = encode (ρ k)) :
    ∃ s', Steps (siteIG nov base as L X) s s' ∧ s'.lr = s.lr ∧ s'.stk = s.stk ∧ (∀ k < base, s'.m k = s.m k) ∧
      ((∀ a ∈ as, ∃ z, sem ρ a = some z) →
        s'.pc = (siteIG nov base as L X).size ∧ (∀ k (h : k < as.length), k < L → s'.r k = encode (sem ρ as[k])) ∧
          ∀ k (h : k < as.length), s'.m (base + k) = encode (sem ρ as[k])) ∧
      ((∃ a ∈ as, sem ρ a = none) → s'.pc = (siteIG nov base as L X).size + X + 2) := by
  have hlits : ∀ a ∈ as, a.lits := fun a ha => (hl a ha).1
  obtain ⟨s1, h1, p1, sl1, pr1, l1, k1⟩ := args_ok nov hnov ρ hρ hvs base as 0 s hl hs hm
  obtain ⟨t, ht⟩ : ∃ t : St, t = { s1 with pc := 0 } := ⟨_, rfl⟩
  have hslot : ∀ k (h : k < as.length), t.m (base + k) = encode (sem ρ as[k]) := by
    intro k h; rw [ht]; simpa using sl1 k h
  have hmb : ∀ a ∈ as, mb nov a = false → ∃ z, sem ρ a = some z :=
    fun a ha hf => mb_sound nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs a (hlits a ha) hf
  by_cases hany : as.any (mb nov) = true
  · have hsite : siteIG nov base as L X = argsCode nov base as 0 ++
        ((#[I.movz 13] ++ guardCode nov base as 0 ((guardCode nov base as 0 0).size + L + X + 2)) ++ loadCode base L) := by
      simp [siteIG, hany]
    obtain ⟨u1, hu1, up, ur13, ur, um⟩ := L_movz13 #[I.movz 13] (by simp) (by simp) t (by rw [ht])
    have hu1ls := Steps.ls_eq hu1
    obtain ⟨s2, hg, gm, gl, gk, gr13, gall, gnone⟩ := guard_ok nov hnov ρ hρ hvs base as 0
      ((guardCode nov base as 0 0).size + L + X + 2) { u1 with pc := 0 } hlits
      (by rw [guardCode_size]; omega) rfl ur13 (by
        intro j hj; show u1.m _ = _; rw [um]; simpa using hslot j hj)
    have hMG := Steps.append hu1 (by simp [up]) hg
    have hGs : (guardCode nov base as 0 ((guardCode nov base as 0 0).size + L + X + 2)).size
        = (guardCode nov base as 0 0).size := guardCode_size nov base as 0 _
    by_cases hall : ∀ a ∈ as, ∃ z, sem ρ a = some z
    · have gp := gall hall
      obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_ok base (fun k => (as[k]?.map (sem ρ)).getD none) L
        { s2 with pc := 0 } rfl (by
          intro k hk
          show s2.m _ = _
          rw [gm]; show u1.m _ = _; rw [um]
          have := hslot k (by omega)
          simp [List.getElem?_eq_getElem (show k < as.length by omega)]; exact this)
      have hTL := Steps.append hMG (by simp [gp, hGs]; omega) hL
      rw [ht] at hTL
      have hAll := Steps.append h1 p1 hTL
      refine ⟨_, by rw [hsite]; exact hAll, ?_, ?_, ?_, ?_, ?_⟩
      · show sL.lr = _; rw [ll]; show s2.lr = _; rw [gl]; show u1.lr = _; rw [hu1ls.1]; rw [ht]; exact l1
      · show sL.stk = _; rw [lk]; show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]; rw [ht]; exact k1
      · intro k hk
        show sL.m k = _; rw [lm]; show s2.m k = _; rw [gm]; show u1.m k = _; rw [um, ht]
        show s1.m k = _; exact pr1 k (by omega)
      · intro _
        refine ⟨?_, ?_⟩
        · show sL.pc + _ + _ = _
          rw [lp, hsite]; simp [hGs, loadCode_size]; omega
        · refine ⟨?_, ?_⟩
          · intro k hk hkL
            show sL.r k = _
            have := lr k hkL
            rw [this]; simp [List.getElem?_eq_getElem hk]
          · intro k hk
            show sL.m _ = _
            rw [lm]; show s2.m _ = _
            rw [gm]; show u1.m _ = _; rw [um]
            have := hslot k hk
            simpa using this
      · intro hex
        obtain ⟨a, ha, hn⟩ := hex
        obtain ⟨z, hz⟩ := hall a ha
        rw [hn] at hz; cases hz
    · have hex : ∃ a ∈ as, sem ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
        cases h : sem ρ a with
        | none => exact absurd ⟨a, ha, h⟩ hn
        | some z => exact ⟨z, rfl⟩))
      have gp := gnone hex
      have hTL := (hMG.left (loadCode base L))
      rw [ht] at hTL
      have hAll := Steps.append h1 p1 hTL
      refine ⟨_, by rw [hsite]; exact hAll, ?_, ?_, ?_, ?_, ?_⟩
      · show s2.lr = _; rw [gl]; show u1.lr = _; rw [hu1ls.1]; rw [ht]; exact l1
      · show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]; rw [ht]; exact k1
      · intro k hk
        show s2.m k = _; rw [gm]; show u1.m k = _; rw [um, ht]
        show s1.m k = _; exact pr1 k (by omega)
      · intro hall'; exact absurd hall' hall
      · intro _
        show s2.pc + 1 + _ = _
        rw [gp, hsite]; simp [hGs, loadCode_size]; omega
  · have hn : ∀ a ∈ as, mb nov a = false := by
      intro a ha
      cases h : mb nov a with
      | false => rfl
      | true => exact absurd (by simp [List.any_eq_true]; exact ⟨a, ha, h⟩) hany
    have hG : guardCode nov base as 0 ((guardCode nov base as 0 0).size + L + X + 2) = #[] :=
      guardCode_nil nov base as 0 _ hn
    have hsite : siteIG nov base as L X = argsCode nov base as 0 ++ loadCode base L := by
      simp [siteIG, hany, hG]
    have hall : ∀ a ∈ as, ∃ z, sem ρ a = some z := fun a ha => hmb a ha (hn a ha)
    obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_ok base (fun k => (as[k]?.map (sem ρ)).getD none) L
      t (by rw [ht]) (by
        intro k hk
        have := hslot k (by omega)
        simp [List.getElem?_eq_getElem (show k < as.length by omega)]; exact this)
    rw [ht] at hL
    have hAll := Steps.append h1 p1 hL
    refine ⟨_, by rw [hsite]; exact hAll, ?_, ?_, ?_, ?_, ?_⟩
    · show sL.lr = _; rw [ll, ht]; exact l1
    · show sL.stk = _; rw [lk, ht]; exact k1
    · intro k hk
      show sL.m k = _; rw [lm, ht]; exact pr1 k (by omega)
    · intro _
      refine ⟨?_, ?_, ?_⟩
      · show sL.pc + _ = _
        rw [lp, hsite]; simp [loadCode_size]; omega
      · intro k hk hkL
        show sL.r k = _
        rw [lr k hkL]; simp [List.getElem?_eq_getElem hk]
      · intro k hk
        show sL.m _ = _
        rw [lm]; exact hslot k hk
    · intro hex
      obtain ⟨a, ha, hn'⟩ := hex
      obtain ⟨z, hz⟩ := hall a ha
      rw [hn'] at hz; cases hz

/-- 9 語目以降の実引数: 枠の `base + L + j` を `x9` に読んで `[sp, #8j]` に書く(`j < n`) -/
def stkCode (base L : Nat) : Nat → Array I2
  | 0 => #[]
  | n + 1 => stkCode base L n ++ #[I2.base (I.ldr 9 (base + L + n)), I2.sto 9 n]

theorem stkCode_size (base L n : Nat) : (stkCode base L n).size = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stkCode, ih]; omega

/-- 9 個目以降の実引数(遅い字面なら `movi x9, c`、さもなくば枠の `ldr x9`)を `[sp, #8j]` に書く。命令数は `stkCode` と同じ -/
def stkCodeL (base L : Nat) (lt : Nat → Option Int) : Nat → Array I2
  | 0 => #[]
  | n + 1 => stkCodeL base L lt n ++
      #[I2.base (match lt n with | some c => I.movi 9 c | none => I.ldr 9 (base + L + n)), I2.sto 9 n]

theorem stkCodeL_size (base L : Nat) (lt : Nat → Option Int) (n : Nat) : (stkCodeL base L lt n).size = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stkCodeL, ih]; omega

theorem stk_ok (base L : Nat) (v : Nat → Option Int) (P : Array I2) (a0 : Nat) :
    ∀ (n : Nat), (∀ k x, (stkCode base L n)[k]? = some x → P[a0 + k]? = some x) →
    ∀ (s : St), s.pc = a0 → (∀ j < n, s.m (base + L + j) = encode (v j)) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a0 + 2 * n ∧ (∀ j < n, s'.out j = encode (v j)) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk ∧ (∀ k, k ≠ 9 → s'.r k = s.r k) := by
  intro n
  induction n with
  | zero =>
    intro _ s hs _
    exact ⟨s, Steps2.refl s, by simp [hs], by simp, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro hG s hs hm
    have hG' : ∀ k x, (stkCode base L n)[k]? = some x → P[a0 + k]? = some x := by
      intro k x hk
      apply hG k x
      have : k < (stkCode base L n).size := (Array.getElem?_eq_some_iff.mp hk).1
      simp [stkCode, Array.getElem?_append, this]
      exact (Array.getElem?_eq_some_iff.mp hk).2
    obtain ⟨t, ht, tp, tO, tm, tl, tk, tr⟩ := ih hG' s hs (fun j hj => hm j (by omega))
    have hsz := stkCode_size base L n
    have g1 : P[a0 + 2 * n]? = some (I2.base (I.ldr 9 (base + L + n))) := by
      apply hG (2 * n) _ (by simp [stkCode, Array.getElem?_append, hsz])
    have g2 : P[a0 + (2 * n + 1)]? = some (I2.sto 9 n) := by
      apply hG (2 * n + 1) _ (by simp [stkCode, Array.getElem?_append, hsz, Array.getElem?_push])
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.base (I.ldr 9 (base + L + n))) t := ⟨_, rfl⟩
    obtain ⟨u2, hu2⟩ : ∃ u2, u2 = step2 (I2.sto 9 n) u1 := ⟨_, rfl⟩
    have s1 : Steps2 P t u1 := by
      rw [hu1]; exact Steps2.go' _ (a0 + 2 * n) (by rw [tp]) g1 (Steps2.refl _)
    have s2 : Steps2 P u1 u2 := by
      rw [hu2]; exact Steps2.go' _ (a0 + (2 * n + 1)) (by simp [hu1, step2, step, tp]; omega) g2 (Steps2.refl _)
    have hmn : t.m (base + L + n) = encode (v n) := by rw [tm]; exact hm n (by omega)
    refine ⟨u2, ht.trans (s1.trans s2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hu2, hu1, step2, step, St.set, tp]; omega
    · intro j hj
      by_cases hjn : j = n
      · subst hjn; simp [hu2, hu1, step2, step, St.set, hmn]
      · simp [hu2, hu1, step2, step, St.set, hjn]; exact tO j (by omega)
    · simp [hu2, hu1, step2, step, St.set, tm]
    · simp [hu2, hu1, step2, step, St.set, tl]
    · simp [hu2, hu1, step2, step, St.set, tk]
    · intro k hk; simp [hu2, hu1, step2, step, St.set, hk, tr k hk]

def site (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (t : Int) : Array I2 :=
  (siteI nov base as).map I2.base ++ #[I2.bl t] ++
    (if as.any (mb nov) then #[I2.base (I.b 2), I2.base (I.movz 0)] else #[])

def callSem (F : List (Option Int) → Option Int) (vs : List (Option Int)) : Option Int :=
  if vs.all Option.isSome then F vs else none

theorem site_size (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (t : Int) :
    (site nov base as t).size = (siteI nov base as).size + 1 + (if as.any (mb nov) then 2 else 0) := by
  unfold site; split <;> simp

theorem site_pre (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (t : Int) (i : Nat) (hi : i < (siteI nov base as).size) :
    (site nov base as t)[i]? = some (I2.base (siteI nov base as)[i]) := by
  unfold site; split <;> simp [Array.getElem?_append, Array.getElem?_push, hi, Nat.ne_of_lt hi]

theorem site_bl (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (t : Int) :
    (site nov base as t)[(siteI nov base as).size]? = some (I2.bl t) := by
  unfold site; split <;> simp [Array.getElem?_append, Array.getElem?_push, Array.getElem_push]

theorem site_b2 (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (t : Int) (h : as.any (mb nov) = true) :
    (site nov base as t)[(siteI nov base as).size + 1]? = some (I2.base (I.b 2)) := by
  unfold site; simp [h, Array.getElem?_append]

theorem site_mz (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (t : Int) (h : as.any (mb nov) = true) :
    (site nov base as t)[(siteI nov base as).size + 2]? = some (I2.base (I.movz 0)) := by
  unfold site; simp [h, Array.getElem?_append]

theorem all_some_iff (ρ : Nat → Option Int) (as : List E) :
    (as.map (sem ρ)).all Option.isSome = true ↔ ∀ a ∈ as, ∃ z, sem ρ a = some z := by
  simp [List.all_eq_true, Option.isSome_iff_exists]

theorem site_ok (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits ∧ a.maxVar ≤ base)
    (P : Array I2) (a0 af : Nat) (F : List (Option Int) → Option Int) (t : Int)
    (ht : t = (af : Int) - ((a0 : Int) + ((siteI nov base as).size : Nat)))
    (hG : ∀ k x, (site nov base as t)[k]? = some x → P[a0 + k]? = some x)
    (hF : ∀ s : St, s.pc = af → (∀ a ∈ as, ∃ z, sem ρ a = some z) →
      (∀ k (h : k < as.length), s.r k = encode (sem ρ as[k])) →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (F (as.map (sem ρ))) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk)
    (s : St) (hs : s.pc = a0) (hm : ∀ k < base, s.m k = encode (ρ k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a0 + (site nov base as t).size ∧
      s'.r 0 = encode (callSem F (as.map (sem ρ))) ∧ (∀ k < base, s'.m k = s.m k) ∧ s'.stk = s.stk := by
  obtain ⟨s0, hs0⟩ : ∃ s0 : St, s0 = { s with pc := 0 } := ⟨_, rfl⟩
  obtain ⟨s1, h1, l1, k1, m1, A, B⟩ := pre_ok nov hnov ρ hρ hvs base as hl s0 (by rw [hs0]) (by rw [hs0]; exact hm)
  have hemb := Steps2.embed h1 P a0 (emb_hP _ _ _ (fun i hi => hG i _ (site_pre nov base as t i hi)))
  have e0 : ({ s0 with pc := s0.pc + a0 } : St) = s := by
    rw [hs0]; cases s; simp_all
  rw [e0] at hemb
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a0 } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  have hlits : ∀ a ∈ as, a.lits := fun a ha => (hl a ha).1
  have hm1 : ∀ k < base, s1.m k = s.m k := by intro k hk; rw [m1 k hk, hs0]
  have hstk : s1.stk = s.stk := by rw [k1, hs0]
  by_cases hall : ∀ a ∈ as, ∃ z, sem ρ a = some z
  · obtain ⟨hpc1, hr1⟩ := A hall
    have hu0pc : u0.pc = a0 + (siteI nov base as).size := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.bl t) u0 := ⟨_, rfl⟩
    have u1pc : u1.pc = af := by
      simp [hu1, step2, hu0pc]; omega
    have u1lr : u1.lr = a0 + (siteI nov base as).size + 1 := by simp [hu1, step2, hu0pc]
    have g1 : Steps2 P u0 u1 := by
      rw [hu1]; exact Steps2.go' _ (a0 + (siteI nov base as).size) hu0pc (hG _ _ (site_bl nov base as t)) (Steps2.refl _)
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hF u1 u1pc hall (by
      intro k hk; simp [hu1, step2, hu0]; exact hr1 k hk)
    have hvall : (as.map (sem ρ)).all Option.isSome = true := (all_some_iff ρ as).2 hall
    have hcs : callSem F (as.map (sem ρ)) = F (as.map (sem ρ)) := by simp [callSem, hvall]
    have u2pc : u2.pc = a0 + (siteI nov base as).size + 1 := by rw [p2, u1lr]
    have hmk : ∀ k < base, u2.m k = s.m k := by
      intro k hk; rw [m2]; simp [hu1, step2, hu0]; exact hm1 k hk
    have hstk2 : u2.stk = s.stk := by rw [k2]; simp [hu1, step2, hu0, hstk]
    by_cases hany : as.any (mb nov) = true
    · obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.b 2)) u2 := ⟨_, rfl⟩
      have g3 : Steps2 P u2 u3 := by
        rw [hu3]; exact Steps2.go' _ (a0 + ((siteI nov base as).size + 1)) (by rw [u2pc]; omega)
          (hG _ _ (site_b2 nov base as t hany)) (Steps2.refl _)
      refine ⟨u3, hemb.trans (g1.trans (g2.trans g3)), ?_, ?_, ?_, ?_⟩
      · simp [hu3, step2, step, u2pc, site_size, hany]; omega
      · rw [hcs]; simp [hu3, step2, step, r2]
      · intro k hk; simp [hu3, step2, step]; exact hmk k hk
      · simp [hu3, step2, step, hstk2]
    · refine ⟨u2, hemb.trans (g1.trans g2), ?_, ?_, hmk, hstk2⟩
      · rw [u2pc, site_size]; simp [hany]; omega
      · rw [hcs]; exact r2
  · have hex : ∃ a ∈ as, sem ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
      cases h : sem ρ a with
      | none => exact absurd ⟨a, ha, h⟩ hn
      | some z => exact ⟨z, rfl⟩))
    have hpc1 := B hex
    have hany : as.any (mb nov) = true := by
      obtain ⟨a, ha, hn⟩ := hex
      cases h : mb nov a with
      | true => simp [List.any_eq_true]; exact ⟨a, ha, h⟩
      | false =>
          obtain ⟨z, hz⟩ := mb_sound nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs a (hlits a ha) h
          rw [hn] at hz; cases hz
    have hu0pc : u0.pc = a0 + ((siteI nov base as).size + 2) := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.movz 0)) u0 := ⟨_, rfl⟩
    have g3 : Steps2 P u0 u3 := by
      rw [hu3]; exact Steps2.go' _ (a0 + ((siteI nov base as).size + 2)) hu0pc
        (hG _ _ (site_mz nov base as t hany)) (Steps2.refl _)
    have hcs : callSem F (as.map (sem ρ)) = none := by
      have : (as.map (sem ρ)).all Option.isSome = false := by
        cases h : (as.map (sem ρ)).all Option.isSome with
        | false => rfl
        | true => exact absurd ((all_some_iff ρ as).1 h) hall
      simp [callSem, this]
    refine ⟨u3, hemb.trans g3, ?_, ?_, ?_, ?_⟩
    · simp [hu3, step2, step, hu0pc, site_size, hany]; omega
    · rw [hcs]; simp [hu3, step2, step, St.set, hu0]; rfl
    · intro k hk; simp [hu3, step2, step, St.set, hu0]; exact hm1 k hk
    · simp [hu3, step2, step, St.set, hu0, hstk]

/-- 呼び出し点(9 語目以降の実引数あり): 最初の `L` 個はレジスタ、残りは出力引数領域 `out` へ -/
def siteS (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (L : Nat) (t : Int) : Array I2 :=
  (siteIG nov base as L (2 * (as.length - L))).map I2.base ++ stkCode base L (as.length - L) ++ #[I2.bl t] ++
    (if as.any (mb nov) then #[I2.base (I.b 2), I2.base (I.movz 0)] else #[])

theorem siteS_size (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (L : Nat) (t : Int) :
    (siteS nov base as L t).size = (siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 1 +
      (if as.any (mb nov) then 2 else 0) := by
  unfold siteS; split <;> simp [stkCode_size] <;> omega

theorem siteS_pre (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (L : Nat) (t : Int) (i : Nat)
    (hi : i < (siteIG nov base as L (2 * (as.length - L))).size) :
    (siteS nov base as L t)[i]? = some (I2.base (siteIG nov base as L (2 * (as.length - L)))[i]) := by
  unfold siteS; split <;> simp [Array.getElem?_append, hi]

theorem siteS_stk (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (L : Nat) (t : Int) (k : Nat)
    (hk : k < 2 * (as.length - L)) :
    (siteS nov base as L t)[(siteIG nov base as L (2 * (as.length - L))).size + k]? =
      (stkCode base L (as.length - L))[k]? := by
  have hk' : k < (stkCode base L (as.length - L)).size := by rw [stkCode_size]; exact hk
  unfold siteS; split <;> simp [Array.getElem?_append, stkCode_size, hk, Array.getElem?_push, Nat.ne_of_lt hk,
    Array.getElem?_eq_getElem hk']

theorem siteS_bl (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (L : Nat) (t : Int) :
    (siteS nov base as L t)[(siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L)]? =
      some (I2.bl t) := by
  unfold siteS; split <;> simp [Array.getElem?_append, stkCode_size, Array.getElem_push]

theorem siteS_b2 (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (L : Nat) (t : Int)
    (h : as.any (mb nov) = true) :
    (siteS nov base as L t)[(siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 1]? =
      some (I2.base (I.b 2)) := by
  unfold siteS; simp only [h, if_true]
  have hsz : (Array.map I2.base (siteIG nov base as L (2 * (as.length - L))) ++ stkCode base L (as.length - L) ++
      #[I2.bl t]).size = (siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 1 := by simp [stkCode_size]; omega
  rw [Array.getElem?_append_right (by rw [hsz]; omega), hsz]
  rw [show (siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 1 - ((siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 1) = 0 by omega]
  rfl

theorem siteS_mz (nov : AOp → E → E → Bool) (base : Nat) (as : List E) (L : Nat) (t : Int)
    (h : as.any (mb nov) = true) :
    (siteS nov base as L t)[(siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 2]? =
      some (I2.base (I.movz 0)) := by
  unfold siteS; simp only [h, if_true]
  have hsz : (Array.map I2.base (siteIG nov base as L (2 * (as.length - L))) ++ stkCode base L (as.length - L) ++
      #[I2.bl t]).size = (siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 1 := by simp [stkCode_size]; omega
  rw [Array.getElem?_append_right (by rw [hsz]; omega), hsz]
  rw [show (siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 2 - ((siteIG nov base as L (2 * (as.length - L))).size + 2 * (as.length - L) + 1) = 1 by omega]
  rfl

theorem site_okS (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits ∧ a.maxVar ≤ base) (L : Nat) (hLle : L ≤ as.length) (hL8 : L ≤ 8)
    (P : Array I2) (a0 af : Nat) (F : List (Option Int) → Option Int) (t : Int)
    (ht : t = (af : Int) - ((a0 : Int) + ((siteIG nov base as L (2 * (as.length - L))).size : Nat) + ((2 * (as.length - L)) : Nat)))
    (hG : ∀ k x, (siteS nov base as L t)[k]? = some x → P[a0 + k]? = some x)
    (hF : ∀ s : St, s.pc = af → (∀ a ∈ as, ∃ z, sem ρ a = some z) →
      (∀ k (h : k < as.length), k < L → s.r k = encode (sem ρ as[k])) →
      (∀ j (h : L + j < as.length), s.out j = encode (sem ρ as[L + j])) →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (F (as.map (sem ρ))) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk)
    (s : St) (hs : s.pc = a0) (hm : ∀ k < base, s.m k = encode (ρ k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a0 + (siteS nov base as L t).size ∧
      s'.r 0 = encode (callSem F (as.map (sem ρ))) ∧ (∀ k < base, s'.m k = s.m k) ∧ s'.stk = s.stk := by
  obtain ⟨s0, hs0⟩ : ∃ s0 : St, s0 = { s with pc := 0 } := ⟨_, rfl⟩
  obtain ⟨s1, h1, l1, k1, m1, A, B⟩ := pre_okG nov hnov ρ hρ hvs base as hl L (2 * (as.length - L)) hLle s0 (by rw [hs0]) (by rw [hs0]; exact hm)
  have hemb := Steps2.embed h1 P a0 (emb_hP _ _ _ (fun i hi => hG i _ (siteS_pre nov base as L t i hi)))
  have e0 : ({ s0 with pc := s0.pc + a0 } : St) = s := by
    rw [hs0]; cases s; simp_all
  rw [e0] at hemb
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a0 } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  have hlits : ∀ a ∈ as, a.lits := fun a ha => (hl a ha).1
  have hm1 : ∀ k < base, s1.m k = s.m k := by intro k hk; rw [m1 k hk, hs0]
  have hstk : s1.stk = s.stk := by rw [k1, hs0]
  by_cases hall : ∀ a ∈ as, ∃ z, sem ρ a = some z
  · obtain ⟨hpc1, hr1, hsl1⟩ := A hall
    have hu0pc : u0.pc = a0 + (siteIG nov base as L (2 * (as.length - L))).size := by rw [hu0]; simp [hpc1]; omega
    have hPs : ∀ k x, (stkCode base L (as.length - L))[k]? = some x → P[a0 + (siteIG nov base as L (2 * (as.length - L))).size + k]? = some x := by
      intro k x hk
      have hk2 : k < 2 * (as.length - L) := by
        have := (Array.getElem?_eq_some_iff.mp hk).1
        rw [stkCode_size] at this; exact this
      have := hG ((siteIG nov base as L (2 * (as.length - L))).size + k) x (by rw [siteS_stk nov base as L t k hk2]; exact hk)
      rwa [← Nat.add_assoc] at this
    obtain ⟨w, hw, wp, wo, wm, wl, wk, wr⟩ := stk_ok base L (fun j => (as[L + j]?.map (sem ρ)).getD none) P
      (a0 + (siteIG nov base as L (2 * (as.length - L))).size) (as.length - L) hPs u0 hu0pc (by
        intro j hj
        have h1' : L + j < as.length := by omega
        have := hsl1 (L + j) h1'
        simp [hu0, List.getElem?_eq_getElem h1', Nat.add_assoc] at this ⊢
        exact this)
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.bl t) w := ⟨_, rfl⟩
    have u1pc : u1.pc = af := by
      simp [hu1, step2, wp]; omega
    have u1lr : u1.lr = a0 + (siteIG nov base as L (2 * (as.length - L))).size + (2 * (as.length - L)) + 1 := by simp [hu1, step2, wp, wl, hu0]
    have g1 : Steps2 P w u1 := by
      rw [hu1]; exact Steps2.go' _ (a0 + (siteIG nov base as L (2 * (as.length - L))).size + (2 * (as.length - L))) (by rw [wp])
        (by simpa [Nat.add_assoc] using hG _ _ (siteS_bl nov base as L t)) (Steps2.refl _)
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hF u1 u1pc hall (by
      intro k hk hkL
      have hk9 : k ≠ 9 := by omega
      simp [hu1, step2, wr k hk9, hu0]; exact hr1 k hk hkL) (by
      intro j hj
      have := wo j (by omega)
      simp [hu1, step2]; rw [this]; simp [List.getElem?_eq_getElem hj])
    have hvall : (as.map (sem ρ)).all Option.isSome = true := (all_some_iff ρ as).2 hall
    have hcs : callSem F (as.map (sem ρ)) = F (as.map (sem ρ)) := by simp [callSem, hvall]
    have u2pc : u2.pc = a0 + (siteIG nov base as L (2 * (as.length - L))).size + (2 * (as.length - L)) + 1 := by rw [p2, u1lr]
    have hmk : ∀ k < base, u2.m k = s.m k := by
      intro k hk; rw [m2]; simp [hu1, step2, wm, hu0]; exact hm1 k hk
    have hstk2 : u2.stk = s.stk := by rw [k2]; simp [hu1, step2, wk, hu0, hstk]
    by_cases hany : as.any (mb nov) = true
    · obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.b 2)) u2 := ⟨_, rfl⟩
      have g3 : Steps2 P u2 u3 := by
        rw [hu3]; exact Steps2.go' _ (a0 + ((siteIG nov base as L (2 * (as.length - L))).size + (2 * (as.length - L)) + 1)) (by rw [u2pc]; omega)
          (hG _ _ (siteS_b2 nov base as L t hany)) (Steps2.refl _)
      refine ⟨u3, hemb.trans (hw.trans (g1.trans (g2.trans g3))), ?_, ?_, ?_, ?_⟩
      · simp [hu3, step2, step, u2pc, siteS_size, hany]; omega
      · rw [hcs]; simp [hu3, step2, step, r2]
      · intro k hk; simp [hu3, step2, step]; exact hmk k hk
      · simp [hu3, step2, step, hstk2]
    · refine ⟨u2, hemb.trans (hw.trans (g1.trans g2)), ?_, ?_, hmk, hstk2⟩
      · rw [u2pc, siteS_size]; simp [hany]; omega
      · rw [hcs]; exact r2
  · have hex : ∃ a ∈ as, sem ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
      cases h : sem ρ a with
      | none => exact absurd ⟨a, ha, h⟩ hn
      | some z => exact ⟨z, rfl⟩))
    have hpc1 := B hex
    have hany : as.any (mb nov) = true := by
      obtain ⟨a, ha, hn⟩ := hex
      cases h : mb nov a with
      | true => simp [List.any_eq_true]; exact ⟨a, ha, h⟩
      | false =>
          obtain ⟨z, hz⟩ := mb_sound nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs a (hlits a ha) h
          rw [hn] at hz; cases hz
    have hu0pc : u0.pc = a0 + ((siteIG nov base as L (2 * (as.length - L))).size + (2 * (as.length - L)) + 2) := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.movz 0)) u0 := ⟨_, rfl⟩
    have g3 : Steps2 P u0 u3 := by
      rw [hu3]; exact Steps2.go' _ (a0 + ((siteIG nov base as L (2 * (as.length - L))).size + (2 * (as.length - L)) + 2)) hu0pc
        (hG _ _ (siteS_mz nov base as L t hany)) (Steps2.refl _)
    have hcs : callSem F (as.map (sem ρ)) = none := by
      have : (as.map (sem ρ)).all Option.isSome = false := by
        cases h : (as.map (sem ρ)).all Option.isSome with
        | false => rfl
        | true => exact absurd ((all_some_iff ρ as).1 h) hall
      simp [callSem, this]
    refine ⟨u3, hemb.trans g3, ?_, ?_, ?_, ?_⟩
    · simp [hu3, step2, step, hu0pc, siteS_size, hany]; omega
    · rw [hcs]; simp [hu3, step2, step, St.set, hu0]; rfl
    · intro k hk; simp [hu3, step2, step, St.set, hu0]; exact hm1 k hk
    · simp [hu3, step2, step, St.set, hu0, hstk]

/-- 呼ばれる側の環境: 引数の値の並びから(`!_` や範囲外は 0 で埋める。全部が値のときだけ使う) -/
def envOf (vs : List (Option Int)) (k : Nat) : Option Int :=
  match vs[k]? with
  | some (some z) => some z
  | _ => some 0

theorem envOf_inR (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (as : List E) (hl : ∀ a ∈ as, a.lits) (k : Nat) :
    InR (envOf (as.map (sem ρ)) k) := by
  unfold envOf
  cases h : (as.map (sem ρ))[k]? with
  | none => intro z hz; simp at hz; subst hz; unfold M; omega
  | some v =>
      cases v with
      | none => intro z hz; simp at hz; subst hz; unfold M; omega
      | some z0 =>
          simp only [List.getElem?_map] at h
          cases hk : as[k]? with
          | none => rw [hk] at h; simp at h
          | some a =>
              rw [hk] at h
              simp at h
              have ha : a ∈ as := List.mem_of_getElem? hk
              have := sem_inR ρ hρ a (hl a ha)
              rw [h] at this
              exact this

theorem envOf_val (ρ : Nat → Option Int) (as : List E) (k : Nat) (hk : k < as.length)
    (hall : ∀ a ∈ as, ∃ z, sem ρ a = some z) : envOf (as.map (sem ρ)) k = sem ρ as[k] := by
  unfold envOf
  obtain ⟨z, hz⟩ := hall as[k] (List.getElem_mem hk)
  simp [List.getElem?_eq_getElem hk, hz]

theorem call_fcode_ok (nov : AOp → E → E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits ∧ a.maxVar ≤ base)
    (e : E) (he : e.lits) (hev : e.maxVar ≤ as.length)
    (P : Array I2) (a0 af : Nat) (t : Int)
    (ht : t = (af : Int) - ((a0 : Int) + ((siteI nov base as).size : Nat)))
    (hG : ∀ k x, (site nov base as t)[k]? = some x → P[a0 + k]? = some x)
    (hC : ∀ k x, (fcode nov as.length e)[k]? = some x → P[af + k]? = some x)
    (s : St) (hs : s.pc = a0) (hm : ∀ k < base, s.m k = encode (ρ k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a0 + (site nov base as t).size ∧
      s'.r 0 = encode (callSem (fun vs => sem (envOf vs) e) (as.map (sem ρ))) ∧
      (∀ k < base, s'.m k = s.m k) ∧ s'.stk = s.stk := by
  refine site_ok nov hnov ρ hρ hvs base as hl P a0 af _ t ht hG ?_ s hs hm
  intro s' hpc hall hr
  have hvs' : ∀ k, ∃ z, envOf (as.map (sem ρ)) k = some z := by
    intro k; unfold envOf
    cases h : (as.map (sem ρ))[k]? with
    | none => exact ⟨0, rfl⟩
    | some v => cases v with
      | none => exact ⟨0, rfl⟩
      | some z => exact ⟨z, rfl⟩
  exact fcode_ok_at nov hnov (envOf (as.map (sem ρ))) (envOf_inR ρ hρ as (fun a ha => (hl a ha).1)) hvs'
    as.length e he hev P af hC s' hpc (by
      intro k hk; rw [envOf_val ρ as k hk hall]; exact hr k hk)


/-! ### 呼びを含む式(`E.call1`/`E.call2`)の意味 `sem2` と命令列 `compileS2`、その意味保存 `compileS2_ok`
呼びのある式の木は、絶対位置の `Steps2`(大きな列 `P`)で扱う。呼びの無い部分(`neg`/`op`/`cmp` の尾など)は、今までの `Steps` の補題を `embed_at` で `P` の道にして使う。
呼び先の契約(`hcall`: 引数が全部値なら `ret` で戻り、`x0` に `Φ f 引数`、枠・`stk` は元のまま)は仮定に取る。 -/

/-- 実引数の鎖 `acons x (acons y … anil)` を式の並びにする(鎖でなければ空) -/
def E.argList : E → List E
  | .acons a r => a :: r.argList
  | _ => []

mutual
/-- 呼びを含む式の意味。関数表 `Φ f vs`(引数が全部値のときの `f` の答え)を取る -/
def sem2 (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) : E → Option Int
  | .lit n => clamp n
  | .var k => ρ k
  | .op o l r => arith o (sem2 Φ ρ l) (sem2 Φ ρ r)
  | .neg e => (sem2 Φ ρ e).map (fun a => -a)
  | .cmp c l r => cmpSem c (sem2 Φ ρ l) (sem2 Φ ρ r)
  | .call1 f a => callSem (Φ f) [sem2 Φ ρ a]
  | .call2 f a b => callSem (Φ f) [sem2 Φ ρ a, sem2 Φ ρ b]
  | .anil => none                      -- 鎖は `callN` の中だけ。単独では未対応
  | .acons _ _ => none
  | .callN f args => callSem (Φ f) (semArgs Φ ρ args)   -- 段階 2: 意味を定義(`lits2` は段階 3 まで偽のまま)

/-- 実引数の鎖の意味(左から順の値の並び) -/
def semArgs (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) : E → List (Option Int)
  | .acons a r => sem2 Φ ρ a :: semArgs Φ ρ r
  | _ => []
end

mutual
/-- 呼びを許す版の `lits`(字面が範囲の中) -/
def E.lits2c : E → Prop
  | .lit n => -M ≤ n ∧ n ≤ M
  | .var _ => True
  | .op _ l r => l.lits2c ∧ r.lits2c
  | .neg e => e.lits2c
  | .cmp _ l r => l.lits2c ∧ r.lits2c
  | .call1 _ a => a.lits2c
  | .call2 _ a b => a.lits2c ∧ b.lits2c
  | .anil => False
  | .acons _ _ => False
  | .callN _ args => args.litsAc

/-- 実引数の鎖の `lits2c`(各引数が `lits2c`) -/
def E.litsAc : E → Prop
  | .acons a r => a.lits2c ∧ r.litsAc
  | .anil => True
  | _ => False
end

theorem sem2_lits (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) :
    ∀ e : E, e.lits → sem2 Φ ρ e = sem ρ e
  | .lit n, _ => rfl
  | .var k, _ => rfl
  | .op o l r, h => by simp [sem2, sem, sem2_lits Φ ρ l h.1, sem2_lits Φ ρ r h.2]
  | .neg e, h => by simp [sem2, sem, sem2_lits Φ ρ e h]
  | .cmp c l r, h => by simp [sem2, sem, sem2_lits Φ ρ l h.1, sem2_lits Φ ρ r h.2]
  | .call1 _ _, h => h.elim
  | .call2 _ _ _, h => h.elim

theorem lits_lits2c : ∀ e : E, e.lits → e.lits2c
  | .lit n, h => h
  | .var k, _ => trivial
  | .op o l r, h => ⟨lits_lits2c l h.1, lits_lits2c r h.2⟩
  | .neg e, h => lits_lits2c e h
  | .cmp c l r, h => ⟨lits_lits2c l h.1, lits_lits2c r h.2⟩
  | .call1 _ _, h => h.elim
  | .call2 _ _ _, h => h.elim

mutual
theorem sem2_inRc (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) : ∀ e : E, e.lits2c → InR (sem2 Φ ρ e)
  | .lit n, _ => InR_clamp n
  | .var k, _ => hρ k
  | .op o l r, h => InR_arith o _ _ (sem2_inRc Φ hΦ ρ hρ l h.1) (sem2_inRc Φ hΦ ρ hρ r h.2)
  | .neg e, h => InR_neg _ (sem2_inRc Φ hΦ ρ hρ e h)
  | .cmp c l r, h => InR_cmp c _ _ (sem2_inRc Φ hΦ ρ hρ l h.1)
  | .call1 f a, h => by
      have hin := sem2_inRc Φ hΦ ρ hρ a h
      unfold sem2 callSem; split
      · exact hΦ _ _ (by intro v hv; simp at hv; subst hv; exact hin)
      · intro z hz; cases hz
  | .call2 f a b, h => by
      have hin := sem2_inRc Φ hΦ ρ hρ a h.1
      have hin' := sem2_inRc Φ hΦ ρ hρ b h.2
      unfold sem2 callSem; split
      · exact hΦ _ _ (by intro v hv; simp at hv; cases hv with | inl h => subst h; exact hin | inr h => subst h; exact hin')
      · intro z hz; cases hz
  | .callN f args, h => by
      have hin := semArgs_inR Φ hΦ ρ hρ args h
      unfold sem2 callSem; split
      · exact hΦ _ _ hin
      · intro z hz; cases hz
  | .anil, h => by simp [E.lits2c] at h
  | .acons _ _, h => by simp [E.lits2c] at h

/-- 実引数の鎖の値は、どれも範囲の中 -/
theorem semArgs_inR (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) : ∀ args : E, args.litsAc → ∀ v ∈ semArgs Φ ρ args, InR v
  | .acons a r, h, v, hv => by
      simp only [semArgs, List.mem_cons] at hv
      cases hv with
      | inl hv => subst hv; exact sem2_inRc Φ hΦ ρ hρ a h.1
      | inr hv => exact semArgs_inR Φ hΦ ρ hρ r h.2 v hv
  | .anil, _, v, hv => by simp [semArgs] at hv
  | .lit _, h, _, _ => by simp [E.litsAc] at h
  | .var _, h, _, _ => by simp [E.litsAc] at h
  | .op _ _ _, h, _, _ => by simp [E.litsAc] at h
  | .neg _, h, _, _ => by simp [E.litsAc] at h
  | .cmp _ _ _, h, _, _ => by simp [E.litsAc] at h
  | .call1 _ _, h, _, _ => by simp [E.litsAc] at h
  | .call2 _ _ _, h, _, _ => by simp [E.litsAc] at h
  | .callN _ _, h, _, _ => by simp [E.litsAc] at h
end

theorem cst_sound2 (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) : ∀ (e : E) (v : Int), cst e = some v → sem2 Φ ρ e = some v
  | .lit n, v, h => by simpa [cst, sem2] using h
  | .var _, v, h => by simp [cst] at h
  | .cmp _ _ _, v, h => by simp [cst] at h
  | .call1 _ _, v, h => by simp [cst] at h
  | .call2 _ _ _, v, h => by simp [cst] at h
  | .neg e, v, h => by
      simp only [cst] at h
      cases hc : cst e with
      | none => simp [hc] at h
      | some a =>
          simp only [hc, Option.map_some, Option.some.injEq] at h
          have := cst_sound2 Φ ρ e a hc
          simp [sem2, this, h]
  | .op o l r, v, h => by
      cases o <;> simp only [cst] at h
      all_goals first
        | (simp at h; done)
        | (cases hl : cst l with
            | none => simp [hl] at h
            | some a =>
                cases hr : cst r with
                | none => simp [hl, hr] at h
                | some b =>
                    simp only [hl, hr] at h
                    have e1 := cst_sound2 Φ ρ l a hl
                    have e2 := cst_sound2 Φ ρ r b hr
                    simp [sem2, e1, e2, arith, h])

/-- 呼びを含む式でも、値域の解析 `novR` は健全(両辺が定数のとき、その値で) -/
theorem novR_sound2 (Φ : Nat → List (Option Int) → Option Int) : ∀ o l r, novR o l r = true →
    ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z := by
  intro o l r h ρ a b ha hb
  unfold novR at h
  cases hl : cst l with
  | none => simp [hl] at h
  | some a' =>
      cases hr : cst r with
      | none => simp [hl, hr] at h
      | some b' =>
          simp only [hl, hr] at h
          have e1 := cst_sound2 Φ ρ l a' hl
          have e2 := cst_sound2 Φ ρ r b' hr
          rw [ha] at e1; rw [hb] at e2
          cases e1; cases e2
          cases hz : arithInt o a b with
          | none => simp [hz] at h
          | some z => exact ⟨z, rfl⟩


theorem nzlit_lits : ∀ r : E, nzlit r = true → r.lits2c → r.lits
  | .lit n, _, h => h
  | .neg (.lit n), _, h => h
  | .var _, h, _ => by simp [nzlit] at h
  | .op _ _ _, h, _ => by simp [nzlit] at h
  | .cmp _ _ _, h, _ => by simp [nzlit] at h
  | .call1 _ _, h, _ => by simp [nzlit] at h
  | .call2 _ _ _, h, _ => by simp [nzlit] at h
  | .neg (.var _), h, _ => by simp [nzlit] at h
  | .neg (.op _ _ _), h, _ => by simp [nzlit] at h
  | .neg (.neg _), h, _ => by simp [nzlit] at h
  | .neg (.cmp _ _ _), h, _ => by simp [nzlit] at h
  | .neg (.call1 _ _), h, _ => by simp [nzlit] at h
  | .neg (.call2 _ _ _), h, _ => by simp [nzlit] at h

theorem mb_sound2c_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hv : ∀ k, ∃ z, ρ k = some z) :
    ∀ e : E, e.lits2c → mb nov e = false → ∃ z, sem2 Φ ρ e = some z
  | .lit n, h, _ => by
      have h' : -M ≤ n ∧ n ≤ M := h
      exact ⟨n, by simp [sem2, clamp, h']⟩
  | .var k, _, _ => hv k
  | .neg e, h, hm => by
      obtain ⟨z, hz⟩ := mb_sound2c_at nov Φ hΦ ρ hnov hρ hv e h (by simpa [mb] using hm)
      exact ⟨-z, by simp [sem2, hz]⟩
  | .call1 _ _, _, hm => by simp [mb] at hm
  | .call2 _ _ _, _, hm => by simp [mb] at hm
  | .op o l r, h, hm => by
      have hl' := h.1
      have hr' := h.2
      by_cases hd' : (o = .div ∨ o = .mod) ∧ nov o l r = false
      · obtain ⟨hd, hnf⟩ := hd'
        have hm' : (mb nov l && mb nov r || !nzlit r) = false := by rcases hd with rfl | rfl <;> simpa [mb, hnf] using hm
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hm'
        obtain ⟨_, hnz⟩ := hm'
        have hrl := nzlit_lits r hnz hr'
        obtain ⟨n, hn', hn, _⟩ := nz_sem ρ r hrl hnz
        rw [← sem2_lits Φ ρ r hrl] at hn'
        cases hsl : sem2 Φ ρ l with
        | none => exact ⟨n, by show arith o (sem2 Φ ρ l) (sem2 Φ ρ r) = some n; rw [hsl, hn']; rfl⟩
        | some a =>
            obtain ⟨z, hz⟩ := arithInt_nz o a n (hsl ▸ sem2_inRc Φ hΦ ρ hρ l hl') hn hd
            exact ⟨z, by show arith o (sem2 Φ ρ l) (sem2 Φ ρ r) = some z; rw [hsl, hn']; simpa [arith] using hz⟩
      · have hm' : (!nov o l r || (mb nov l && mb nov r)) = false := by
          cases hno : nov o l r <;> cases o <;> simp_all [mb]
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.not_not] at hm'
        obtain ⟨hn, hlr⟩ := hm'
        have hk := hnov o l r hn
        by_cases hml : mb nov l = false
        · obtain ⟨a, ha⟩ := mb_sound2c_at nov Φ hΦ ρ hnov hρ hv l hl' hml
          cases hsr : sem2 Φ ρ r with
          | none => exact ⟨a, by simp [sem2, ha, hsr, arith]⟩
          | some b => obtain ⟨z, hz⟩ := hk a b ha hsr; exact ⟨z, by simp [sem2, ha, hsr, arith, hz]⟩
        · have hmr : mb nov r = false := by simpa [hml] using hlr
          obtain ⟨b, hb⟩ := mb_sound2c_at nov Φ hΦ ρ hnov hρ hv r hr' hmr
          cases hsl : sem2 Φ ρ l with
          | none => exact ⟨b, by simp [sem2, hb, hsl, arith]⟩
          | some a => obtain ⟨z, hz⟩ := hk a b hsl hb; exact ⟨z, by simp [sem2, hb, hsl, arith, hz]⟩



theorem mb_sound2c (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hv : ∀ k, ∃ z, ρ k = some z) :
    ∀ e : E, e.lits2c → mb nov e = false → ∃ z, sem2 Φ ρ e = some z := mb_sound2c_at nov Φ hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hv

def loadCodeD (base d : Nat) : Nat → Array I
  | 0 => #[]
  | n + 1 => loadCodeD base d n ++ #[I.ldr n (base + d + n)]

theorem loadCodeD_size (base d n : Nat) : (loadCodeD base d n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loadCodeD, ih]

/-- 遅い字面: `|n| < 2^62` の字面の実引数は、評価も枠への書きもせず、`bl` の直前に `movi` で入れる -/
def lateN : E → Option Int
  | .lit n => if -(2 ^ 62 : Int) < n ∧ n < 2 ^ 62 then some n else none
  | _ => none

def lateAt (as : List E) (k : Nat) : Option Int := (as[k]?).bind lateN

/-- 読みの列(遅い引数は `movi`、ほかは枠から `ldr`) -/
def loadI (base d : Nat) (lt : Nat → Option Int) (n : Nat) : I :=
  match lt n with | some c => I.movi n c | none => I.ldr n (base + d + n)

def loadCodeL (base d : Nat) (lt : Nat → Option Int) : Nat → Array I
  | 0 => #[]
  | n + 1 => loadCodeL base d lt n ++ #[loadI base d lt n]

theorem loadCodeL_size (base d : Nat) (lt : Nat → Option Int) (n : Nat) : (loadCodeL base d lt n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loadCodeL, ih]

theorem lateAt_get (as : List E) (j : Nat) (hj : j < as.length) : lateAt as j = lateN as[j] := by
  simp [lateAt, List.getElem?_eq_getElem hj]

theorem lateN_mb (nov : AOp → E → E → Bool) (e : E) (c : Int) (h : lateN e = some c) : mb nov e = false := by
  cases e <;> simp [lateN] at h <;> simp [mb]

theorem lateN_sem (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) (e : E) (c : Int)
    (h : lateN e = some c) : sem2 Φ ρ e = some c := by
  cases e <;> simp [lateN] at h
  rename_i n
  obtain ⟨⟨h1, h2⟩, rfl⟩ := h
  have : (2 : Int) ^ 62 ≤ M := by unfold M; decide
  simp [sem2, clamp]; omega

/-- 遅い字面を持つ呼びの尾の I の部分 -/
def tailIL (nov : AOp → E → E → Bool) (base : Nat) (d : Nat) (as : List E) : Array I :=
  (if as.any (mb nov) then #[I.movz 13] else #[]) ++
      guardCode nov base as d ((guardCode nov base as d 0).size + as.length + 2) ++
        loadCodeL base d (lateAt as) as.length

/-- 呼びの尾の I の部分: `movz x13`(見張りがあれば)・`__` の見張り・`x0..` への読み -/
def tailI (nov : AOp → E → E → Bool) (base : Nat) (d : Nat) (as : List E) : Array I :=
  (if as.any (mb nov) then #[I.movz 13] else #[]) ++
      guardCode nov base as d ((guardCode nov base as d 0).size + as.length + 2) ++ loadCodeD base d as.length

theorem tailIL_size (nov : AOp → E → E → Bool) (base d : Nat) (as : List E) :
    (tailIL nov base d as).size = (tailI nov base d as).size := by
  simp [tailIL, tailI, loadCodeL_size, loadCodeD_size]

/-- 呼びの尾(引数を枠の `base+d+i` に置いたあと): `tailI`・`bl`・`b 終わり; UNIT: movz x0`。
`a'` はこの尾の絶対位置、`tgt f` は呼び先の絶対位置 -/
def siteTail (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) : Array I2 :=
  (tailIL nov base d as).map I2.base ++ #[I2.bl ((tgt f : Int) - ((a' : Int) + ((tailIL nov base d as).size : Nat)))] ++
    (if as.any (mb nov) then #[I2.base (I.b 2), I2.base (I.movz 0)] else #[])

/-- 遅い字面(`lateN`)になれる引数(9 個目以降も、実 asm と同じく `mov x9, #c` で渡す) -/
def lateAtS (as : List E) (k : Nat) : Option Int := lateAt as k

/-- スタック渡しの呼びの尾の `I` の部分(`x0..x7` への読みまで)。見張りの飛び先は、`sub sp`・スタックへの書き `2*(n-8)` 個・`bl`・`add sp` の後ろ -/
def tailILS (nov : AOp → E → E → Bool) (base d : Nat) (as : List E) : Array I :=
  (if as.any (mb nov) then #[I.movz 13] else #[]) ++
    guardCode nov base as d ((guardCode nov base as d 0).size + min 8 as.length + 2 * (as.length - 8) + 4) ++
      loadCodeL base d (lateAtS as) (min 8 as.length)

/-- スタック渡しの呼びの尾: 先頭 8 個は `x0..x7`、`sub sp`(`alloca`)、残りは `stkCodeL`(`ldr`/`movi x9; sto x9, j`)、`bl`、`add sp`(`alloca`) -/
def siteTailS (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) : Array I2 :=
  (tailILS nov base d as).map I2.base ++ #[I2.alloca] ++ stkCodeL base (d + 8) (fun j => lateAt as (8 + j)) (as.length - 8) ++
    #[I2.bl ((tgt f : Int) - ((a' : Int) + ((tailILS nov base d as).size + 1 + 2 * (as.length - 8) : Nat)))] ++ #[I2.alloca] ++
    (if as.any (mb nov) then #[I2.base (I.b 2), I2.base (I.movz 0)] else #[])

mutual
/-- 呼びを含む式のコード(`compileS` と同じ骨組み。`a` はこの列の絶対位置、`tgt` は関数の位置) -/
def compileS2 (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) : Nat → Nat → E → Array I2
  | _, _, .lit n => #[I2.base (I.movi 0 n)]
  | _, _, .var k => #[I2.base (I.ldr 0 k)]
  | _, _, .neg (.lit n) => #[I2.base (I.movi 0 (-n))]
  | a, d, .neg e => compileS2 nov base tgt a d e ++ (negTail (mb nov e)).map I2.base
  | a, d, .cmp c l r =>
      let d1 := if simpleR l = true then d else d + 1
      let PL : Array I2 := if simpleR l = true then #[] else compileS2 nov base tgt a d l ++ #[I2.base (I.str 0 (base + d))]
      let PR : Array I2 := if simpleR r = true then #[] else
        compileS2 nov base tgt (a + PL.size) d1 r ++ #[I2.base (I.str 0 (base + d1))]
      PL ++ PR ++ (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)]
        ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d))).map I2.base
  | a, d, .op o l r =>
      if simpleR r = true then
        compileS2 nov base tgt a d l ++ (#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base
      else
        let L := compileS2 nov base tgt a d l
        let R := compileS2 nov base tgt (a + L.size + 1) (d + 1) r
        L ++ #[I2.base (I.str 0 (base + d))] ++ R
          ++ (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base
  | a, d, .call1 f x =>
      let X : Array I2 := if (lateN x).isSome then #[] else
        compileS2 nov base tgt a d x ++ #[I2.base (I.str 0 (base + d))]
      X ++ siteTail nov base tgt (a + X.size) d f [x]
  | a, d, .call2 f x y =>
      let X : Array I2 := if (lateN x).isSome then #[] else
        compileS2 nov base tgt a d x ++ #[I2.base (I.str 0 (base + d))]
      let Y : Array I2 := if (lateN y).isSome then #[] else
        compileS2 nov base tgt (a + X.size) (d + 1) y ++ #[I2.base (I.str 0 (base + (d + 1)))]
      X ++ Y ++ siteTail nov base tgt (a + X.size + Y.size) d f [x, y]
  | _, _, .anil => #[I2.base (I.movi 0 0)]   -- (段階 1: `callN` のコードは未実装。空でない列を置く)
  | _, _, .acons _ _ => #[I2.base (I.movi 0 0)]
  | a, d, .callN f args =>
      if args.argList.length ≤ 8 then
        let X := compileArgs nov base tgt a d args
        X ++ siteTail nov base tgt (a + X.size) d f args.argList
      else
        let X := compileArgsS nov base tgt 0 a d args
        X ++ siteTailS nov base tgt (a + X.size) d f args.argList

/-- 実引数の鎖のコード: 各引数(遅い字面でなければ)を評価して枠の `base+d+i` に置く -/
def compileArgs (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) : Nat → Nat → E → Array I2
  | a, d, .acons x r =>
      let X : Array I2 := if (lateN x).isSome then #[] else
        compileS2 nov base tgt a d x ++ #[I2.base (I.str 0 (base + d))]
      X ++ compileArgs nov base tgt (a + X.size) (d + 1) r
  | _, _, _ => #[]

/-- 9 個以上の引数用(`i` は引数の添字): 添字 `≥ 8` の引数は字面でも枠に評価して置く -/
def compileArgsS (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) : Nat → Nat → Nat → E → Array I2
  | i, a, d, .acons x r =>
      let X : Array I2 := if (lateN x).isSome then #[] else
        compileS2 nov base tgt a d x ++ #[I2.base (I.str 0 (base + d))]
      X ++ compileArgsS nov base tgt (i + 1) (a + X.size) (d + 1) r
  | _, _, _, _ => #[]
end


/-! ### 置かれ方の補助 -/

theorem place_left {A B : Array I2} {P : Array I2} {a : Nat}
    (h : ∀ k x, (A ++ B)[k]? = some x → P[a + k]? = some x) : ∀ k x, A[k]? = some x → P[a + k]? = some x := by
  intro k x hk
  apply h
  have : k < A.size := by
    cases Nat.lt_or_ge k A.size with
    | inl h => exact h
    | inr h => simp [Array.getElem?_eq_none h] at hk
  simpa [Array.getElem?_append_left this] using hk

theorem place_right {A B : Array I2} {P : Array I2} {a : Nat}
    (h : ∀ k x, (A ++ B)[k]? = some x → P[a + k]? = some x) : ∀ k x, B[k]? = some x → P[(a + A.size) + k]? = some x := by
  intro k x hk
  have := h (A.size + k) x (by simpa [Array.getElem?_append_right (Nat.le_add_right A.size k)] using hk)
  simpa [Nat.add_assoc] using this

theorem embed_at {q : Array I} {s c : St} (h : Steps q { s with pc := 0 } c) (P : Array I2) (b : Nat) (hs : s.pc = b)
    (hP : ∀ k x, (q.map I2.base)[k]? = some x → P[b + k]? = some x) :
    Steps2 P s { c with pc := c.pc + b } := by
  have hP' : ∀ i (hi : i < q.size), ∃ h : b + i < P.size, P[b + i] = I2.base q[i] := by
    apply emb_hP
    intro i hi
    exact hP i _ (by simp [hi])
  have := Steps2.embed h P b hP'
  have e : ({ { s with pc := 0 } with pc := ({ s with pc := 0 } : St).pc + b } : St) = s := by
    cases s; simp_all
  rw [e] at this; exact this


/-- `op` の尾(右が字面・変数): 左の値 `vl` が `x0` にあるとき、`mov x9,x0; rld r; tplW`(`compileS_ok` `op` (fun o l r h => の o l r h `op`) の簡単な右の場合を切り出したもの) -/
theorem opTailS_ok (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (base : Nat) (o : AOp) (ml mr : Bool) (r : E)
    (vl : Option Int) (hsr : simpleR r = true) (hlr : r.lits) (hv : r.maxVar ≤ base)
    (s : St) (hs : s.pc = 0) (hm : ∀ k < base, s.m k = encode (ρ k)) (h0 : s.r 0 = encode vl) (hl_in : InR vl)
    (hx : ml = false → ∃ z, vl = some z) (hy : mr = false → ∃ z, sem ρ r = some z) :
    ∃ s', Steps (#[I.mov 9 0] ++ #[rld r] ++ tplW o ml mr (nzlit r)) s s' ∧
      s'.pc = (#[I.mov 9 0] ++ #[rld r] ++ tplW o ml mr (nzlit r)).size ∧
      s'.r 0 = encode (arith o vl (sem ρ r)) ∧ s'.m = s.m := by
  let s2 : St := step (I.mov 9 0) s
  have h2 : Steps #[I.mov 9 0] s s2 := single _ _ hs
  have p2 : s2.pc = (#[I.mov 9 0] : Array I).size := by simp [s2, step, St.set, hs]
  let s3 : St := step (rld r) { s2 with pc := 0 }
  have hR := rld_ok ρ base r hsr hlr hv { s2 with pc := 0 } (by
    intro k hk; show s2.m k = _; simp [s2, step, St.set]; exact hm k hk)
  have hpc3 : s3.pc = 1 := by simpa using hR.2.1
  have h3 : Steps (#[I.mov 9 0] ++ #[rld r]) s { s3 with pc := (#[I.mov 9 0] ++ #[rld r]).size } :=
    Steps.append' h2 p2 (single _ _ rfl) hpc3
  have hr_in : InR (sem ρ r) := sem_inR ρ hρ r hlr
  have hs9 : s3.r 9 = encode vl := by
    rw [show s3.r 9 = _ from hR.2.2.1 9 (by omega)]
    simp [s2, step, St.set, h0]
  have hs10 : s3.r 10 = encode (sem ρ r) := hR.1
  have hs3m : s3.m = s.m := by
    rw [show s3.m = _ from hR.2.2.2]; simp [s2, step, St.set]
  let s5 : St := { s3 with pc := 0 }
  have h9' : s5.r 9 = encode vl := hs9
  have h10' : s5.r 10 = encode (sem ρ r) := hs10
  have hT := tplW_ok o ml mr (nzlit r) s5 rfl (s5.r 9) (s5.r 10) rfl rfl
    (fun hf => by
      obtain ⟨z, hz⟩ := hx hf
      rw [h9', hz]; exact encode_ne_niche z (hz ▸ hl_in))
    (fun hf => by
      obtain ⟨z, hz⟩ := hy hf
      rw [h10', hz]; exact encode_ne_niche z (hz ▸ hr_in))
    (fun hf => by rw [h10']; exact nz_enc ρ r hlr hf)
  have h5 : Steps (tplW o ml mr (nzlit r)) s5 (run (tplW o ml mr (nzlit r)) 30 s5) := run_steps _ _ _
  have hmm : (run (tplW o ml mr (nzlit r)) 30 s5).m = s5.m := Steps.m_eq (tplW_nostr o _ _ _) h5
  refine ⟨{ run (tplW o ml mr (nzlit r)) 30 s5 with pc := (#[I.mov 9 0] ++ #[rld r] ++ tplW o ml mr (nzlit r)).size },
    ?_, rfl, ?_, ?_⟩
  · exact Steps.append' h3 (by simp [hpc3]) h5 hT.2
  · simp only []
    rw [hT.1, h9', h10', decode_encode _ hl_in, decode_encode _ hr_in]
  · simp only []; rw [hmm]; exact hs3m

/-- `op` の尾(右が計算): 右の値 `vr` が `x0`、左の値 `vl` が枠 `slot` にあるとき、`mov x10,x0; ldr x9,[slot]; tplW` -/
theorem opTailN_ok (ρ : Nat → Option Int) (o : AOp) (ml mr : Bool) (r : E) (slot : Nat)
    (vl vr : Option Int) (s : St) (hs : s.pc = 0) (h0 : s.r 0 = encode vr) (hsl : s.m slot = encode vl)
    (hl_in : InR vl) (hr_in : InR vr)
    (hx : ml = false → ∃ z, vl = some z) (hy : mr = false → ∃ z, vr = some z)
    (hnz : nzlit r = true → encode vr ≠ 0) :
    ∃ s', Steps (#[I.mov 10 0, I.ldr 9 slot] ++ tplW o ml mr (nzlit r)) s s' ∧
      s'.pc = (#[I.mov 10 0, I.ldr 9 slot] ++ tplW o ml mr (nzlit r)).size ∧
      s'.r 0 = encode (arith o vl vr) ∧ s'.m = s.m := by
  let u : St := step (I.mov 10 0) s
  let s4 : St := step (I.ldr 9 slot) { u with pc := 0 }
  have h4 : Steps #[I.mov 10 0, I.ldr 9 slot] s { s4 with pc := 2 } := by
    have := Steps.append' (single (I.mov 10 0) s hs) (by simp [u, step, St.set, hs])
      (single (I.ldr 9 slot) { u with pc := 0 } rfl) (by simp [s4, step, St.set])
    simpa using this
  have hm9 : s4.r 9 = encode vl := by simp [s4, u, step, St.set, hsl]
  have hm10 : s4.r 10 = encode vr := by simp [s4, u, step, St.set, h0]
  let s5 : St := { s4 with pc := 0 }
  have h9' : s5.r 9 = encode vl := hm9
  have h10' : s5.r 10 = encode vr := hm10
  have hT := tplW_ok o ml mr (nzlit r) s5 rfl (s5.r 9) (s5.r 10) rfl rfl
    (fun hf => by
      obtain ⟨z, hz⟩ := hx hf
      rw [h9', hz]; exact encode_ne_niche z (hz ▸ hl_in))
    (fun hf => by
      obtain ⟨z, hz⟩ := hy hf
      rw [h10', hz]; exact encode_ne_niche z (hz ▸ hr_in))
    (fun hf => by rw [h10']; exact hnz hf)
  have h5 : Steps (tplW o ml mr (nzlit r)) s5 (run (tplW o ml mr (nzlit r)) 30 s5) := run_steps _ _ _
  have hmm : (run (tplW o ml mr (nzlit r)) 30 s5).m = s5.m := Steps.m_eq (tplW_nostr o _ _ _) h5
  refine ⟨{ run (tplW o ml mr (nzlit r)) 30 s5 with pc := (#[I.mov 10 0, I.ldr 9 slot] ++ tplW o ml mr (nzlit r)).size },
    ?_, rfl, ?_, ?_⟩
  · exact Steps.append' h4 (by simp [s4, step, St.set]) h5 hT.2
  · simp only []
    rw [hT.1, h9', h10', decode_encode _ hl_in, decode_encode _ hr_in]
  · simp only []; rw [hmm]; simp [s5, s4, u, step, St.set]


mutual
/-- 呼びが止まる条件: 呼びの節で、引数がすべて値なら `Dom f 引数` が成り立つ(`Dom` は「`f` がこの引数で止まる」) -/
def Term (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) : E → Prop
  | .lit _ => True
  | .var _ => True
  | .op _ l r => Term Φ Dom ρ l ∧ Term Φ Dom ρ r
  | .neg e => Term Φ Dom ρ e
  | .cmp _ l r => Term Φ Dom ρ l ∧ Term Φ Dom ρ r
  | .call1 f a => Term Φ Dom ρ a ∧ ((∀ v ∈ [sem2 Φ ρ a], ∃ z, v = some z) → Dom f [sem2 Φ ρ a])
  | .call2 f a b => Term Φ Dom ρ a ∧ Term Φ Dom ρ b ∧
      ((∀ v ∈ [sem2 Φ ρ a, sem2 Φ ρ b], ∃ z, v = some z) → Dom f [sem2 Φ ρ a, sem2 Φ ρ b])
  | .anil => False
  | .acons _ _ => False
  | .callN f args => TermA Φ Dom ρ args ∧
      ((∀ v ∈ semArgs Φ ρ args, ∃ z, v = some z) → Dom f (semArgs Φ ρ args))

/-- 実引数の鎖の `Term`(各引数が `Term`) -/
def TermA (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) : E → Prop
  | .acons a r => Term Φ Dom ρ a ∧ TermA Φ Dom ρ r
  | .anil => True
  | _ => False
end

/-- `compileS2` の保存(部分木の仮定の形)。`P` の `a` 番目に置かれた列を走ると、`x0` に `sem2` の表し方、`base+d` 未満の枠・積んだフレームは元のまま -/
def CompOk (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : E) (a d : Nat) : Prop :=
  ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
    (∀ k x, (compileS2 nov base tgt a d e)[k]? = some x → P[a + k]? = some x) → Term Φ Dom ρ e →
    ∃ s', Steps2 P s s' ∧ s'.pc = a + (compileS2 nov base tgt a d e).size ∧
      s'.r 0 = encode (sem2 Φ ρ e) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk

theorem compileS2_neg (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a d : Nat) (e : E)
    (hne : ∀ n, e ≠ .lit n) :
    compileS2 nov base tgt a d (.neg e) = compileS2 nov base tgt a d e ++ (negTail (mb nov e)).map I2.base := by
  cases e with
  | lit n => exact absurd rfl (hne n)
  | _ => simp [compileS2]

theorem neg2_ok_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : E) (a d : Nat) (he : e.lits2c) (hne : ∀ n, e ≠ .lit n)
    (ih : CompOk nov Φ Dom ρ base tgt P e a d) : CompOk nov Φ Dom ρ base tgt P (.neg e) a d := by
  intro s hs hm hG hTm
  rw [compileS2_neg nov base tgt a d e hne] at hG ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTm
  have hin : InR (sem2 Φ ρ e) := sem2_inRc Φ hΦ ρ hρ e he
  have hT := negTail_ok (mb nov e) { s1 with pc := 0 } rfl (sem2 Φ ρ e) hin r1
    (fun hf => mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs e he hf)
  have h5 : Steps (negTail (mb nov e)) { s1 with pc := 0 } (run (negTail (mb nov e)) 10 { s1 with pc := 0 }) :=
    run_steps _ _ _
  have hb := place_right hG
  have h6 := embed_at h5 P (a + (compileS2 nov base tgt a d e).size) p1 (by simpa using hb)
  have hls := Steps.ls_eq h5
  refine ⟨_, h1.trans h6, ?_, ?_, ?_, ?_⟩
  · have := hT.2.1; simp only [Array.size_append, Array.size_map] at this ⊢; omega
  · simp only []; rw [hT.1]; simp [sem2]
  · intro j hj; simp only []; rw [hT.2.2]; exact m1 j hj
  · simp only []; rw [hls.2]; exact k1



theorem neg2_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : E) (a d : Nat) (he : e.lits2c) (hne : ∀ n, e ≠ .lit n)
    (ih : CompOk nov Φ Dom ρ base tgt P e a d) : CompOk nov Φ Dom ρ base tgt P (.neg e) a d := neg2_ok_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt P e a d he hne ih

theorem simpleR_litsc : ∀ r : E, simpleR r = true → r.lits2c → r.lits
  | .lit n, _, h => h
  | .var _, _, _ => trivial
  | .neg (.lit n), _, h => h
  | .neg (.var _), h, _ => by simp [simpleR] at h
  | .neg (.op _ _ _), h, _ => by simp [simpleR] at h
  | .neg (.neg _), h, _ => by simp [simpleR] at h
  | .neg (.cmp _ _ _), h, _ => by simp [simpleR] at h
  | .neg (.call1 _ _), h, _ => by simp [simpleR] at h
  | .neg (.call2 _ _ _), h, _ => by simp [simpleR] at h
  | .op _ _ _, h, _ => by simp [simpleR] at h
  | .cmp _ _ _, h, _ => by simp [simpleR] at h
  | .call1 _ _, h, _ => by simp [simpleR] at h
  | .call2 _ _ _, h, _ => by simp [simpleR] at h

theorem nzlit_simple : ∀ r : E, nzlit r = true → simpleR r = true
  | .lit n, _ => rfl
  | .neg (.lit n), _ => rfl
  | .var _, h => by simp [nzlit] at h
  | .op _ _ _, h => by simp [nzlit] at h
  | .cmp _ _ _, h => by simp [nzlit] at h
  | .call1 _ _, h => by simp [nzlit] at h
  | .call2 _ _ _, h => by simp [nzlit] at h
  | .neg (.var _), h => by simp [nzlit] at h
  | .neg (.op _ _ _), h => by simp [nzlit] at h
  | .neg (.neg _), h => by simp [nzlit] at h
  | .neg (.cmp _ _ _), h => by simp [nzlit] at h
  | .neg (.call1 _ _), h => by simp [nzlit] at h
  | .neg (.call2 _ _ _), h => by simp [nzlit] at h

theorem op2_simple_ok_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (o : AOp) (l r : E) (a d : Nat) (hl : l.lits2c) (hr : r.lits2c)
    (hv : r.maxVar ≤ base) (hsr : simpleR r = true) (ih : CompOk nov Φ Dom ρ base tgt P l a d) :
    CompOk nov Φ Dom ρ base tgt P (.op o l r) a d := by
  intro s hs hm hG hTm
  have hc : compileS2 nov base tgt a d (.op o l r) = compileS2 nov base tgt a d l ++
      (#[I.mov 9 0] ++ #[rld r] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base := by
    simp [compileS2, hsr]
  rw [hc] at hG ⊢
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTm.1
  have hrl := simpleR_litsc r hsr hr
  have hin : InR (sem2 Φ ρ l) := sem2_inRc Φ hΦ ρ hρ l hl
  obtain ⟨s2, h2, q2, r2, m2⟩ := opTailS_ok ρ hρ base o (mb nov l) (mb nov r) r (sem2 Φ ρ l) hsr hrl hv
    { s1 with pc := 0 } rfl (by intro k hk; show s1.m k = _; rw [m1 k (by omega)]; exact hm k hk) r1 hin
    (fun hf => mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs l hl hf)
    (fun hf => by
      obtain ⟨z, hz⟩ := mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs r hr hf
      exact ⟨z, by rw [← sem2_lits Φ ρ r hrl]; exact hz⟩)
  have h6 := embed_at h2 P (a + (compileS2 nov base tgt a d l).size) p1 (by simpa using place_right hG)
  have hls := Steps.ls_eq h2
  refine ⟨_, h1.trans h6, ?_, ?_, ?_, ?_⟩
  · have := q2; simp only [Array.size_append, Array.size_map] at this ⊢; omega
  · simp only []; rw [r2]; show _ = encode (arith o (sem2 Φ ρ l) (sem2 Φ ρ r)); rw [sem2_lits Φ ρ r hrl]
  · intro j hj; simp only []; rw [m2]; exact m1 j hj
  · simp only []; rw [hls.2]; exact k1



theorem op2_simple_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (o : AOp) (l r : E) (a d : Nat) (hl : l.lits2c) (hr : r.lits2c)
    (hv : r.maxVar ≤ base) (hsr : simpleR r = true) (ih : CompOk nov Φ Dom ρ base tgt P l a d) :
    CompOk nov Φ Dom ρ base tgt P (.op o l r) a d := op2_simple_ok_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt P o l r a d hl hr hv hsr ih

theorem op2_gen_ok_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (o : AOp) (l r : E) (a d : Nat) (hl : l.lits2c) (hr : r.lits2c)
    (hsr : simpleR r = false)
    (ihl : CompOk nov Φ Dom ρ base tgt P l a d)
    (ihr : ∀ a', CompOk nov Φ Dom ρ base tgt P r a' (d + 1)) :
    CompOk nov Φ Dom ρ base tgt P (.op o l r) a d := by
  intro s hs hm hG hTm
  have hc : compileS2 nov base tgt a d (.op o l r) = compileS2 nov base tgt a d l ++ #[I2.base (I.str 0 (base + d))]
      ++ compileS2 nov base tgt (a + (compileS2 nov base tgt a d l).size + 1) (d + 1) r
      ++ (#[I.mov 10 0, I.ldr 9 (base + d)] ++ tplW o (mb nov l) (mb nov r) (nzlit r)).map I2.base := by
    simp [compileS2, hsr]
  rw [hc] at hG ⊢
  have hG1 := place_left hG
  have hG2 := place_left hG1
  have hGl := place_left hG2
  obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ihl s hs hm hGl hTm.1
  have hin : InR (sem2 Φ ρ l) := sem2_inRc Φ hΦ ρ hρ l hl
  have hin' : InR (sem2 Φ ρ r) := sem2_inRc Φ hΦ ρ hρ r hr
  -- str
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + d)) s1 := ⟨_, rfl⟩
  have e2pc : s2.pc = a + (compileS2 nov base tgt a d l).size + 1 := by simp [hs2, step, p1]
  have hstr : Steps2 P s1 s2 := by
    rw [hs2]
    exact Steps2.go' (I2.base (I.str 0 (base + d))) (a + (compileS2 nov base tgt a d l).size) p1
      (by simpa using place_right hG2 0 _ (by simp)) (Steps2.refl _)
  have s2m : ∀ j, s2.m j = if j = base + d then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
  have s2ls := step_ls (I.str 0 (base + d)) s1
  obtain ⟨s3, h3, p3, r3, m3, k3⟩ := ihr (a + (compileS2 nov base tgt a d l).size + 1) s2 e2pc (by
    intro k hk
    have : k ≠ base + d := by omega
    rw [s2m, if_neg this, m1 k (by omega)]; exact hm k hk) (by simpa [Nat.add_assoc] using place_right hG1) hTm.2
  obtain ⟨s4, h4, q4, r4, m4⟩ := opTailN_ok ρ o (mb nov l) (mb nov r) r (base + d) (sem2 Φ ρ l) (sem2 Φ ρ r)
    { s3 with pc := 0 } rfl r3 (by
      have a1 : s3.m (base + d) = s2.m (base + d) := m3 (base + d) (by omega)
      show s3.m (base + d) = _
      rw [a1, s2m, if_pos rfl, r1]) hin hin'
    (fun hf => mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs l hl hf)
    (fun hf => mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs r hr hf)
    (fun hf => by have := nzlit_simple r hf; rw [hsr] at this; cases this)
  have h6 := embed_at h4 P (a + (compileS2 nov base tgt a d l).size + 1 + (compileS2 nov base tgt (a + (compileS2 nov base tgt a d l).size + 1) (d + 1) r).size)
    p3 (by simpa [Nat.add_assoc] using place_right hG)
  have hls := Steps.ls_eq h4
  refine ⟨_, h1.trans (hstr.trans (h3.trans h6)), ?_, ?_, ?_, ?_⟩
  · have := q4; simp only [Array.size_append, Array.size_map, Array.size_singleton] at this ⊢; omega
  · simp only []; rw [r4]; rfl
  · intro j hj; simp only []; rw [m4]
    show s3.m j = _
    rw [m3 j (by omega), s2m, if_neg (by omega)]; exact m1 j hj
  · simp only []; rw [hls.2]; show s3.stk = _; rw [k3]; rw [hs2, s2ls.2]; exact k1



theorem op2_gen_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (o : AOp) (l r : E) (a d : Nat) (hl : l.lits2c) (hr : r.lits2c)
    (hsr : simpleR r = false)
    (ihl : CompOk nov Φ Dom ρ base tgt P l a d)
    (ihr : ∀ a', CompOk nov Φ Dom ρ base tgt P r a' (d + 1)) :
    CompOk nov Φ Dom ρ base tgt P (.op o l r) a d := op2_gen_ok_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt P o l r a d hl hr hsr ihl ihr

theorem ldOp_eq2 (ρ : Nat → Option Int) (base : Nat) (e : E) (dst slot : Nat) (v : Option Int)
    (hsim : simpleR e = true → e.lits ∧ e.maxVar ≤ base ∧ v = sem ρ e)
    (t : St) (hm : ∀ k < base, t.m k = encode (ρ k)) (hs : simpleR e = false → t.m slot = encode v) :
    step (ldOp e dst slot) t = ({ t with pc := t.pc + 1 } : St).set dst (encode v) := by
  by_cases h : simpleR e = true
  · obtain ⟨h1, h2, h3⟩ := hsim h
    rw [h3]
    exact ldOp_eq ρ base e dst slot h1 h2 t hm (fun hf => by rw [h] at hf; cases hf)
  · have h' : simpleR e = false := by simpa using h
    have := hs h'
    simp [ldOp, h', step, St.set, this]

/-- 比べの後半(`ldOp` 2 つと `cmpTail`)。左右の値 `vl` `vr` が(字面・変数なら直に、さもなくば枠から)取れるとき -/
theorem cmpRest_ok (ρ : Nat → Option Int) (base d d1 : Nat) (c : CmpOp) (ml mr : Bool) (l r : E) (vl vr : Option Int)
    (hsl : simpleR l = true → l.lits ∧ l.maxVar ≤ base ∧ vl = sem ρ l)
    (hsr : simpleR r = true → r.lits ∧ r.maxVar ≤ base ∧ vr = sem ρ r)
    (hl_in : InR vl) (hr_in : InR vr)
    (hx : ml = false → ∃ z, vl = some z) (hy : mr = false → ∃ z, vr = some z)
    (s : St) (hs : s.pc = 0) (hm : ∀ k < base, s.m k = encode (ρ k))
    (hslL : simpleR l = false → s.m (base + d) = encode vl)
    (hslR : simpleR r = false → s.m (base + d1) = encode vr) :
    ∃ s', Steps (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)] ++ cmpTail c ml mr (ldOp l 0 (base + d))) s s' ∧
      s'.pc = (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)] ++ cmpTail c ml mr (ldOp l 0 (base + d))).size ∧
      s'.r 0 = encode (cmpSem c vl vr) ∧ s'.m = s.m := by
  have eq9 := ldOp_eq2 ρ base l 9 (base + d) vl hsl s hm hslL
  let u1 : St := step (ldOp l 9 (base + d)) s
  have hu1 : u1 = ({ s with pc := s.pc + 1 } : St).set 9 (encode vl) := eq9
  have hmu1 : ∀ k < base, u1.m k = encode (ρ k) := by
    intro k hk; rw [hu1]; simpa [St.set] using hm k hk
  have hslR1 : simpleR r = false → ({ u1 with pc := 0 } : St).m (base + d1) = encode vr := by
    intro hf; rw [hu1]; simpa [St.set] using hslR hf
  have eq10 := ldOp_eq2 ρ base r 10 (base + d1) vr hsr { u1 with pc := 0 }
    (by intro k hk; exact hmu1 k hk) hslR1
  let u2 : St := step (ldOp r 10 (base + d1)) { u1 with pc := 0 }
  have hu2 : u2 = ({ { u1 with pc := 0 } with pc := 0 + 1 } : St).set 10 (encode vr) := eq10
  have h4 : Steps #[ldOp l 9 (base + d), ldOp r 10 (base + d1)] s { u2 with pc := 2 } := by
    have := Steps.append' (single (ldOp l 9 (base + d)) s hs) (by show u1.pc = 1; rw [hu1]; simp [hs])
      (single (ldOp r 10 (base + d1)) { u1 with pc := 0 } rfl) (by show u2.pc = 1; rw [hu2]; rfl)
    simpa using this
  let s5 : St := { u2 with pc := 0 }
  have h9' : s5.r 9 = encode vl := by simp [s5, hu2, hu1, St.set]
  have h10' : s5.r 10 = encode vr := by simp [s5, hu2, St.set]
  have hmu2 : s5.m = s.m := by simp [s5, hu2, hu1, St.set]
  have hvi : ∀ st : St, st.m = s5.m →
      step (ldOp l 0 (base + d)) st = ({ st with pc := st.pc + 1 } : St).set 0 (encode vl) := by
    intro st hst
    apply ldOp_eq2 ρ base l 0 (base + d) vl hsl st
    · intro k hk; rw [hst, hmu2]; exact hm k hk
    · intro hf; rw [hst, hmu2]; exact hslL hf
  obtain ⟨sD, hD, pD, rD, mD⟩ := cmpTail_ok c ml mr (ldOp l 0 (base + d)) s5 rfl
    (encode vl) (encode vr) h9' h10'
    (fun hf => by
      obtain ⟨z, hz⟩ := hx hf
      rw [hz]; exact encode_ne_niche z (hz ▸ hl_in))
    (fun hf => by
      obtain ⟨z, hz⟩ := hy hf
      rw [hz]; exact encode_ne_niche z (hz ▸ hr_in))
    hvi
  refine ⟨{ sD with pc := (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)] ++ cmpTail c ml mr (ldOp l 0 (base + d))).size },
    ?_, rfl, ?_, ?_⟩
  · exact Steps.append' h4 (by simp [hu2]) hD pD
  · show sD.r 0 = _
    rw [rD, decode_encode _ hl_in, decode_encode _ hr_in]
  · show sD.m = _; rw [mD, hmu2]


/-- 項の用意(`opB` の呼び対応版) -/
theorem prep2_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : E) (a' dd : Nat)
    (ih : CompOk nov Φ Dom ρ base tgt P e a' dd)
    (PE : Array I2) (hPE : PE = if simpleR e = true then #[] else compileS2 nov base tgt a' dd e ++ #[I2.base (I.str 0 (base + dd))])
    (s : St) (hs : s.pc = a') (hm : ∀ k < base, s.m k = encode (ρ k))
    (hG : ∀ k x, PE[k]? = some x → P[a' + k]? = some x) (hTe : Term Φ Dom ρ e) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a' + PE.size ∧ (∀ j < base + dd, s'.m j = s.m j) ∧
      (simpleR e = false → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧ s'.stk = s.stk := by
  by_cases hsim : simpleR e = true
  · rw [hPE, if_pos hsim]
    refine ⟨s, Steps2.refl _, ?_, ?_, ?_, rfl⟩
    · simp [hs]
    · intro _ _; rfl
    · intro hf; rw [hsim] at hf; cases hf
  · have hsim' : simpleR e = false := by simpa using hsim
    rw [hPE, if_neg hsim] at hG ⊢
    obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm (place_left hG) hTe
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + dd)) s1 := ⟨_, rfl⟩
    have hstr : Steps2 P s1 s2 := by
      rw [hs2]
      exact Steps2.go' (I2.base (I.str 0 (base + dd))) (a' + (compileS2 nov base tgt a' dd e).size) p1
        (by simpa using place_right hG 0 _ (by simp)) (Steps2.refl _)
    have s2m : ∀ j, s2.m j = if j = base + dd then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
    refine ⟨s2, h1.trans hstr, ?_, ?_, ?_, ?_⟩
    · simp [hs2, step, p1]; omega
    · intro j hj; rw [s2m, if_neg (by omega)]; exact m1 j hj
    · intro _; rw [s2m, if_pos rfl, r1]
    · rw [hs2, (step_ls _ _).2]; exact k1

theorem cmp2_ok_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (c : CmpOp) (l r : E) (a d : Nat) (hl : l.lits2c) (hr : r.lits2c)
    (hvl : l.maxVar ≤ base) (hvr : r.maxVar ≤ base)
    (ihl : ∀ a d, CompOk nov Φ Dom ρ base tgt P l a d) (ihr : ∀ a d, CompOk nov Φ Dom ρ base tgt P r a d) :
    CompOk nov Φ Dom ρ base tgt P (.cmp c l r) a d := by
  intro s hs hm hG hTm
  let d1 := if simpleR l = true then d else d + 1
  have hc : compileS2 nov base tgt a d (.cmp c l r) =
      (if simpleR l = true then #[] else compileS2 nov base tgt a d l ++ #[I2.base (I.str 0 (base + d))])
      ++ (if simpleR r = true then #[] else compileS2 nov base tgt
          (a + (if simpleR l = true then #[] else compileS2 nov base tgt a d l ++ #[I2.base (I.str 0 (base + d))]).size) d1 r
          ++ #[I2.base (I.str 0 (base + d1))])
      ++ (#[ldOp l 9 (base + d), ldOp r 10 (base + d1)]
        ++ cmpTail c (mb nov l) (mb nov r) (ldOp l 0 (base + d))).map I2.base := by
    simp [compileS2, d1]
  rw [hc] at hG ⊢
  have hG1 := place_left hG
  have hGL := place_left hG1
  have hGR := place_right hG1
  have hGT := place_right hG
  obtain ⟨sA, hA, pA, mA, eA, kA⟩ := prep2_ok nov Φ Dom ρ base tgt P l a d (ihl a d) _ rfl s hs hm hGL hTm.1
  obtain ⟨sB, hB, pB, mB, eB, kB⟩ := prep2_ok nov Φ Dom ρ base tgt P r _ d1 (ihr _ d1) _ rfl sA
    pA (by intro k hk; rw [mA k (by omega)]; exact hm k hk) hGR hTm.2
  have hin : InR (sem2 Φ ρ l) := sem2_inRc Φ hΦ ρ hρ l hl
  have hin' : InR (sem2 Φ ρ r) := sem2_inRc Φ hΦ ρ hρ r hr
  obtain ⟨sC, hC, qC, rC, mC⟩ := cmpRest_ok ρ base d d1 c (mb nov l) (mb nov r) l r (sem2 Φ ρ l) (sem2 Φ ρ r)
    (fun h => ⟨simpleR_litsc l h hl, hvl, (sem2_lits Φ ρ l (simpleR_litsc l h hl))⟩)
    (fun h => ⟨simpleR_litsc r h hr, hvr, (sem2_lits Φ ρ r (simpleR_litsc r h hr))⟩)
    hin hin'
    (fun hf => mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs l hl hf)
    (fun hf => mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs r hr hf)
    { sB with pc := 0 } rfl (by intro k hk; show sB.m k = _; rw [mB k (by (show k < base + d1; simp only [d1]; split <;> omega)), mA k (by omega)]; exact hm k hk)
    (fun hf => by
      have h1 : d1 = d + 1 := by simp [d1, hf]
      show sB.m (base + d) = _
      rw [mB (base + d) (by omega), eA hf])
    (fun hf => by exact eB hf)
  have h6 := embed_at hC P _ pB (by simpa [Nat.add_assoc] using hGT)
  refine ⟨_, hA.trans (hB.trans h6), ?_, ?_, ?_, ?_⟩
  · have := qC; simp only [Array.size_append, Array.size_map] at this pB ⊢; omega
  · simp only []; rw [rC]; rfl
  · intro j hj; simp only []; rw [mC]
    show sB.m j = _
    rw [mB j (by (show j < base + d1; simp only [d1]; split <;> omega)), mA j hj]
  · have hls := Steps.ls_eq hC
    simp only []; rw [hls.2]; show sB.stk = _; rw [kB, kA]


theorem cmp2_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z)
    (base : Nat) (tgt : Nat → Nat) (P : Array I2) (c : CmpOp) (l r : E) (a d : Nat) (hl : l.lits2c) (hr : r.lits2c)
    (hvl : l.maxVar ≤ base) (hvr : r.maxVar ≤ base)
    (ihl : ∀ a d, CompOk nov Φ Dom ρ base tgt P l a d) (ihr : ∀ a d, CompOk nov Φ Dom ρ base tgt P r a d) :
    CompOk nov Φ Dom ρ base tgt P (.cmp c l r) a d := cmp2_ok_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt P c l r a d hl hr hvl hvr ihl ihr

theorem guard_ok2c_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) :
    ∀ (as : List E) (i fo : Nat) (s : St), (∀ a ∈ as, a.lits2c) →
      (guardCode nov base as i fo).size ≤ fo → s.pc = 0 → s.r 13 = NICHE →
      (∀ j (h : j < as.length), mb nov as[j] = true → s.m (base + i + j) = encode (sem2 Φ ρ as[j])) →
      ∃ s', Steps (guardCode nov base as i fo) s s' ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk ∧
        s'.r 13 = NICHE ∧
        ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → s'.pc = (guardCode nov base as i fo).size) ∧
        ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = fo) := by
  intro as
  induction as with
  | nil =>
      intro i fo s _ _ hs h13 _
      refine ⟨s, by simpa [guardCode] using Steps.refl s, rfl, rfl, rfl, h13, by simp [guardCode, hs], by simp⟩
  | cons a as ih =>
      intro i fo s hl hsz hs h13 hm
      have hla := hl a (by simp)
      have hmt : ∀ j (h : j < as.length), mb nov as[j] = true → s.m (base + (i + 1) + j) = encode (sem2 Φ ρ as[j]) := by
        intro j hj hmj
        have := hm (j + 1) (by simpa using hj) (by simpa using hmj)
        have e : base + i + (j + 1) = base + (i + 1) + j := by omega
        rw [e] at this; simpa using this
      by_cases hb : mb nov a = true
      · have hm0 : s.m (base + i) = encode (sem2 Φ ρ a) := hm 0 (by simp) (by simpa using hb)
        have hg : guardCode nov base (a :: as) i fo =
            #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] ++ guardCode nov base as (i + 1) (fo - 3) := by
          simp [guardCode, hb]
        have hsz' : 3 + (guardCode nov base as (i + 1) (fo - 3)).size ≤ fo := by
          rw [hg] at hsz; simpa using hsz
        obtain ⟨t1, ht1⟩ : ∃ t1, t1 = step (I.ldr 9 (base + i)) s := ⟨_, rfl⟩
        have t1pc : t1.pc = 1 := by simp [ht1, step, St.set, hs]
        have t1r9 : t1.r 9 = encode (sem2 Φ ρ a) := by simp [ht1, step, St.set, hm0]
        have t1r13 : t1.r 13 = NICHE := by simp [ht1, step, St.set, h13]
        have t1m : t1.m = s.m := by simp [ht1, step, St.set]
        have hB1 : Steps #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] s t1 := by
          rw [ht1]; exact Steps.go _ (by simp [hs]) (by simp [hs]) (Steps.refl _)
        obtain ⟨t2, g2, m2, r2, hn, hne⟩ := L_guard #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] 1 9 (fo - 2)
          (by simp) rfl rfl t1 t1pc (encode (sem2 Φ ρ a)) t1r9 t1r13
        have hB : Steps #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] s t2 := hB1.trans g2
        have hls := Steps.ls_eq hB
        have m2' : t2.m = s.m := m2.trans t1m
        have r13' : t2.r 13 = NICHE := by rw [r2]; exact t1r13
        cases hsa : sem2 Φ ρ a with
        | none =>
            have hx : encode (sem2 Φ ρ a) = NICHE := by rw [hsa]; rfl
            have hp := hn hx
            refine ⟨t2, ?_, m2', hls.1, hls.2, r13', ?_, ?_⟩
            · rw [hg]; exact Steps.left _ hB
            · intro hall; obtain ⟨z, hz⟩ := hall a (by simp); rw [hsa] at hz; cases hz
            · intro _; rw [hp]; omega
        | some z =>
            have hx : encode (sem2 Φ ρ a) ≠ NICHE := by
              rw [hsa]; exact encode_ne_niche z (hsa ▸ sem2_inRc Φ hΦ ρ hρ a hla)
            have hp := hne hx
            obtain ⟨s3, h3, m3, l3, k3, r3, a3, b3⟩ := ih (i + 1) (fo - 3) { t2 with pc := 0 }
              (fun b hb' => hl b (by simp [hb'])) (by omega) rfl r13' (by
                intro j hj hmj; show t2.m _ = _; rw [m2']; exact hmt j hj hmj)
            have hB' : Steps #[I.ldr 9 (base + i), I.cmpR 9 13, I.bc Cond.eq (fo - 2)] s { t2 with pc := 3 } := by
              have : t2 = { t2 with pc := 3 } := by
                cases t2; simp at hp ⊢; exact hp
              rw [← this]; exact hB
            have hfull := Steps.append hB' (by simp) h3
            refine ⟨{ s3 with pc := s3.pc + 3 }, ?_, ?_, ?_, ?_, r3, ?_, ?_⟩
            · rw [hg]; simpa using hfull
            · show s3.m = _; rw [m3]; exact m2'
            · show s3.lr = _; rw [l3]; exact hls.1
            · show s3.stk = _; rw [k3]; exact hls.2
            · intro hall
              have := a3 (fun b hb' => hall b (by simp [hb']))
              show s3.pc + 3 = _
              rw [this, hg]; simp; omega
            · intro hex
              obtain ⟨b, hbm, hbn⟩ := hex
              have hbm' : b ∈ as := by
                simp at hbm
                cases hbm with
                | inl h => subst h; rw [hsa] at hbn; cases hbn
                | inr h => exact h
              have := b3 ⟨b, hbm', hbn⟩
              show s3.pc + 3 = _
              rw [this]; omega
      · have hb' : mb nov a = false := by simpa using hb
        have hg : guardCode nov base (a :: as) i fo = guardCode nov base as (i + 1) fo := by simp [guardCode, hb']
        obtain ⟨z, hz⟩ := mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs a hla hb'
        obtain ⟨s3, h3, m3, l3, k3, r3, a3, b3⟩ := ih (i + 1) fo s (fun b hb'' => hl b (by simp [hb''])) (by rw [hg] at hsz; exact hsz) hs h13 hmt
        refine ⟨s3, by rw [hg]; exact h3, m3, l3, k3, r3, ?_, ?_⟩
        · intro hall; rw [hg]; exact a3 (fun b hb'' => hall b (by simp [hb'']))
        · intro hex
          obtain ⟨b, hbm, hbn⟩ := hex
          have hbm' : b ∈ as := by
            simp at hbm
            cases hbm with
            | inl h => subst h; rw [hz] at hbn; cases hbn
            | inr h => exact h
          exact b3 ⟨b, hbm', hbn⟩


theorem guard_ok2c (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) :
    ∀ (as : List E) (i fo : Nat) (s : St), (∀ a ∈ as, a.lits2c) →
      (guardCode nov base as i fo).size ≤ fo → s.pc = 0 → s.r 13 = NICHE →
      (∀ j (h : j < as.length), mb nov as[j] = true → s.m (base + i + j) = encode (sem2 Φ ρ as[j])) →
      ∃ s', Steps (guardCode nov base as i fo) s s' ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk ∧
        s'.r 13 = NICHE ∧
        ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → s'.pc = (guardCode nov base as i fo).size) ∧
        ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = fo) := guard_ok2c_at nov Φ hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base

theorem loads_okD (base d : Nat) (v : Nat → Option Int) :
    ∀ (n : Nat) (s : St), s.pc = 0 → (∀ k < n, s.m (base + d + k) = encode (v k)) →
      ∃ s', Steps (loadCodeD base d n) s s' ∧ s'.pc = n ∧ (∀ k < n, s'.r k = encode (v k)) ∧
        s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro n
  induction n with
  | zero => intro s hs _; exact ⟨s, by simpa [loadCodeD] using Steps.refl s, by simp [hs], by simp, rfl, rfl, rfl⟩
  | succ n ih =>
      intro s hs hm
      obtain ⟨t1, h1, p1, r1, m1, l1, k1⟩ := ih s hs (fun k hk => hm k (by omega))
      obtain ⟨t2, ht2⟩ : ∃ t2, t2 = step (I.ldr n (base + d + n)) { t1 with pc := 0 } := ⟨_, rfl⟩
      have h2 : Steps (loadCodeD base d n ++ #[I.ldr n (base + d + n)]) s
          { t2 with pc := (loadCodeD base d n ++ #[I.ldr n (base + d + n)]).size } := by
        rw [ht2]
        have := Steps.append' h1 (by rw [p1, loadCodeD_size]) (single (I.ldr n (base + d + n)) { t1 with pc := 0 } rfl)
          (by simp [step, St.set])
        exact this
      have t2ls := step_ls (I.ldr n (base + d + n)) { t1 with pc := 0 }
      refine ⟨{ t2 with pc := (loadCodeD base d n ++ #[I.ldr n (base + d + n)]).size }, by simpa [loadCodeD] using h2,
        by simp [loadCodeD_size], ?_, ?_, ?_, ?_⟩
      · intro k hk
        show t2.r k = _
        by_cases hkn : k = n
        · subst hkn; rw [ht2]; simp [step, St.set, m1, hm k hk]
        · rw [ht2]; simp [step, St.set, hkn]; exact r1 k (by omega)
      · show t2.m = _; rw [ht2]; simp [step, St.set, m1]
      · show t2.lr = _; rw [ht2]; exact t2ls.1.trans l1
      · show t2.stk = _; rw [ht2]; exact t2ls.2.trans k1


theorem loads_okL (base d : Nat) (lt : Nat → Option Int) (v : Nat → Option Int) :
    ∀ (n : Nat) (s : St), s.pc = 0 → (∀ k < n, lt k = none → s.m (base + d + k) = encode (v k)) →
      (∀ k < n, ∀ c, lt k = some c → v k = some c) →
      ∃ s', Steps (loadCodeL base d lt n) s s' ∧ s'.pc = n ∧ (∀ k < n, s'.r k = encode (v k)) ∧
        s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro n
  induction n with
  | zero => intro s hs _ _; exact ⟨s, by simpa [loadCodeL] using Steps.refl s, by simp [hs], by simp, rfl, rfl, rfl⟩
  | succ n ih =>
      intro s hs hm hv
      obtain ⟨t1, h1, p1, r1, m1, l1, k1⟩ := ih s hs (fun k hk => hm k (by omega)) (fun k hk => hv k (by omega))
      obtain ⟨t2, ht2⟩ : ∃ t2, t2 = step (loadI base d lt n) { t1 with pc := 0 } := ⟨_, rfl⟩
      have h2 : Steps (loadCodeL base d lt n ++ #[loadI base d lt n]) s
          { t2 with pc := (loadCodeL base d lt n ++ #[loadI base d lt n]).size } := by
        rw [ht2]
        have := Steps.append' h1 (by rw [p1, loadCodeL_size]) (single (loadI base d lt n) { t1 with pc := 0 } rfl)
          (by cases hln : lt n <;> simp [loadI, hln, step, St.set])
        exact this
      have t2ls := step_ls (loadI base d lt n) { t1 with pc := 0 }
      refine ⟨{ t2 with pc := (loadCodeL base d lt n ++ #[loadI base d lt n]).size }, by simpa [loadCodeL] using h2,
        by simp [loadCodeL_size], ?_, ?_, ?_, ?_⟩
      · intro k hk
        show t2.r k = _
        by_cases hkn : k = n
        · subst hkn
          cases hln : lt k with
          | none => rw [ht2]; simp [loadI, hln, step, St.set, m1, hm k hk hln]
          | some c =>
              have := hv k hk c hln
              rw [ht2]; simp [loadI, hln, step, St.set, this, encode]
        · rw [ht2]; cases hln : lt n <;> simp [loadI, hln, step, St.set, hkn] <;> exact r1 k (by omega)
      · show t2.m = _; rw [ht2]; cases hln : lt n <;> simp [loadI, hln, step, St.set, m1]
      · show t2.lr = _; rw [ht2]; exact t2ls.1.trans l1
      · show t2.stk = _; rw [ht2]; exact t2ls.2.trans k1

theorem tail_ok2_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (tailI nov base d as) s s' ∧ s'.stk = s.stk ∧ s'.m = s.m ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (tailI nov base d as).size ∧ ∀ k (h : k < as.length), s'.r k = encode (sem2 Φ ρ as[k])) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (tailI nov base d as).size + 2) := by
  by_cases hany : as.any (mb nov) = true
  · have hsite : tailI nov base d as =
        (#[I.movz 13] ++ guardCode nov base as d ((guardCode nov base as d 0).size + as.length + 2)) ++ loadCodeD base d as.length := by
      simp [tailI, hany]
    obtain ⟨u1, hu1, up, ur13, ur, um⟩ := L_movz13 #[I.movz 13] (by simp) (by simp) s hs
    have hu1ls := Steps.ls_eq hu1
    obtain ⟨s2, hg, gm, gl, gk, gr13, gall, gnone⟩ := guard_ok2c_at nov Φ hΦ ρ hnov hρ hvs base as d
      ((guardCode nov base as d 0).size + as.length + 2) { u1 with pc := 0 } hl
      (by rw [guardCode_size]; omega) rfl ur13 (by
        intro j hj _; show u1.m _ = _; rw [um]; exact hslot j hj)
    have hMG := Steps.append hu1 (by simp [up]) hg
    have hGs : (guardCode nov base as d ((guardCode nov base as d 0).size + as.length + 2)).size
        = (guardCode nov base as d 0).size := guardCode_size nov base as d _
    by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
    · have gp := gall hall
      obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_okD base d (fun k => (as[k]?.map (sem2 Φ ρ)).getD none) as.length
        { s2 with pc := 0 } rfl (by
          intro k hk
          show s2.m _ = _
          rw [gm]; show u1.m _ = _; rw [um]
          have := hslot k hk
          simp [List.getElem?_eq_getElem hk]; exact this)
      have hTL := Steps.append hMG (by simp [gp, hGs]; omega) hL
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_, ?_⟩
      · show sL.stk = _; rw [lk]; show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · show sL.m = _; rw [lm]; show s2.m = _; rw [gm]; show u1.m = _; rw [um]
      · intro _
        refine ⟨?_, ?_⟩
        · show sL.pc + _ = _
          rw [lp, hsite]; simp [hGs, loadCodeD_size]; omega
        · intro k hk
          show sL.r k = _
          rw [lr k hk]; simp [List.getElem?_eq_getElem hk]
      · intro hex
        obtain ⟨a, ha, hn⟩ := hex
        obtain ⟨z, hz⟩ := hall a ha
        rw [hn] at hz; cases hz
    · have hex : ∃ a ∈ as, sem2 Φ ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
        cases h : sem2 Φ ρ a with
        | none => exact absurd ⟨a, ha, h⟩ hn
        | some z => exact ⟨z, rfl⟩))
      have gp := gnone hex
      have hTL := (hMG.left (loadCodeD base d as.length))
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_, ?_⟩
      · show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · show s2.m = _; rw [gm]; show u1.m = _; rw [um]
      · intro hall'; exact absurd hall' hall
      · intro _
        show s2.pc + 1 = _
        rw [gp, hsite]; simp [hGs, loadCodeD_size]; omega
  · have hn : ∀ a ∈ as, mb nov a = false := by
      intro a ha
      cases h : mb nov a with
      | false => rfl
      | true => exact absurd (by simp [List.any_eq_true]; exact ⟨a, ha, h⟩) hany
    have hG : guardCode nov base as d ((guardCode nov base as d 0).size + as.length + 2) = #[] :=
      guardCode_nil nov base as d _ hn
    have hsite : tailI nov base d as = loadCodeD base d as.length := by
      simp [tailI, hany, hG]
    have hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z := fun a ha =>
      mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs a (hl a ha) (hn a ha)
    obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_okD base d (fun k => (as[k]?.map (sem2 Φ ρ)).getD none) as.length
      s hs (by
        intro k hk
        have := hslot k hk
        simp [List.getElem?_eq_getElem hk]; exact this)
    refine ⟨sL, by rw [hsite]; exact hL, lk, lm, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_⟩
      · rw [lp, hsite]; simp [loadCodeD_size]
      · intro k hk
        rw [lr k hk]; simp [List.getElem?_eq_getElem hk]
    · intro hex
      obtain ⟨a, ha, hn'⟩ := hex
      obtain ⟨z, hz⟩ := hall a ha
      rw [hn'] at hz; cases hz



theorem tail_ok2 (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (tailI nov base d as) s s' ∧ s'.stk = s.stk ∧ s'.m = s.m ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (tailI nov base d as).size ∧ ∀ k (h : k < as.length), s'.r k = encode (sem2 Φ ρ as[k])) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (tailI nov base d as).size + 2) := tail_ok2_at nov Φ hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base as hl d s hs hslot

theorem tail_okLc_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (tailIL nov base d as) s s' ∧ s'.stk = s.stk ∧ s'.m = s.m ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (tailIL nov base d as).size ∧ ∀ k (h : k < as.length), s'.r k = encode (sem2 Φ ρ as[k])) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (tailIL nov base d as).size + 2) := by
  by_cases hany : as.any (mb nov) = true
  · have hsite : tailIL nov base d as =
        (#[I.movz 13] ++ guardCode nov base as d ((guardCode nov base as d 0).size + as.length + 2)) ++ loadCodeL base d (lateAt as) as.length := by
      simp [tailIL, hany]
    obtain ⟨u1, hu1, up, ur13, ur, um⟩ := L_movz13 #[I.movz 13] (by simp) (by simp) s hs
    have hu1ls := Steps.ls_eq hu1
    obtain ⟨s2, hg, gm, gl, gk, gr13, gall, gnone⟩ := guard_ok2c_at nov Φ hΦ ρ hnov hρ hvs base as d
      ((guardCode nov base as d 0).size + as.length + 2) { u1 with pc := 0 } hl
      (by rw [guardCode_size]; omega) rfl ur13 (by
        intro j hj hmj; show u1.m _ = _; rw [um]; exact hslot j hj (by cases hh : lateN as[j] with | none => rfl | some c => exact absurd (lateN_mb nov _ c hh) (by simpa using hmj)))
    have hMG := Steps.append hu1 (by simp [up]) hg
    have hGs : (guardCode nov base as d ((guardCode nov base as d 0).size + as.length + 2)).size
        = (guardCode nov base as d 0).size := guardCode_size nov base as d _
    by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
    · have gp := gall hall
      obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_okL base d (lateAt as) (fun k => (as[k]?.map (sem2 Φ ρ)).getD none) as.length
        { s2 with pc := 0 } rfl (by
          intro k hk hlk
          show s2.m _ = _
          rw [gm]; show u1.m _ = _; rw [um]
          have := hslot k hk (by rw [← lateAt_get as k hk]; exact hlk)
          simp [List.getElem?_eq_getElem hk]; exact this) (by
          intro k hk c hc
          rw [lateAt_get as k hk] at hc
          simp [List.getElem?_eq_getElem hk, lateN_sem Φ ρ _ c hc])
      have hTL := Steps.append hMG (by simp [gp, hGs]; omega) hL
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_, ?_⟩
      · show sL.stk = _; rw [lk]; show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · show sL.m = _; rw [lm]; show s2.m = _; rw [gm]; show u1.m = _; rw [um]
      · intro _
        refine ⟨?_, ?_⟩
        · show sL.pc + _ = _
          rw [lp, hsite]; simp [hGs, loadCodeL_size]; omega
        · intro k hk
          show sL.r k = _
          rw [lr k hk]; simp [List.getElem?_eq_getElem hk]
      · intro hex
        obtain ⟨a, ha, hn⟩ := hex
        obtain ⟨z, hz⟩ := hall a ha
        rw [hn] at hz; cases hz
    · have hex : ∃ a ∈ as, sem2 Φ ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
        cases h : sem2 Φ ρ a with
        | none => exact absurd ⟨a, ha, h⟩ hn
        | some z => exact ⟨z, rfl⟩))
      have gp := gnone hex
      have hTL := (hMG.left (loadCodeL base d (lateAt as) as.length))
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_, ?_⟩
      · show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · show s2.m = _; rw [gm]; show u1.m = _; rw [um]
      · intro hall'; exact absurd hall' hall
      · intro _
        show s2.pc + 1 = _
        rw [gp, hsite]; simp [hGs, loadCodeL_size]; omega
  · have hn : ∀ a ∈ as, mb nov a = false := by
      intro a ha
      cases h : mb nov a with
      | false => rfl
      | true => exact absurd (by simp [List.any_eq_true]; exact ⟨a, ha, h⟩) hany
    have hG : guardCode nov base as d ((guardCode nov base as d 0).size + as.length + 2) = #[] :=
      guardCode_nil nov base as d _ hn
    have hsite : tailIL nov base d as = loadCodeL base d (lateAt as) as.length := by
      simp [tailIL, hany, hG]
    have hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z := fun a ha =>
      mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs a (hl a ha) (hn a ha)
    obtain ⟨sL, hL, lp, lr, lm, ll, lk⟩ := loads_okL base d (lateAt as) (fun k => (as[k]?.map (sem2 Φ ρ)).getD none) as.length
      s hs (by
        intro k hk hlk
        have := hslot k hk (by rw [← lateAt_get as k hk]; exact hlk)
        simp [List.getElem?_eq_getElem hk]; exact this) (by
        intro k hk c hc
        rw [lateAt_get as k hk] at hc
        simp [List.getElem?_eq_getElem hk, lateN_sem Φ ρ _ c hc])
    refine ⟨sL, by rw [hsite]; exact hL, lk, lm, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_⟩
      · rw [lp, hsite]; simp [loadCodeL_size]
      · intro k hk
        rw [lr k hk]; simp [List.getElem?_eq_getElem hk]
    · intro hex
      obtain ⟨a, ha, hn'⟩ := hex
      obtain ⟨z, hz⟩ := hall a ha
      rw [hn'] at hz; cases hz



theorem tail_okLc (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (tailIL nov base d as) s s' ∧ s'.stk = s.stk ∧ s'.m = s.m ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (tailIL nov base d as).size ∧ ∀ k (h : k < as.length), s'.r k = encode (sem2 Φ ρ as[k])) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (tailIL nov base d as).size + 2) := tail_okLc_at nov Φ hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base as hl d s hs hslot

theorem siteTail_size (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) :
    (siteTail nov base tgt a' d f as).size = (tailIL nov base d as).size + 1 + (if as.any (mb nov) then 2 else 0) := by
  unfold siteTail; split <;> simp

theorem siteTail_pre (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) (i : Nat)
    (hi : i < (tailIL nov base d as).size) :
    (siteTail nov base tgt a' d f as)[i]? = some (I2.base (tailIL nov base d as)[i]) := by
  unfold siteTail; split <;> simp [Array.getElem?_append, Array.getElem?_push, hi, Nat.ne_of_lt hi]

theorem siteTail_bl (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E) :
    (siteTail nov base tgt a' d f as)[(tailIL nov base d as).size]? =
      some (I2.bl ((tgt f : Int) - ((a' : Int) + ((tailIL nov base d as).size : Nat)))) := by
  unfold siteTail; split <;> simp [Array.getElem?_append, Array.getElem?_push, Array.getElem_push]

theorem siteTail_b2 (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E)
    (h : as.any (mb nov) = true) :
    (siteTail nov base tgt a' d f as)[(tailIL nov base d as).size + 1]? = some (I2.base (I.b 2)) := by
  unfold siteTail; simp [h, Array.getElem?_append]

theorem siteTail_mz (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat) (as : List E)
    (h : as.any (mb nov) = true) :
    (siteTail nov base tgt a' d f as)[(tailIL nov base d as).size + 2]? = some (I2.base (I.movz 0)) := by
  unfold siteTail; simp [h, Array.getElem?_append]

theorem all_some_iff2 (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) (as : List E) :
    (as.map (sem2 Φ ρ)).all Option.isSome = true ↔ ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z := by
  simp [List.all_eq_true, Option.isSome_iff_exists]

theorem callEnd_okc_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d f a' : Nat) (har : ar f = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTail nov base tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (s : St) (hs : s.pc = a') (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a' + (siteTail nov base tgt a' d f as).size ∧
      s'.r 0 = encode (callSem (Φ f) (as.map (sem2 Φ ρ))) ∧ s'.m = s.m ∧ s'.stk = s.stk := by
  obtain ⟨s1, h1, k1, m1, A, B⟩ := tail_okLc_at nov Φ hΦ ρ hnov hρ hvs base as hl d { s with pc := 0 } rfl
    (by intro j hj hn; exact hslot j hj hn)
  have hT : ∀ k x, ((tailIL nov base d as).map I2.base)[k]? = some x → P[a' + k]? = some x := by
    intro k x hk
    apply hG
    have hlt : k < (tailIL nov base d as).size := by
      cases Nat.lt_or_ge k (tailIL nov base d as).size with
      | inl h => exact h
      | inr h => simp [Array.getElem?_eq_none (by simpa using h)] at hk
    have hpre := siteTail_pre nov base tgt a' d f as k hlt
    rw [hpre]
    simp [Array.getElem?_eq_getElem hlt] at hk
    rw [hk]
  have hemb := embed_at h1 P a' hs hT
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a' } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  have hsz := siteTail_size nov base tgt a' d f as
  by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
  · obtain ⟨hpc1, hr1⟩ := A hall
    have hu0pc : u0.pc = a' + (tailIL nov base d as).size := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 (I2.bl ((tgt f : Int) - ((a' : Int) + ((tailIL nov base d as).size : Nat)))) u0 := ⟨_, rfl⟩
    have u1pc : u1.pc = tgt f := by
      simp [hu1, step2, hu0pc]; omega
    have u1lr : u1.lr = a' + (tailIL nov base d as).size + 1 := by simp [hu1, step2, hu0pc]
    have g1 : Steps2 P u0 u1 := by
      rw [hu1]; exact Steps2.go' _ (a' + (tailIL nov base d as).size) hu0pc
        (hG _ _ (siteTail_bl nov base tgt a' d f as)) (Steps2.refl _)
    obtain ⟨u2, g2, p2, r2, m2, l2, k2⟩ := hcall f (as.map (sem2 Φ ρ)) u1 u1pc (by simp [har]) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact hall a ha) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact sem2_inRc Φ hΦ ρ hρ a (hl a ha)) (by
      intro k hk
      have hk' : k < as.length := by simpa using hk
      simp [hu1, step2, hu0, List.getElem_map]; exact hr1 k hk') (hD hall)
    have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
    have hcs : callSem (Φ f) (as.map (sem2 Φ ρ)) = Φ f (as.map (sem2 Φ ρ)) := by simp [callSem, hvall]
    have u2pc : u2.pc = a' + (tailIL nov base d as).size + 1 := by rw [p2, u1lr]
    have hmk : u2.m = s.m := by rw [m2]; simp [hu1, step2, hu0, m1]
    have hstk2 : u2.stk = s.stk := by rw [k2]; simp [hu1, step2, hu0, k1]
    by_cases hany : as.any (mb nov) = true
    · obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.b 2)) u2 := ⟨_, rfl⟩
      have g3 : Steps2 P u2 u3 := by
        rw [hu3]; exact Steps2.go' _ (a' + ((tailIL nov base d as).size + 1)) (by rw [u2pc]; omega)
          (hG _ _ (siteTail_b2 nov base tgt a' d f as hany)) (Steps2.refl _)
      refine ⟨u3, hemb.trans (g1.trans (g2.trans g3)), ?_, ?_, ?_, ?_⟩
      · simp [hu3, step2, step, u2pc, hsz, hany]; omega
      · rw [hcs]; simp [hu3, step2, step, r2]
      · simp [hu3, step2, step, hmk]
      · simp [hu3, step2, step, hstk2]
    · refine ⟨u2, hemb.trans (g1.trans g2), ?_, ?_, hmk, hstk2⟩
      · rw [u2pc, hsz]; simp [hany]; omega
      · rw [hcs]; exact r2
  · have hex : ∃ a ∈ as, sem2 Φ ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
      cases h : sem2 Φ ρ a with
      | none => exact absurd ⟨a, ha, h⟩ hn
      | some z => exact ⟨z, rfl⟩))
    have hpc1 := B hex
    have hany : as.any (mb nov) = true := by
      obtain ⟨a, ha, hn⟩ := hex
      cases h : mb nov a with
      | true => simp [List.any_eq_true]; exact ⟨a, ha, h⟩
      | false =>
          obtain ⟨z, hz⟩ := mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs a (hl a ha) h
          rw [hn] at hz; cases hz
    have hu0pc : u0.pc = a' + ((tailIL nov base d as).size + 2) := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.movz 0)) u0 := ⟨_, rfl⟩
    have g3 : Steps2 P u0 u3 := by
      rw [hu3]; exact Steps2.go' _ (a' + ((tailIL nov base d as).size + 2)) hu0pc
        (hG _ _ (siteTail_mz nov base tgt a' d f as hany)) (Steps2.refl _)
    have hcs : callSem (Φ f) (as.map (sem2 Φ ρ)) = none := by
      have : (as.map (sem2 Φ ρ)).all Option.isSome = false := by
        cases h : (as.map (sem2 Φ ρ)).all Option.isSome with
        | false => rfl
        | true => exact absurd ((all_some_iff2 Φ ρ as).1 h) hall
      simp [callSem, this]
    refine ⟨u3, hemb.trans g3, ?_, ?_, ?_, ?_⟩
    · simp [hu3, step2, step, hu0pc, hsz, hany]; omega
    · rw [hcs]; simp [hu3, step2, step, St.set, hu0]; rfl
    · simp [hu3, step2, step, St.set, hu0, m1]
    · simp [hu3, step2, step, St.set, hu0, k1]



theorem callEnd_okc (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List E) (hl : ∀ a ∈ as, a.lits2c) (d f a' : Nat) (har : ar f = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTail nov base tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (s : St) (hs : s.pc = a') (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a' + (siteTail nov base tgt a' d f as).size ∧
      s'.r 0 = encode (callSem (Φ f) (as.map (sem2 Φ ρ))) ∧ s'.m = s.m ∧ s'.stk = s.stk := callEnd_okc_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt ar P hcall as hl d f a' har hD hG s hs hslot

/-- 引数 1 つぶんの前置き: 遅い字面なら何もしない、さもなくば評価して枠 `base+dd` に書く -/
def argCode (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a dd : Nat) (e : E) : Array I2 :=
  if (lateN e).isSome then #[] else compileS2 nov base tgt a dd e ++ #[I2.base (I.str 0 (base + dd))]

theorem argPh_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) (e : E) (a dd : Nat)
    (ih : CompOk nov Φ Dom ρ base tgt P e a dd) :
    ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argCode nov base tgt a dd e)[k]? = some x → P[a + k]? = some x) → Term Φ Dom ρ e →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + (argCode nov base tgt a dd e).size ∧
        (lateN e = none → s'.m (base + dd) = encode (sem2 Φ ρ e)) ∧
        (∀ j < base + dd, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hm hG hT
  by_cases hl : (lateN e).isSome = true
  · refine ⟨s, by simpa [argCode, hl] using Steps2.refl s, by simp [argCode, hl, hs], ?_, fun _ _ => rfl, rfl⟩
    intro hn; simp [hn] at hl
  · have hn : lateN e = none := by simpa using hl
    have hc : argCode nov base tgt a dd e = compileS2 nov base tgt a dd e ++ #[I2.base (I.str 0 (base + dd))] := by
      simp [argCode, hl]
    rw [hc] at hG ⊢
    have hG1 := place_left hG
    obtain ⟨s1, h1, p1, r1, m1, k1⟩ := ih s hs hm hG1 hT
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + dd)) s1 := ⟨_, rfl⟩
    have hstr : Steps2 P s1 s2 := by
      rw [hs2]
      exact Steps2.go' (I2.base (I.str 0 (base + dd))) (a + (compileS2 nov base tgt a dd e).size) p1
        (by simpa using place_right hG 0 _ (by simp)) (Steps2.refl _)
    have s2m : ∀ j, s2.m j = if j = base + dd then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
    refine ⟨s2, h1.trans hstr, by simp [hs2, step, p1]; omega, ?_, ?_, ?_⟩
    · intro _; rw [s2m, if_pos rfl, r1]
    · intro j hj; rw [s2m, if_neg (by omega)]; exact m1 j hj
    · rw [hs2, (step_ls _ _).2]; exact k1

theorem call1_okc_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x : E) (a d : Nat) (har : ar f = 1) (hx : x.lits2c) (ih : CompOk nov Φ Dom ρ base tgt P x a d) :
    CompOk nov Φ Dom ρ base tgt P (.call1 f x) a d := by
  intro s hs hm hG hTm
  have hc : compileS2 nov base tgt a d (.call1 f x) = argCode nov base tgt a d x
      ++ siteTail nov base tgt (a + (argCode nov base tgt a d x).size) d f [x] := by simp [compileS2, argCode]
  rw [hc] at hG ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_ok nov Φ Dom ρ base tgt P x a d ih s hs hm (place_left hG) hTm.1
  obtain ⟨s3, h3, p3, r3, m3, k3⟩ := callEnd_okc_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt ar P hcall [x]
    (by intro a ha; simp at ha; subst ha; exact hx) d f _ (by simpa using har)
    (by intro hh; apply hTm.2; intro v hv; simp at hv; subst hv; exact hh x (by simp))
    (by simpa [Nat.add_assoc] using place_right hG) s1 p1
    (by intro j hj hn; simp at hj; subst hj; simpa using hs1 hn)
  refine ⟨s3, h1.trans h3, ?_, ?_, ?_, ?_⟩
  · rw [p3]; simp only [Array.size_append]; omega
  · rw [r3]; rfl
  · intro j hj; rw [m3]; exact m1 j hj
  · rw [k3]; exact k1


theorem call1_okc (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x : E) (a d : Nat) (har : ar f = 1) (hx : x.lits2c) (ih : CompOk nov Φ Dom ρ base tgt P x a d) :
    CompOk nov Φ Dom ρ base tgt P (.call1 f x) a d := call1_okc_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt ar P hcall f x a d har hx ih

theorem call2_okc_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x y : E) (a d : Nat) (har : ar f = 2) (hx : x.lits2c) (hy : y.lits2c)
    (ihx : CompOk nov Φ Dom ρ base tgt P x a d) (ihy : ∀ a', CompOk nov Φ Dom ρ base tgt P y a' (d + 1)) :
    CompOk nov Φ Dom ρ base tgt P (.call2 f x y) a d := by
  intro s hs hm hG hTm
  have hc : compileS2 nov base tgt a d (.call2 f x y) = argCode nov base tgt a d x
      ++ argCode nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) y
      ++ siteTail nov base tgt (a + (argCode nov base tgt a d x).size
          + (argCode nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) y).size) d f [x, y] := by
    simp [compileS2, argCode]
  rw [hc] at hG ⊢
  have hG1 := place_left hG
  have hGx := place_left hG1
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_ok nov Φ Dom ρ base tgt P x a d ihx s hs hm hGx hTm.1
  obtain ⟨s2, h2, p2, hs2, m2, k2⟩ := argPh_ok nov Φ Dom ρ base tgt P y _ (d + 1) (ihy _) s1 p1
    (by intro k hk; rw [m1 k (by omega)]; exact hm k hk) (by simpa [Nat.add_assoc] using place_right hG1) hTm.2.1
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_okc_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt ar P hcall [x, y]
    (by intro a ha; simp at ha; cases ha with | inl h => subst h; exact hx | inr h => subst h; exact hy) d f _ (by simpa using har)
    (by intro hh; apply hTm.2.2; intro v hv; simp at hv; cases hv with | inl h => subst h; exact hh x (by simp) | inr h => subst h; exact hh y (by simp))
    (by simpa [Nat.add_assoc] using place_right hG) s2 p2
    (by
      intro j hj hn
      have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
      cases hj' with
      | inl h => subst h
                 simp at hn ⊢
                 rw [m2 (base + d) (by omega)]; exact hs1 hn
      | inr h => subst h
                 simp at hn ⊢
                 have := hs2 hn
                 rw [Nat.add_assoc]; exact this)
  refine ⟨s5, h1.trans (h2.trans h5), ?_, ?_, ?_, ?_⟩
  · rw [p5]; simp only [Array.size_append]; omega
  · rw [r5]; rfl
  · intro j hj; rw [m5, m2 j (by omega)]; exact m1 j hj
  · rw [k5, k2]; exact k1



theorem call2_okc (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x y : E) (a d : Nat) (har : ar f = 2) (hx : x.lits2c) (hy : y.lits2c)
    (ihx : CompOk nov Φ Dom ρ base tgt P x a d) (ihy : ∀ a', CompOk nov Φ Dom ρ base tgt P y a' (d + 1)) :
    CompOk nov Φ Dom ρ base tgt P (.call2 f x y) a d := call2_okc_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt ar P hcall f x y a d har hx hy ihx ihy

mutual
/-- 呼びの引数の個数が、関数の仮引数の個数 `ar f` に合っている -/
def E.arOkc (ar : Nat → Nat) : E → Prop
  | .lit _ => True
  | .var _ => True
  | .op _ l r => l.arOkc ar ∧ r.arOkc ar
  | .neg e => e.arOkc ar
  | .cmp _ l r => l.arOkc ar ∧ r.arOkc ar
  | .call1 f a => ar f = 1 ∧ a.arOkc ar
  | .call2 f a b => ar f = 2 ∧ a.arOkc ar ∧ b.arOkc ar
  | .anil => False
  | .acons _ _ => False
  | .callN f args => ar f = args.argList.length ∧ args.argList.length ≤ 8 ∧ args.arOkAc ar   -- 実機(AArch64)の引数レジスタは x0〜x7 の 8 個まで

/-- 実引数の鎖の `arOkc` -/
def E.arOkAc (ar : Nat → Nat) : E → Prop
  | .acons a r => a.arOkc ar ∧ r.arOkAc ar
  | .anil => True
  | _ => False
end

/-- `b g` の実引数の前置き: 遅い字面の引数は何もしない(`argCode`) -/
def argsCodeL (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) : Nat → Nat → List E → Array I2
  | _, _, [] => #[]
  | a, d, x :: xs => argCode nov base tgt a d x ++
      argsCodeL nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) xs

theorem args2L_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) :
    ∀ (as : List E), (∀ x ∈ as, ∀ a d, CompOk nov Φ Dom ρ base tgt P x a d) → (∀ x ∈ as, Term Φ Dom ρ x) →
    ∀ (a d : Nat) (s : St), s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argsCodeL nov base tgt a d as)[k]? = some x → P[a + k]? = some x) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + (argsCodeL nov base tgt a d as).size ∧
        (∀ i (h : i < as.length), lateN as[i] = none → s'.m (base + d + i) = encode (sem2 Φ ρ as[i])) ∧
        (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro as
  induction as with
  | nil =>
      intro _ _ a d s hs _ _
      exact ⟨s, Steps2.refl _, by simp [argsCodeL, hs], by simp, by simp, rfl⟩
  | cons x xs ih =>
      intro hc ht a d s hs hm hG
      have hG0 : ∀ k y, (argCode nov base tgt a d x ++
          argsCodeL nov base tgt (a + (argCode nov base tgt a d x).size) (d + 1) xs)[k]? = some y → P[a + k]? = some y := by
        simpa [argsCodeL] using hG
      obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := argPh_ok nov Φ Dom ρ base tgt P x a d (hc x (by simp) a d) s hs hm
        (place_left hG0) (ht x (by simp))
      obtain ⟨s3, h3, p3, n3, m3, k3⟩ := ih (fun y hy => hc y (by simp [hy])) (fun y hy => ht y (by simp [hy]))
        (a + (argCode nov base tgt a d x).size) (d + 1) s1 p1 (by
          intro k hk; rw [m1 k (by omega)]; exact hm k hk)
        (by simpa [Nat.add_assoc] using place_right hG0)
      refine ⟨s3, h1.trans h3, ?_, ?_, ?_, ?_⟩
      · rw [p3]; simp [argsCodeL]; omega
      · intro i hi hn
        cases i with
        | zero =>
            simp only [Nat.add_zero]
            rw [m3 (base + d) (by omega)]; exact hs1 (by simpa using hn)
        | succ i =>
            have := n3 i (by simpa using hi) (by simpa using hn)
            have e : base + d + (i + 1) = base + (d + 1) + i := by omega
            rw [e, this]; simp
      · intro j hj; rw [m3 j (by omega)]; exact m1 j hj
      · rw [k3]; exact k1


theorem compileArgs_eq (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) :
    ∀ (args : E) (a d : Nat), compileArgs nov base tgt a d args = argsCodeL nov base tgt a d args.argList
  | .acons x r, a, d => by
      simp only [compileArgs, E.argList, argsCodeL, argCode, compileArgs_eq nov base tgt r]
  | .lit _, _, _ => by simp [compileArgs, E.argList, argsCodeL]
  | .var _, _, _ => by simp [compileArgs, E.argList, argsCodeL]
  | .op _ _ _, _, _ => by simp [compileArgs, E.argList, argsCodeL]
  | .neg _, _, _ => by simp [compileArgs, E.argList, argsCodeL]
  | .cmp _ _ _, _, _ => by simp [compileArgs, E.argList, argsCodeL]
  | .call1 _ _, _, _ => by simp [compileArgs, E.argList, argsCodeL]
  | .call2 _ _ _, _, _ => by simp [compileArgs, E.argList, argsCodeL]
  | .anil, _, _ => by simp [compileArgs, E.argList, argsCodeL]
  | .callN _ _, _, _ => by simp [compileArgs, E.argList, argsCodeL]

theorem semArgs_eq (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) :
    ∀ (args : E), semArgs Φ ρ args = args.argList.map (sem2 Φ ρ)
  | .acons x r => by simp [semArgs, E.argList, semArgs_eq Φ ρ r]
  | .lit _ => by simp [semArgs, E.argList]
  | .var _ => by simp [semArgs, E.argList]
  | .op _ _ _ => by simp [semArgs, E.argList]
  | .neg _ => by simp [semArgs, E.argList]
  | .cmp _ _ _ => by simp [semArgs, E.argList]
  | .call1 _ _ => by simp [semArgs, E.argList]
  | .call2 _ _ _ => by simp [semArgs, E.argList]
  | .anil => by simp [semArgs, E.argList]
  | .callN _ _ => by simp [semArgs, E.argList]

theorem callN_ok_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (args : E) (a d : Nat) (har : ar f = args.argList.length) (hle : args.argList.length ≤ 8) (hl : ∀ x ∈ args.argList, x.lits2c)
    (hc : ∀ x ∈ args.argList, ∀ a d, CompOk nov Φ Dom ρ base tgt P x a d) :
    ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (compileS2 nov base tgt a d (.callN f args))[k]? = some x → P[a + k]? = some x) →
      (∀ x ∈ args.argList, Term Φ Dom ρ x) →
      ((∀ v ∈ semArgs Φ ρ args, ∃ z, v = some z) → Dom f (semArgs Φ ρ args)) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + (compileS2 nov base tgt a d (.callN f args)).size ∧
        s'.r 0 = encode (sem2 Φ ρ (.callN f args)) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro s hs hm hG hT hD
  have hcode : compileS2 nov base tgt a d (.callN f args) = argsCodeL nov base tgt a d args.argList
      ++ siteTail nov base tgt (a + (argsCodeL nov base tgt a d args.argList).size) d f args.argList := by
    simp [compileS2, hle, compileArgs_eq]
  rw [hcode] at hG ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := args2L_ok nov Φ Dom ρ base tgt P args.argList hc hT a d s hs hm (place_left hG)
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_okc_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt ar P hcall args.argList hl d f _ har
    (by intro hh; rw [← semArgs_eq]; apply hD; intro v hv; rw [semArgs_eq] at hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact hh x hx)
    (place_right hG) s1 p1 hs1
  refine ⟨s5, h1.trans h5, ?_, ?_, ?_, ?_⟩
  · rw [p5]; simp only [Array.size_append]; omega
  · rw [r5]; simp [sem2, semArgs_eq]
  · intro j hj; rw [m5]; exact m1 j hj
  · rw [k5]; exact k1



theorem callN_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (args : E) (a d : Nat) (har : ar f = args.argList.length) (hle : args.argList.length ≤ 8) (hl : ∀ x ∈ args.argList, x.lits2c)
    (hc : ∀ x ∈ args.argList, ∀ a d, CompOk nov Φ Dom ρ base tgt P x a d) :
    ∀ s : St, s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (compileS2 nov base tgt a d (.callN f args))[k]? = some x → P[a + k]? = some x) →
      (∀ x ∈ args.argList, Term Φ Dom ρ x) →
      ((∀ v ∈ semArgs Φ ρ args, ∃ z, v = some z) → Dom f (semArgs Φ ρ args)) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + (compileS2 nov base tgt a d (.callN f args)).size ∧
        s'.r 0 = encode (sem2 Φ ρ (.callN f args)) ∧ (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := callN_ok_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt ar P hcall f args a d har hle hl hc

/-- 実引数の鎖の `lits2c` から、各引数の `lits2c` -/
theorem litsA_list : ∀ args : E, args.litsAc → ∀ x ∈ args.argList, x.lits2c
  | .acons a r, h, x, hx => by
      simp only [E.argList, List.mem_cons] at hx
      cases hx with
      | inl hx => subst hx; exact h.1
      | inr hx => exact litsA_list r h.2 x hx
  | .anil, _, x, hx => by simp [E.argList] at hx
  | .lit _, h, _, _ => by simp [E.litsAc] at h
  | .var _, h, _, _ => by simp [E.litsAc] at h
  | .op _ _ _, h, _, _ => by simp [E.litsAc] at h
  | .neg _, h, _, _ => by simp [E.litsAc] at h
  | .cmp _ _ _, h, _, _ => by simp [E.litsAc] at h
  | .call1 _ _, h, _, _ => by simp [E.litsAc] at h
  | .call2 _ _ _, h, _, _ => by simp [E.litsAc] at h
  | .callN _ _, h, _, _ => by simp [E.litsAc] at h

/-- 実引数の鎖の `Term` から、各引数の `Term` -/
theorem termA_list (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) :
    ∀ args : E, TermA Φ Dom ρ args → ∀ x ∈ args.argList, Term Φ Dom ρ x
  | .acons a r, h, x, hx => by
      simp only [E.argList, List.mem_cons] at hx
      cases hx with
      | inl hx => subst hx; exact h.1
      | inr hx => exact termA_list Φ Dom ρ r h.2 x hx
  | .anil, _, x, hx => by simp [E.argList] at hx
  | .lit _, h, _, _ => by simp [TermA] at h
  | .var _, h, _, _ => by simp [TermA] at h
  | .op _ _ _, h, _, _ => by simp [TermA] at h
  | .neg _, h, _, _ => by simp [TermA] at h
  | .cmp _ _ _, h, _, _ => by simp [TermA] at h
  | .call1 _ _, h, _, _ => by simp [TermA] at h
  | .call2 _ _ _, h, _, _ => by simp [TermA] at h
  | .callN _ _, h, _, _ => by simp [TermA] at h

theorem compileS2_ok_both_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) :
    ∀ (e : E), (e.lits2c → e.arOkc ar → e.maxVar ≤ base → ∀ a d, CompOk nov Φ Dom ρ base tgt P e a d) ∧
      (e.litsAc → e.arOkAc ar → e.maxVar ≤ base → ∀ x ∈ e.argList, ∀ a d, CompOk nov Φ Dom ρ base tgt P x a d) := by
  intro e
  induction e with
  | lit n =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      intro hl _ _ a d s hs hm hG _
      have hl' : -M ≤ n ∧ n ≤ M := hl
      have hc : clamp n = some n := by simp [clamp, hl']
      have hg : P[a]? = some (I2.base (I.movi 0 n)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
      refine ⟨step (I.movi 0 n) s, Steps2.go' (I2.base (I.movi 0 n)) a hs hg (Steps2.refl _), ?_, ?_, ?_, ?_⟩
      · simp [step, St.set, hs, compileS2]
      · simp [step, St.set, sem2, hc, encode]
      · intro j _; simp [step, St.set]
      · simp [step, St.set]
  | var k =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      intro _ _ hv a d s hs hm hG _
      have hg : P[a]? = some (I2.base (I.ldr 0 k)) := by simpa [compileS2] using hG 0 _ (by simp [compileS2])
      refine ⟨step (I.ldr 0 k) s, Steps2.go' (I2.base (I.ldr 0 k)) a hs hg (Steps2.refl _), ?_, ?_, ?_, ?_⟩
      · simp [step, St.set, hs, compileS2]
      · simp [step, St.set, sem2, hm k (by simp [E.maxVar] at hv; omega)]
      · intro j _; simp [step, St.set]
      · simp [step, St.set]
  | neg e ih =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ih := ih.1
      intro hl har hv a d
      by_cases hlit : ∃ n, e = .lit n
      · obtain ⟨n, rfl⟩ := hlit
        intro s hs hm hG hTm
        have hl' : -M ≤ n ∧ n ≤ M := hl
        have hc : clamp n = some n := by simp [clamp, hl']
        have hg : P[a]? = some (I2.base (I.movi 0 (-n))) := by
          simpa [compileS2] using hG 0 _ (by simp [compileS2])
        refine ⟨step (I.movi 0 (-n)) s, Steps2.go' (I2.base (I.movi 0 (-n))) a hs hg (Steps2.refl _), ?_, ?_, ?_, ?_⟩
        · simp [step, St.set, hs, compileS2]
        · simp [step, St.set, sem2, hc, encode]
        · intro j _; simp [step, St.set]
        · simp [step, St.set]
      · exact neg2_ok_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt P e a d hl (fun n h => hlit ⟨n, h⟩)
          (ih hl har (by simpa [E.maxVar] using hv) a d)
  | cmp c l r ihl ihr =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ihl := ihl.1
      replace ihr := ihr.1
      intro hl har hv a d
      exact cmp2_ok_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt P c l r a d hl.1 hl.2
        (by simp only [E.maxVar] at hv; omega) (by simp only [E.maxVar] at hv; omega)
        (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega)) (ihr hl.2 har.2 (by simp only [E.maxVar] at hv; omega))
  | op o l r ihl ihr =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ihl := ihl.1
      replace ihr := ihr.1
      intro hl har hv a d
      by_cases hsr : simpleR r = true
      · exact op2_simple_ok_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt P o l r a d hl.1 hl.2
          (by simp only [E.maxVar] at hv; omega) hsr (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega) a d)
      · have hsr' : simpleR r = false := by simpa using hsr
        exact op2_gen_ok_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt P o l r a d hl.1 hl.2 hsr'
          (ihl hl.1 har.1 (by simp only [E.maxVar] at hv; omega) a d)
          (fun a' => ihr hl.2 har.2 (by simp only [E.maxVar] at hv; omega) a' (d + 1))
  | call1 f x ih =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ih := ih.1
      intro hl har hv a d
      exact call1_okc_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt ar P hcall f x a d har.1 hl (ih hl har.2 (by simpa [E.maxVar] using hv) a d)
  | call2 f x y ihx ihy =>
      refine ⟨?_, fun h => by simp [E.litsAc] at h⟩
      replace ihx := ihx.1
      replace ihy := ihy.1
      intro hl har hv a d
      exact call2_okc_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt ar P hcall f x y a d har.1 hl.1 hl.2
        (ihx hl.1 har.2.1 (by simp only [E.maxVar] at hv; omega) a d)
        (fun a' => ihy hl.2 har.2.2 (by simp only [E.maxVar] at hv; omega) a' (d + 1))

  | anil =>
      exact ⟨fun h => by simp [E.lits2c] at h, fun _ _ _ x hx => by simp [E.argList] at hx⟩
  | acons x r ihx ihr =>
      refine ⟨fun h => by simp [E.lits2c] at h, fun hl har hv y hy => ?_⟩
      simp only [E.argList, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ihx.1 hl.1 har.1 (by simp only [E.maxVar] at hv; omega)
      · exact ihr.2 hl.2 har.2 (by simp only [E.maxVar] at hv; omega) y hy
  | callN f args ih =>
      refine ⟨fun hl har hv a d => ?_, fun h => by simp [E.litsAc] at h⟩
      have hA := ih.2 hl har.2.2 (by simpa [E.maxVar] using hv)
      intro s hs hm hG hTm
      obtain ⟨hTA, hD⟩ := hTm
      exact callN_ok_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt ar P hcall f args a d har.1 har.2.1 (litsA_list args hl)
        (fun x hx a d => hA x hx a d) s hs hm hG (termA_list Φ Dom ρ args hTA) hD


theorem compileS2_ok_both (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) :
    ∀ (e : E), (e.lits2c → e.arOkc ar → e.maxVar ≤ base → ∀ a d, CompOk nov Φ Dom ρ base tgt P e a d) ∧
      (e.litsAc → e.arOkAc ar → e.maxVar ≤ base → ∀ x ∈ e.argList, ∀ a d, CompOk nov Φ Dom ρ base tgt P x a d) := compileS2_ok_both_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt ar P hcall

/-- 呼びを許す版の `lits`(旧: `callN` を含む式は対象外) -/
def E.lits2 : E → Prop
  | .lit n => -M ≤ n ∧ n ≤ M
  | .var _ => True
  | .op _ l r => l.lits2 ∧ r.lits2
  | .neg e => e.lits2
  | .cmp _ l r => l.lits2 ∧ r.lits2
  | .call1 _ a => a.lits2
  | .call2 _ a b => a.lits2 ∧ b.lits2
  | .anil => False
  | .acons _ _ => False
  | .callN _ _ => False

/-- 呼びの引数の個数が、関数の仮引数の個数 `ar f` に合っている(旧: `callN` を含む式は対象外) -/
def E.arOk (ar : Nat → Nat) : E → Prop
  | .lit _ => True
  | .var _ => True
  | .op _ l r => l.arOk ar ∧ r.arOk ar
  | .neg e => e.arOk ar
  | .cmp _ l r => l.arOk ar ∧ r.arOk ar
  | .call1 f a => ar f = 1 ∧ a.arOk ar
  | .call2 f a b => ar f = 2 ∧ a.arOk ar ∧ b.arOk ar
  | .anil => False
  | .acons _ _ => False
  | .callN _ _ => False

theorem lits2_c : ∀ e : E, e.lits2 → e.lits2c
  | .lit _, h => h
  | .var _, _ => trivial
  | .op _ l r, h => ⟨lits2_c l h.1, lits2_c r h.2⟩
  | .neg e, h => lits2_c e h
  | .cmp _ l r, h => ⟨lits2_c l h.1, lits2_c r h.2⟩
  | .call1 _ a, h => lits2_c a h
  | .call2 _ a b, h => ⟨lits2_c a h.1, lits2_c b h.2⟩
  | .anil, h => h.elim
  | .acons _ _, h => h.elim
  | .callN _ _, h => h.elim

theorem arOk_c (ar : Nat → Nat) : ∀ e : E, e.arOk ar → e.arOkc ar
  | .lit _, _ => trivial
  | .var _, _ => trivial
  | .op _ l r, h => ⟨arOk_c ar l h.1, arOk_c ar r h.2⟩
  | .neg e, h => arOk_c ar e h
  | .cmp _ l r, h => ⟨arOk_c ar l h.1, arOk_c ar r h.2⟩
  | .call1 _ a, h => ⟨h.1, arOk_c ar a h.2⟩
  | .call2 _ a b, h => ⟨h.1, arOk_c ar a h.2.1, arOk_c ar b h.2.2⟩
  | .anil, h => h.elim
  | .acons _ _, h => h.elim
  | .callN _ _, h => h.elim

theorem lits_lits2 : ∀ e : E, e.lits → e.lits2
  | .lit n, h => h
  | .var k, _ => trivial
  | .op o l r, h => ⟨lits_lits2 l h.1, lits_lits2 r h.2⟩
  | .neg e, h => lits_lits2 e h
  | .cmp c l r, h => ⟨lits_lits2 l h.1, lits_lits2 r h.2⟩
  | .call1 _ _, h => h.elim
  | .call2 _ _ _, h => h.elim

theorem simpleR_lits : ∀ r : E, simpleR r = true → r.lits2 → r.lits := fun r h hl => simpleR_litsc r h (lits2_c r hl)

theorem sem2_inR (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) : ∀ e : E, e.lits2 → InR (sem2 Φ ρ e) := fun e h => sem2_inRc Φ hΦ ρ hρ e (lits2_c e h)

theorem mb_sound2 (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hv : ∀ k, ∃ z, ρ k = some z) :
    ∀ e : E, e.lits2 → mb nov e = false → ∃ z, sem2 Φ ρ e = some z := fun e h hm => mb_sound2c nov Φ hΦ hnov ρ hρ hv e (lits2_c e h) hm

theorem guard_ok2 (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat) :
    ∀ (as : List E) (i fo : Nat) (s : St), (∀ a ∈ as, a.lits2) →
      (guardCode nov base as i fo).size ≤ fo → s.pc = 0 → s.r 13 = NICHE →
      (∀ j (h : j < as.length), mb nov as[j] = true → s.m (base + i + j) = encode (sem2 Φ ρ as[j])) →
      ∃ s', Steps (guardCode nov base as i fo) s s' ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk ∧
        s'.r 13 = NICHE ∧
        ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → s'.pc = (guardCode nov base as i fo).size) ∧
        ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = fo) := fun as i fo s hl hsz hpc hr hm => guard_ok2c nov Φ hΦ hnov ρ hρ hvs base as i fo s (fun a ha => lits2_c a (hl a ha)) hsz hpc hr hm


theorem tail_okL (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits2) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (tailIL nov base d as) s s' ∧ s'.stk = s.stk ∧ s'.m = s.m ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (tailIL nov base d as).size ∧ ∀ k (h : k < as.length), s'.r k = encode (sem2 Φ ρ as[k])) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (tailIL nov base d as).size + 2) := tail_okLc nov Φ hΦ hnov ρ hρ hvs base as (fun a ha => lits2_c a (hl a ha)) d s hs hslot


theorem callEnd_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List E) (hl : ∀ a ∈ as, a.lits2) (d f a' : Nat) (har : ar f = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom f (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (siteTail nov base tgt a' d f as)[k]? = some x → P[a' + k]? = some x)
    (s : St) (hs : s.pc = a') (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a' + (siteTail nov base tgt a' d f as).size ∧
      s'.r 0 = encode (callSem (Φ f) (as.map (sem2 Φ ρ))) ∧ s'.m = s.m ∧ s'.stk = s.stk := callEnd_okc nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall as (fun a ha => lits2_c a (hl a ha)) d f a' har hD hG s hs hslot


theorem call1_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x : E) (a d : Nat) (har : ar f = 1) (hx : x.lits2) (ih : CompOk nov Φ Dom ρ base tgt P x a d) :
    CompOk nov Φ Dom ρ base tgt P (.call1 f x) a d := call1_okc nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall f x a d har (lits2_c x hx) ih


theorem call2_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (x y : E) (a d : Nat) (har : ar f = 2) (hx : x.lits2) (hy : y.lits2)
    (ihx : CompOk nov Φ Dom ρ base tgt P x a d) (ihy : ∀ a', CompOk nov Φ Dom ρ base tgt P y a' (d + 1)) :
    CompOk nov Φ Dom ρ base tgt P (.call2 f x y) a d := call2_okc nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall f x y a d har (lits2_c x hx) (lits2_c y hy) ihx ihy


theorem compileS2_ok_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int)
    (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) :
    ∀ (e : E), e.lits2 → e.arOk ar → e.maxVar ≤ base → ∀ a d, CompOk nov Φ Dom ρ base tgt P e a d :=
  fun e hl har hv a d => (compileS2_ok_both_at nov Φ Dom hΦ ρ hnov hρ hvs base tgt ar P hcall e).1 (lits2_c e hl) (arOk_c ar e har) hv a d



theorem compileS2_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) :
    ∀ (e : E), e.lits2 → e.arOk ar → e.maxVar ≤ base → ∀ a d, CompOk nov Φ Dom ρ base tgt P e a d := compileS2_ok_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt ar P hcall

theorem envOf_inR_gen (vs : List (Option Int)) (hv : ∀ v ∈ vs, InR v) (k : Nat) : InR (envOf vs k) := by
  unfold envOf
  cases h : vs[k]? with
  | none => intro z hz; simp at hz; subst hz; unfold M; omega
  | some v =>
      cases v with
      | none => intro z hz; simp at hz; subst hz; unfold M; omega
      | some z0 => exact hv _ (List.mem_of_getElem? h)

/-- 呼びの無い本体 `body f`(仮引数 `ar f` 個)の関数の表の意味: 引数の値の並び `vs` を環境にして本体を評価する -/
def leafΦ (body : Nat → E) (f : Nat) (vs : List (Option Int)) : Option Int := sem (envOf vs) (body f)

theorem leafΦ_inR (body : Nat → E) (hb : ∀ f, (body f).lits) :
    ∀ f vs, (∀ v ∈ vs, InR v) → InR (leafΦ body f vs) := by
  intro f vs hv
  exact sem_inR (envOf vs) (envOf_inR_gen vs hv) (body f) (hb f)

/-- 呼び先が `fcode`(呼びの無い本体)で、関数ごとに `P` の `tgt f` 番目に置かれていれば、呼び先の契約 `hcall` が成り立つ -/
theorem hcall_leaf (nov : AOp → E → E → Bool) (Dom : Nat → List (Option Int) → Prop)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → E) (ar tgt : Nat → Nat) (P : Array I2)
    (hb : ∀ f, (body f).lits ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcode nov (ar f) (body f))[k]? = some x → P[tgt f + k]? = some x) :
    ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (leafΦ body f vs) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro f vs s hpc hlen hall hin hreg _
  have hvs' : ∀ k, ∃ z, envOf vs k = some z := by
    intro k; unfold envOf
    cases h : vs[k]? with
    | none => exact ⟨0, rfl⟩
    | some v => cases v with
      | none => exact ⟨0, rfl⟩
      | some z => exact ⟨z, rfl⟩
  exact fcode_ok_at nov hnov (envOf vs) (envOf_inR_gen vs hin) hvs' (ar f) (body f) (hb f).1 (hb f).2 P (tgt f) (hP f) s hpc (by
    intro k hk
    have hk' : k < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[k] (List.getElem_mem hk')
    have : envOf vs k = vs[k] := by simp [envOf, List.getElem?_eq_getElem hk', hz]
    rw [this]; exact hreg k hk')

/-- 関数の全体の骨組み(本体 `B` は呼びを含んでもよい): `enter`・仮引数の `str`・本体・`leave`・`ret` -/
def fcodeG (n : Nat) (B : Array I2) : Array I2 :=
  #[I2.enter] ++ (pstore n).map I2.base ++ B ++ #[I2.leave, I2.ret]

theorem fG_stores (n : Nat) (B : Array I2) :
    ∀ i (hi : i < (pstore n).size), (fcodeG n B)[1 + i]? = some (I2.base (pstore n)[i]) := by
  intro i hi
  have hi' : i < n := by simpa [pstore_size] using hi
  simp [fcodeG, Array.getElem?_append, pstore_size, hi', Array.getElem?_eq_getElem hi]

theorem fG_body (n : Nat) (B : Array I2) :
    ∀ i (hi : i < B.size), (fcodeG n B)[(1 + n) + i]? = some B[i] := by
  intro i hi
  simp [fcodeG, Array.getElem?_append, pstore_size]
  rw [if_neg (by omega), if_pos (by omega)]
  have e1 : 1 + n + i - 1 - n = i := by omega
  simp [e1, Array.getElem?_eq_getElem hi]

theorem fG_leave (n : Nat) (B : Array I2) : (fcodeG n B)[(1 + n) + B.size]? = some I2.leave := by
  simp [fcodeG, Array.getElem?_append, pstore_size]
  rw [if_neg (by omega), if_neg (by omega)]
  have e1 : 1 + n + B.size - 1 - n - B.size = 0 := by omega
  simp [e1]

theorem fG_ret (n : Nat) (B : Array I2) : (fcodeG n B)[(1 + n) + B.size + 1]? = some I2.ret := by
  simp [fcodeG, Array.getElem?_append, pstore_size]
  rw [if_neg (by omega), if_neg (by omega)]
  have e1 : 1 + n + B.size - n - B.size = 1 := by omega
  simp [e1]

theorem fG_enter (n : Nat) (B : Array I2) : (fcodeG n B)[0]? = some I2.enter := by
  simp [fcodeG, Array.getElem?_append]

theorem fG_size (n : Nat) (B : Array I2) : (fcodeG n B).size = 1 + n + B.size + 2 := by
  simp [fcodeG, pstore_size]; omega

theorem fcodeG_ok_at (n : Nat) (B : Array I2) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcodeG n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int)
    (hbody : ∀ s : St, s.pc = a + 1 + n → (∀ k < n, s.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 1 + n + k]? = some x) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + 1 + n + B.size ∧ s'.r 0 = encode res ∧ s'.stk = s.stk)
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (R k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have g1 : Steps2 P s s1 := by
    rw [hs1]; exact Steps2.go' I2.enter a hs (by simpa using hG 0 _ (fG_enter n B)) (Steps2.refl _)
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1⟩ := pstore_nostr_m n { s1 with pc := 0 } rfl
  have hst := Steps2.embed ht P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fG_stores n B i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : Steps2 P s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢; exact this
  have htpc : ({ t with pc := t.pc + (a + 1) } : St).pc = a + 1 + n := by simp [pt]; omega
  obtain ⟨u, hu, pu, ru, ku⟩ := hbody { t with pc := t.pc + (a + 1) } htpc (by
      intro k hk
      show t.m k = _
      rw [mt1 k hk]; show s1.r k = _; rw [e1r]; exact hr k hk)
    (fun k x hk => by
      have := hG _ _ (by
        have hlt : k < B.size := by
          cases Nat.lt_or_ge k B.size with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none h] at hk
        rw [fG_body n B k hlt]; simp [Array.getElem?_eq_getElem hlt] at hk; rw [hk])
      simpa [Nat.add_assoc] using this)
  have hstk : u.stk = (s.m, s.lr) :: s.stk := by simp [ku, kt1, e1k]
  have hu1pc : u.pc = a + ((1 + n) + B.size) := by rw [pu]; omega
  let u2 := step2 I2.leave u
  have hu2 : u2 = { u with pc := u.pc + 1, m := s.m, lr := s.lr, stk := s.stk } := by
    simp [u2, step2, hstk]
  have g3 : Steps2 P u u2 :=
    Steps2.go' I2.leave _ hu1pc (hG _ _ (fG_leave n B)) (Steps2.refl _)
  have hu2pc : u2.pc = a + ((1 + n) + B.size + 1) := by simp [hu2, hu1pc]; omega
  have g4 : Steps2 P u2 (step2 I2.ret u2) :=
    Steps2.go' I2.ret _ hu2pc (hG _ _ (fG_ret n B)) (Steps2.refl _)
  refine ⟨step2 I2.ret u2, g1.trans (hst'.trans (hu.trans (g3.trans g4))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]


/-- `fcodeG_ok_at` の末尾呼びを許す版: 本体は、終わりまで落ちる(これまでの形)か、`leave` のあと兄弟へ飛んで
関数全体を終える(`b g`)かのどちらか -/
theorem fcodeT_ok_at (n : Nat) (B : Array I2) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcodeG n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int) (s : St)
    (hbody : ∀ t : St, t.pc = a + 1 + n → (∀ k < n, t.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 1 + n + k]? = some x) →
      t.stk = (s.m, s.lr) :: s.stk → t.lr = s.lr →
      ∃ u, Steps2 P t u ∧
        ((u.pc = a + 1 + n + B.size ∧ u.r 0 = encode res ∧ u.stk = t.stk) ∨
         (u.pc = s.lr ∧ u.r 0 = encode res ∧ u.m = s.m ∧ u.lr = s.lr ∧ u.stk = s.stk)))
    (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (R k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have g1 : Steps2 P s s1 := by
    rw [hs1]; exact Steps2.go' I2.enter a hs (by simpa using hG 0 _ (fG_enter n B)) (Steps2.refl _)
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1⟩ := pstore_nostr_m n { s1 with pc := 0 } rfl
  have hst := Steps2.embed ht P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fG_stores n B i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : Steps2 P s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢; exact this
  have htpc : ({ t with pc := t.pc + (a + 1) } : St).pc = a + 1 + n := by simp [pt]; omega
  obtain ⟨u, hu, hdis⟩ := hbody { t with pc := t.pc + (a + 1) } htpc (by
      intro k hk
      show t.m k = _
      rw [mt1 k hk]; show s1.r k = _; rw [e1r]; exact hr k hk)
    (fun k x hk => by
      have := hG _ _ (by
        have hlt : k < B.size := by
          cases Nat.lt_or_ge k B.size with
          | inl h => exact h
          | inr h => simp [Array.getElem?_eq_none h] at hk
        rw [fG_body n B k hlt]; simp [Array.getElem?_eq_getElem hlt] at hk; rw [hk])
      simpa [Nat.add_assoc] using this)
    (by show t.stk = _; rw [kt1]; simp [e1k]) (by show t.lr = _; rw [lt1]; simp [hs1, step2])
  have hst' : Steps2 P s { t with pc := t.pc + (a + 1) } := g1.trans hst'
  refine Or.elim hdis ?_ (fun h => ⟨u, hst'.trans hu, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  intro hn
  obtain ⟨pu, ru, ku⟩ := hn
  have hstk : u.stk = (s.m, s.lr) :: s.stk := by simp [ku, kt1, e1k]
  have hu1pc : u.pc = a + ((1 + n) + B.size) := by rw [pu]; omega
  let u2 := step2 I2.leave u
  have hu2 : u2 = { u with pc := u.pc + 1, m := s.m, lr := s.lr, stk := s.stk } := by
    simp [u2, step2, hstk]
  have g3 : Steps2 P u u2 :=
    Steps2.go' I2.leave _ hu1pc (hG _ _ (fG_leave n B)) (Steps2.refl _)
  have hu2pc : u2.pc = a + ((1 + n) + B.size + 1) := by simp [hu2, hu1pc]; omega
  have g4 : Steps2 P u2 (step2 I2.ret u2) :=
    Steps2.go' I2.ret _ hu2pc (hG _ _ (fG_ret n B)) (Steps2.refl _)
  refine ⟨step2 I2.ret u2, hst'.trans (hu.trans (g3.trans g4)), ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]


/-- 呼びを含む本体 `body f` の関数の表を、燃料 `k` 段で展開した意味(燃料が尽きたら `none`) -/
def ΦF (body : Nat → E) : Nat → Nat → List (Option Int) → Option Int
  | 0, _, _ => none
  | k + 1, f, vs => sem2 (ΦF body k) (envOf vs) (body f)

/-- 燃料 `k` 段で、呼び `f vs` の評価が(中の呼びを含めて)燃料内に止まる -/
def DomF (body : Nat → E) : Nat → Nat → List (Option Int) → Prop
  | 0, _, _ => False
  | k + 1, f, vs => Term (ΦF body k) (DomF body k) (envOf vs) (body f)

theorem InR_none : InR none := by intro z hz; cases hz

theorem ΦF_inR (body : Nat → E) (hb : ∀ f, (body f).lits2) :
    ∀ k f vs, (∀ v ∈ vs, InR v) → InR (ΦF body k f vs) := by
  intro k
  induction k with
  | zero => intro f vs _; exact InR_none
  | succ k ih =>
      intro f vs hv
      exact sem2_inR (ΦF body k) ih (envOf vs) (envOf_inR_gen vs hv) (body f) (hb f)

/-- 呼び先が呼びを含む本体の `fcodeG`(`compileS2` の本体)で、関数ごとに `P` の `tgt f` 番目から置かれていれば、
燃料 `k` 段の契約 `hcall` が全部の `k` で成り立つ(`k` についての帰納法。燃料 0 では `DomF` が偽で空) -/
theorem hcall_fuel (nov : AOp → E → E → Bool)
    (hnov : ∀ (Φ : Nat → List (Option Int) → Option Int) o l r, nov o l r = true →
      ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → E) (ar tgt : Nat → Nat) (P : Array I2)
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcodeG (ar f) (compileS2 nov (ar f) tgt (tgt f + 1 + ar f) 0 (body f)))[k]? = some x → P[tgt f + k]? = some x) :
    ∀ k f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) →
      (∀ v ∈ vs, InR v) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) → DomF body k f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (ΦF body k f vs) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k
  induction k with
  | zero => intro f vs s _ _ _ _ _ hD; exact absurd hD (by simp [DomF])
  | succ k ih =>
      intro f vs s hpc hlen hall hin hreg hD
      have hvs' : ∀ j, ∃ z, envOf vs j = some z := by
        intro j; unfold envOf
        cases h : vs[j]? with
        | none => exact ⟨0, rfl⟩
        | some v => cases v with
          | none => exact ⟨0, rfl⟩
          | some z => exact ⟨z, rfl⟩
      have hreg' : ∀ j < ar f, s.r j = encode (envOf vs j) := by
        intro j hj
        have hj' : j < vs.length := by omega
        obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
        have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
        rw [this]; exact hreg j hj'
      have hcomp := compileS2_ok nov (ΦF body k) (DomF body k) (ΦF_inR body (fun f => (hb f).1) k)
        (hnov (ΦF body k)) (envOf vs) (envOf_inR_gen vs hin) hvs' (ar f) tgt ar P ih
        (body f) (hb f).1 (hb f).2.1 (hb f).2.2 (tgt f + 1 + ar f) 0
      exact fcodeG_ok_at (ar f) _ P (tgt f) (hP f) (envOf vs) (sem2 (ΦF body k) (envOf vs) (body f))
        (fun s' hs' hm hGB => by
          obtain ⟨u, hu, pu, ru, mu, ku⟩ := hcomp s' hs' hm hGB hD
          exact ⟨u, hu, pu, ru, ku⟩)
        s hpc hreg'

/-- 呼ぶ側の式 `e`(呼びを含む)の `compileS2` の保存。呼び先は呼びを含む関数の表 `ΦF body k`(燃料 `k` 段)で、
`e` の中の呼びがすべて燃料内で止まる(`Term`)なら、命令列は `sem2 (ΦF body k)` の値を `x0` に残す -/
theorem compileS2_fuel_ok (nov : AOp → E → E → Bool)
    (hnov : ∀ (Φ : Nat → List (Option Int) → Option Int) o l r, nov o l r = true →
      ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → E) (ar tgt : Nat → Nat) (P : Array I2)
    (hb : ∀ f, (body f).lits2 ∧ (body f).arOk ar ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcodeG (ar f) (compileS2 nov (ar f) tgt (tgt f + 1 + ar f) 0 (body f)))[k]? = some x → P[tgt f + k]? = some x)
    (k : Nat) (ρ : Nat → Option Int) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z) (base : Nat)
    (e : E) (he : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ base) (a d : Nat) :
    CompOk nov (ΦF body k) (DomF body k) ρ base tgt P e a d :=
  compileS2_ok nov (ΦF body k) (DomF body k) (ΦF_inR body (fun f => (hb f).1) k) (hnov (ΦF body k)) ρ hρ hvs base tgt ar P
    (hcall_fuel nov hnov body ar tgt P hb hP k) e he har hv a d


/-- 関数表 `Φ`,`Φ'` が「`Dom` で止まる呼びでは `Φ'` も止まり同じ値」なら、式の木でも同じ(止まる条件 `Term` と意味 `sem2`) -/
theorem term_mono_both (Φ Φ' : Nat → List (Option Int) → Option Int) (Dom Dom' : Nat → List (Option Int) → Prop)
    (H : ∀ f vs, Dom f vs → Dom' f vs ∧ Φ' f vs = Φ f vs) (ρ : Nat → Option Int) (e : E) :
    (Term Φ Dom ρ e → Term Φ' Dom' ρ e ∧ sem2 Φ' ρ e = sem2 Φ ρ e) ∧
    (TermA Φ Dom ρ e → TermA Φ' Dom' ρ e ∧ semArgs Φ' ρ e = semArgs Φ ρ e) := by
  induction e with
  | lit n =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    intro _; exact ⟨trivial, rfl⟩
  | var k =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    intro _; exact ⟨trivial, rfl⟩
  | neg e ih =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ih := ih.1
    intro h; obtain ⟨h1, h2⟩ := ih h
    exact ⟨h1, by simp [sem2, h2]⟩
  | op o l r ihl ihr =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ihl := ihl.1
    replace ihr := ihr.1
    intro h; obtain ⟨hl1, hl2⟩ := ihl h.1; obtain ⟨hr1, hr2⟩ := ihr h.2
    exact ⟨⟨hl1, hr1⟩, by simp [sem2, hl2, hr2]⟩
  | cmp c l r ihl ihr =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ihl := ihl.1
    replace ihr := ihr.1
    intro h; obtain ⟨hl1, hl2⟩ := ihl h.1; obtain ⟨hr1, hr2⟩ := ihr h.2
    exact ⟨⟨hl1, hr1⟩, by simp [sem2, hl2, hr2]⟩
  | call1 f a ih =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace ih := ih.1
    intro h; obtain ⟨ha1, ha2⟩ := ih h.1
    have hD : (∀ v ∈ [sem2 Φ' ρ a], ∃ z, v = some z) → Dom' f [sem2 Φ' ρ a] := by
      rw [ha2]; intro hs; exact (H _ _ (h.2 hs)).1
    refine ⟨⟨ha1, hD⟩, ?_⟩
    simp only [sem2, ha2, callSem]
    by_cases hv : [sem2 Φ ρ a].all Option.isSome = true
    · have hs : ∀ v ∈ [sem2 Φ ρ a], ∃ z, v = some z := by
        intro v hv'; simp at hv'; subst hv'; simpa [Option.isSome_iff_exists] using hv
      rw [if_pos hv, if_pos hv]; exact (H _ _ (h.2 hs)).2
    · rw [if_neg hv, if_neg hv]
  | call2 f a b iha ihb =>
    refine ⟨?_, fun h => by simp [TermA] at h⟩
    replace iha := iha.1
    replace ihb := ihb.1
    intro h; obtain ⟨ha1, ha2⟩ := iha h.1; obtain ⟨hb1, hb2⟩ := ihb h.2.1
    have hD : (∀ v ∈ [sem2 Φ' ρ a, sem2 Φ' ρ b], ∃ z, v = some z) → Dom' f [sem2 Φ' ρ a, sem2 Φ' ρ b] := by
      rw [ha2, hb2]; intro hs; exact (H _ _ (h.2.2 hs)).1
    refine ⟨⟨ha1, hb1, hD⟩, ?_⟩
    simp only [sem2, ha2, hb2, callSem]
    by_cases hv : [sem2 Φ ρ a, sem2 Φ ρ b].all Option.isSome = true
    · have hs : ∀ v ∈ [sem2 Φ ρ a, sem2 Φ ρ b], ∃ z, v = some z := by
        intro v hv'; simp at hv'
        simp [Option.isSome_iff_exists] at hv
        cases hv' with
        | inl h1 => subst h1; exact hv.1
        | inr h1 => subst h1; exact hv.2
      rw [if_pos hv, if_pos hv]; exact (H _ _ (h.2.2 hs)).2
    · rw [if_neg hv, if_neg hv]
  | anil =>
    refine ⟨fun h => by simp [Term] at h, fun _ => ⟨trivial, rfl⟩⟩
  | acons x r ihx ihr =>
    refine ⟨fun h => by simp [Term] at h, fun h => ?_⟩
    obtain ⟨hx1, hx2⟩ := ihx.1 h.1
    obtain ⟨hr1, hr2⟩ := ihr.2 h.2
    exact ⟨⟨hx1, hr1⟩, by simp [semArgs, hx2, hr2]⟩
  | callN f args ih =>
    refine ⟨fun h => ?_, fun h => by simp [TermA] at h⟩
    obtain ⟨hA, hD⟩ := h
    obtain ⟨hA', hs⟩ := ih.2 hA
    refine ⟨⟨hA', ?_⟩, ?_⟩
    · rw [hs]; intro hsm; exact (H _ _ (hD hsm)).1
    · simp only [sem2, hs, callSem]
      by_cases hv : (semArgs Φ ρ args).all Option.isSome = true
      · have hs' : ∀ v ∈ semArgs Φ ρ args, ∃ z, v = some z := by
          intro v hv'
          have := List.all_eq_true.mp hv v hv'
          simpa [Option.isSome_iff_exists] using this
        rw [if_pos hv, if_pos hv]; exact (H _ _ (hD hs')).2
      · rw [if_neg hv, if_neg hv]

theorem term_mono (Φ Φ' : Nat → List (Option Int) → Option Int) (Dom Dom' : Nat → List (Option Int) → Prop)
    (H : ∀ f vs, Dom f vs → Dom' f vs ∧ Φ' f vs = Φ f vs) (ρ : Nat → Option Int) :
    ∀ e : E, Term Φ Dom ρ e → Term Φ' Dom' ρ e ∧ sem2 Φ' ρ e = sem2 Φ ρ e :=
  fun e => (term_mono_both Φ Φ' Dom Dom' H ρ e).1

/-- 燃料を 1 段増やしても、止まる呼びは止まったまま・値も同じ -/
theorem ΦF_step (body : Nat → E) :
    ∀ k f vs, DomF body k f vs → DomF body (k + 1) f vs ∧ ΦF body (k + 1) f vs = ΦF body k f vs := by
  intro k
  induction k with
  | zero => intro f vs h; exact absurd h (by simp [DomF])
  | succ k ih =>
      intro f vs h
      have := term_mono (ΦF body k) (ΦF body (k + 1)) (DomF body k) (DomF body (k + 1)) ih (envOf vs) (body f) h
      exact this

/-- 燃料の単調性: 燃料 `k` で止まる呼びは、燃料 `k' ≥ k` でも止まり、値は同じ -/
theorem ΦF_mono (body : Nat → E) (k : Nat) :
    ∀ n f vs, DomF body k f vs → DomF body (k + n) f vs ∧ ΦF body (k + n) f vs = ΦF body k f vs := by
  intro n
  induction n with
  | zero => intro f vs h; exact ⟨h, rfl⟩
  | succ n ih =>
      intro f vs h
      obtain ⟨h1, h2⟩ := ih f vs h
      obtain ⟨h3, h4⟩ := ΦF_step body (k + n) f vs h1
      exact ⟨h3, by show ΦF body (k + n + 1) f vs = _; rw [h4, h2]⟩

theorem ΦF_mono_le (body : Nat → E) {k k' : Nat} (hk : k ≤ k') (f : Nat) (vs : List (Option Int))
    (h : DomF body k f vs) : DomF body k' f vs ∧ ΦF body k' f vs = ΦF body k f vs := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ΦF_mono body k n f vs h

/-- 呼ぶ側の式でも: 燃料 `k` で止まるなら、燃料 `k' ≥ k` でも止まり、`sem2` は同じ -/
theorem sem2_fuel_mono (body : Nat → E) {k k' : Nat} (hk : k ≤ k') (ρ : Nat → Option Int) (e : E)
    (h : Term (ΦF body k) (DomF body k) ρ e) :
    Term (ΦF body k') (DomF body k') ρ e ∧ sem2 (ΦF body k') ρ e = sem2 (ΦF body k) ρ e :=
  term_mono _ _ _ _ (fun f vs hd => ΦF_mono_le body hk f vs hd) ρ e h


theorem pair_steps (a b : Nat) (s : St) (hs : s.pc = 0) :
    Steps #[I.ldr 9 a, I.str 9 b] s (step (I.str 9 b) (step (I.ldr 9 a) s)) := by
  apply Steps.go (I.ldr 9 a) (by simp [hs]) (by simp [hs])
  apply Steps.go (I.str 9 b) (by simp [step, St.set, hs]) (by simp [step, St.set, hs])
  exact Steps.refl _

/-- 自分への末尾呼びの書き戻し: 実引数の一時スロット `base+d+i` から仮引数のスロット `i` へ(`ldr x9; str x9`) -/
def moveCode (base d : Nat) : Nat → Array I
  | 0 => #[]
  | n + 1 => moveCode base d n ++ #[I.ldr 9 (base + d + n), I.str 9 n]

theorem moveCode_size (base d n : Nat) : (moveCode base d n).size = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [moveCode, ih]; omega

theorem moves_ok (base d : Nat) :
    ∀ (n : Nat) (s : St), s.pc = 0 →
      ∃ s', Steps (moveCode base d n) s s' ∧ s'.pc = 2 * n ∧ (∀ j < n, s'.m j = s.m (base + d + j)) ∧
        (∀ j, n ≤ j → s'.m j = s.m j) ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro n
  induction n with
  | zero => intro s hs; exact ⟨s, by simpa [moveCode] using Steps.refl s, by simp [hs], by simp, by simp, rfl, rfl⟩
  | succ n ih =>
      intro s hs
      obtain ⟨t1, h1, p1, m1, m2, l1, k1⟩ := ih s hs
      have hp := pair_steps (base + d + n) n { t1 with pc := 0 } rfl
      have hP : (step (I.str 9 n) (step (I.ldr 9 (base + d + n)) { t1 with pc := 0 })).pc = 2 := by
        simp [step, St.set]
      have hc := Steps.append' h1 (by rw [p1, moveCode_size]) hp (by simpa using hP)
      have hv : t1.m (base + d + n) = s.m (base + d + n) := m2 _ (by omega)
      refine ⟨_, by simpa [moveCode] using hc, ?_, ?_, ?_, ?_, ?_⟩
      · simp [moveCode_size]; omega
      · intro j hj
        by_cases hjn : j = n
        · subst hjn; simp [step, St.set, hv]
        · simp [step, St.set, hjn]; exact m1 j (by omega)
      · intro j hj
        have : j ≠ n := by omega
        simp [step, St.set, this]; exact m2 j (by omega)
      · simp [step, St.set]; exact l1
      · simp [step, St.set]; exact k1

/-- 遅い字面の書き戻し: 遅ければ `movi x9, c; str x9`、さもなくば枠から `ldr x9; str x9` -/
def moveI (base d : Nat) (lt : Nat → Option Int) (n : Nat) : Array I :=
  match lt n with
  | some c => #[I.movi 9 c, I.str 9 n]
  | none => #[I.ldr 9 (base + d + n), I.str 9 n]

def moveCodeL (base d : Nat) (lt : Nat → Option Int) : Nat → Array I
  | 0 => #[]
  | n + 1 => moveCodeL base d lt n ++ moveI base d lt n

theorem moveI_size (base d : Nat) (lt : Nat → Option Int) (n : Nat) : (moveI base d lt n).size = 2 := by
  unfold moveI; split <;> rfl

theorem moveCodeL_size (base d : Nat) (lt : Nat → Option Int) (n : Nat) : (moveCodeL base d lt n).size = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [moveCodeL, ih, moveI_size]; omega

theorem pairM_steps (c : Int) (b : Nat) (s : St) (hs : s.pc = 0) :
    Steps #[I.movi 9 c, I.str 9 b] s (step (I.str 9 b) (step (I.movi 9 c) s)) := by
  apply Steps.go (I.movi 9 c) (by simp [hs]) (by simp [hs])
  apply Steps.go (I.str 9 b) (by simp [step, St.set, hs]) (by simp [step, St.set, hs])
  exact Steps.refl _

theorem moveI_ok (base d : Nat) (lt : Nat → Option Int) (n : Nat) (t : St) (ht : t.pc = 0) :
    ∃ X : St, Steps (moveI base d lt n) t X ∧ X.pc = 2 ∧
      (∀ j, X.m j = if j = n then (match lt n with | some c => BitVec.ofInt 64 c | none => t.m (base + d + n)) else t.m j) ∧
      X.lr = t.lr ∧ X.stk = t.stk := by
  cases hln : lt n with
  | none =>
      have h := pair_steps (base + d + n) n t ht
      have e : moveI base d lt n = #[I.ldr 9 (base + d + n), I.str 9 n] := by simp [moveI, hln]
      rw [e]
      exact ⟨_, h, by simp [step, St.set, ht], by intro j; simp [step, St.set, hln], by simp [step, St.set], by simp [step, St.set]⟩
  | some c =>
      have h := pairM_steps c n t ht
      have e : moveI base d lt n = #[I.movi 9 c, I.str 9 n] := by simp [moveI, hln]
      rw [e]
      exact ⟨_, h, by simp [step, St.set, ht], by intro j; simp [step, St.set, hln], by simp [step, St.set], by simp [step, St.set]⟩

theorem moves_okL (base d : Nat) (lt : Nat → Option Int) :
    ∀ (n : Nat) (s : St), s.pc = 0 →
      ∃ s', Steps (moveCodeL base d lt n) s s' ∧ s'.pc = 2 * n ∧
        (∀ j < n, s'.m j = (match lt j with | some c => BitVec.ofInt 64 c | none => s.m (base + d + j))) ∧
        (∀ j, n ≤ j → s'.m j = s.m j) ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro n
  induction n with
  | zero => intro s hs; exact ⟨s, by simpa [moveCodeL] using Steps.refl s, by simp [hs], by simp, by simp, rfl, rfl⟩
  | succ n ih =>
      intro s hs
      obtain ⟨t1, h1, p1, m1, m2, l1, k1⟩ := ih s hs
      obtain ⟨X, hX, xp, xm, xl, xk⟩ := moveI_ok base d lt n { t1 with pc := 0 } rfl
      have hc := Steps.append' h1 (by rw [p1, moveCodeL_size]) hX (by rw [xp, moveI_size])
      have hv : t1.m (base + d + n) = s.m (base + d + n) := m2 _ (by omega)
      refine ⟨_, by simpa [moveCodeL] using hc, ?_, ?_, ?_, ?_, ?_⟩
      · simp [moveCodeL_size, moveI_size, xp]; omega
      · intro j hj
        by_cases hjn : j = n
        · subst hjn; rw [xm]; simp [hv]
        · rw [xm, if_neg hjn]; exact m1 j (by omega)
      · intro j hj
        have : j ≠ n := by omega
        rw [xm, if_neg this]; exact m2 j (by omega)
      · simpa using xl.trans l1
      · simpa using xk.trans k1

theorem moveVal (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) (as : List E) (base d : Nat) (m : Nat → W)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∀ k (hk : k < as.length), (match lateAt as k with | some c => BitVec.ofInt 64 c | none => m (base + d + k)) = encode (sem2 Φ ρ as[k]) := by
  intro k hk
  cases hl : lateAt as k with
  | none => exact hslot k hk (by rw [← lateAt_get as k hk]; exact hl)
  | some c =>
      have := lateN_sem Φ ρ _ c (by rw [← lateAt_get as k hk]; exact hl)
      simp [this, encode]

/-- 自分への末尾呼びの I の部分: `movz x13`(見張りがあれば)・`__` の見張り(行き先 = 書き戻しと `b entry` の次の `movz x0`)・書き戻し -/
def stI (nov : AOp → E → E → Bool) (base d : Nat) (as : List E) : Array I :=
  (if as.any (mb nov) then #[I.movz 13] else #[]) ++
    guardCode nov base as d ((guardCode nov base as d 0).size + 2 * as.length + 1) ++ moveCodeL base d (lateAt as) as.length

theorem stI_ok_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int) (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits2) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (stI nov base d as) s s' ∧ s'.stk = s.stk ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (stI nov base d as).size ∧ (∀ k (h : k < as.length), s'.m k = encode (sem2 Φ ρ as[k]))) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (stI nov base d as).size + 1) := by
  by_cases hany : as.any (mb nov) = true
  · have hsite : stI nov base d as =
        (#[I.movz 13] ++ guardCode nov base as d ((guardCode nov base as d 0).size + 2 * as.length + 1)) ++ moveCodeL base d (lateAt as) as.length := by
      simp [stI, hany]
    obtain ⟨u1, hu1, up, ur13, ur, um⟩ := L_movz13 #[I.movz 13] (by simp) (by simp) s hs
    have hu1ls := Steps.ls_eq hu1
    obtain ⟨s2, hg, gm, gl, gk, gr13, gall, gnone⟩ := guard_ok2c_at nov Φ hΦ ρ hnov hρ hvs base as d
      ((guardCode nov base as d 0).size + 2 * as.length + 1) { u1 with pc := 0 } (fun a ha => lits2_c a (hl a ha))
      (by rw [guardCode_size]; omega) rfl ur13 (by
        intro j hj hmj; show u1.m _ = _; rw [um]; exact hslot j hj (by cases hh : lateN as[j] with | none => rfl | some c => exact absurd (lateN_mb nov _ c hh) (by simpa using hmj)))
    have hMG := Steps.append hu1 (by simp [up]) hg
    have hGs : (guardCode nov base as d ((guardCode nov base as d 0).size + 2 * as.length + 1)).size
        = (guardCode nov base as d 0).size := guardCode_size nov base as d _
    by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
    · have gp := gall hall
      obtain ⟨sL, hL, lp, lm1, lm2, ll, lk⟩ := moves_okL base d (lateAt as) as.length { s2 with pc := 0 } rfl
      have hTL := Steps.append hMG (by simp [gp, hGs]; omega) hL
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_⟩
      · show sL.stk = _; rw [lk]; show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · intro _
        refine ⟨?_, ?_⟩
        · show sL.pc + _ = _
          rw [lp, hsite]; simp [hGs, moveCodeL_size]; omega
        · intro k hk
          show sL.m k = _
          rw [lm1 k hk]
          exact moveVal Φ ρ as base d s2.m (fun j hj hn => by
            show s2.m _ = _; rw [gm]; show u1.m _ = _; rw [um]; exact hslot j hj hn) k hk
      · intro hex
        obtain ⟨a, ha, hn⟩ := hex
        obtain ⟨z, hz⟩ := hall a ha
        rw [hn] at hz; cases hz
    · have hex : ∃ a ∈ as, sem2 Φ ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
        cases h : sem2 Φ ρ a with
        | none => exact absurd ⟨a, ha, h⟩ hn
        | some z => exact ⟨z, rfl⟩))
      have gp := gnone hex
      have hTL := (hMG.left (moveCodeL base d (lateAt as) as.length))
      refine ⟨_, by rw [hsite]; exact hTL, ?_, ?_, ?_⟩
      · show s2.stk = _; rw [gk]; show u1.stk = _; rw [hu1ls.2]
      · intro hall'; exact absurd hall' hall
      · intro _
        show s2.pc + 1 = _
        rw [gp, hsite]; simp [hGs, moveCodeL_size]; omega
  · have hn : ∀ a ∈ as, mb nov a = false := by
      intro a ha
      cases h : mb nov a with
      | false => rfl
      | true => exact absurd (by simp [List.any_eq_true]; exact ⟨a, ha, h⟩) hany
    have hG : guardCode nov base as d ((guardCode nov base as d 0).size + 2 * as.length + 1) = #[] :=
      guardCode_nil nov base as d _ hn
    have hsite : stI nov base d as = moveCodeL base d (lateAt as) as.length := by
      simp [stI, hany, hG]
    have hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z := fun a ha =>
      mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs a (lits2_c a (hl a ha)) (hn a ha)
    obtain ⟨sL, hL, lp, lm1, lm2, ll, lk⟩ := moves_okL base d (lateAt as) as.length s hs
    refine ⟨sL, by rw [hsite]; exact hL, lk, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_⟩
      · rw [lp, hsite]; simp [moveCodeL_size]
      · intro k hk
        rw [lm1 k hk]; exact moveVal Φ ρ as base d s.m hslot k hk
    · intro hex
      obtain ⟨a, ha, hn'⟩ := hex
      obtain ⟨z, hz⟩ := hall a ha
      rw [hn'] at hz; cases hz

theorem stI_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (as : List E) (hl : ∀ a ∈ as, a.lits2) (d : Nat) (s : St) (hs : s.pc = 0)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps (stI nov base d as) s s' ∧ s'.stk = s.stk ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = (stI nov base d as).size ∧ (∀ k (h : k < as.length), s'.m k = encode (sem2 Φ ρ as[k]))) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) → s'.pc = (stI nov base d as).size + 1) :=
  stI_ok_at nov Φ hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base as hl d s hs hslot

/-- 実引数を左から評価して枠の `base+d+i` に置く(`call2_ok` の前半を、個数について一般にしたもの) -/
def argsCode2 (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) : Nat → Nat → List E → Array I2
  | _, _, [] => #[]
  | a, d, x :: xs => (compileS2 nov base tgt a d x ++ #[I2.base (I.str 0 (base + d))]) ++
      argsCode2 nov base tgt (a + (compileS2 nov base tgt a d x).size + 1) (d + 1) xs

theorem args2_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (ρ : Nat → Option Int) (base : Nat) (tgt : Nat → Nat) (P : Array I2) :
    ∀ (as : List E), (∀ x ∈ as, ∀ a d, CompOk nov Φ Dom ρ base tgt P x a d) → (∀ x ∈ as, Term Φ Dom ρ x) →
    ∀ (a d : Nat) (s : St), s.pc = a → (∀ k < base, s.m k = encode (ρ k)) →
      (∀ k x, (argsCode2 nov base tgt a d as)[k]? = some x → P[a + k]? = some x) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + (argsCode2 nov base tgt a d as).size ∧
        (∀ i (h : i < as.length), s'.m (base + d + i) = encode (sem2 Φ ρ as[i])) ∧
        (∀ j < base + d, s'.m j = s.m j) ∧ s'.stk = s.stk := by
  intro as
  induction as with
  | nil =>
      intro _ _ a d s hs _ _
      exact ⟨s, Steps2.refl _, by simp [argsCode2, hs], by simp, by simp, rfl⟩
  | cons x xs ih =>
      intro hc ht a d s hs hm hG
      have hG0 : ∀ k y, ((compileS2 nov base tgt a d x ++ #[I2.base (I.str 0 (base + d))]) ++
          argsCode2 nov base tgt (a + (compileS2 nov base tgt a d x).size + 1) (d + 1) xs)[k]? = some y → P[a + k]? = some y := by
        simpa [argsCode2] using hG
      have hG1 := place_left hG0
      have hGx := place_left hG1
      obtain ⟨s1, h1, p1, r1, m1, k1⟩ := hc x (by simp) a d s hs hm hGx (ht x (by simp))
      obtain ⟨s2, hs2⟩ : ∃ s2, s2 = step (I.str 0 (base + d)) s1 := ⟨_, rfl⟩
      have e2pc : s2.pc = a + (compileS2 nov base tgt a d x).size + 1 := by simp [hs2, step, p1]
      have hstr : Steps2 P s1 s2 := by
        rw [hs2]
        exact Steps2.go' (I2.base (I.str 0 (base + d))) (a + (compileS2 nov base tgt a d x).size) p1
          (by simpa using place_right hG1 0 _ (by simp)) (Steps2.refl _)
      have s2m : ∀ j, s2.m j = if j = base + d then s1.r 0 else s1.m j := by intro j; simp [hs2, step]
      obtain ⟨s3, h3, p3, m3, n3, k3⟩ := ih (fun y hy => hc y (by simp [hy])) (fun y hy => ht y (by simp [hy]))
        (a + (compileS2 nov base tgt a d x).size + 1) (d + 1) s2 e2pc (by
          intro k hk
          have : k ≠ base + d := by omega
          rw [s2m, if_neg this, m1 k (by omega)]; exact hm k hk)
        (by simpa [Nat.add_assoc] using place_right hG0)
      refine ⟨s3, h1.trans (hstr.trans h3), ?_, ?_, ?_, ?_⟩
      · rw [p3]; simp [argsCode2]; omega
      · intro i hi
        cases i with
        | zero =>
            simp only [Nat.add_zero]
            rw [n3 (base + d) (by omega), s2m, if_pos rfl, r1]; simp
        | succ i =>
            have := m3 i (by simpa using hi)
            have e : base + d + (i + 1) = base + (d + 1) + i := by omega
            rw [e, this]; simp
      · intro j hj
        rw [n3 j (by omega), s2m, if_neg (by omega), m1 j (by omega)]
      · rw [k3, hs2, (step_ls _ _).2]; exact k1

/-- 自分への末尾呼びの尾: `stI`・`b entry`(戻る)・`UNIT: movz x0`。`a'` はこの尾の絶対位置、`entry` は戻り先の絶対位置 -/
def stTail (nov : AOp → E → E → Bool) (base d : Nat) (as : List E) (a' entry : Nat) : Array I2 :=
  (stI nov base d as).map I2.base ++ #[I2.bk (a' + (stI nov base d as).size - entry), I2.base (I.movz 0)]

theorem stTail_size (nov : AOp → E → E → Bool) (base d : Nat) (as : List E) (a' entry : Nat) :
    (stTail nov base d as a' entry).size = (stI nov base d as).size + 2 := by
  simp [stTail]

def loopT (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (as : List E) (T0 entry : Nat) : Array I2 :=
  argsCodeL nov base tgt T0 0 as ++ stTail nov base 0 as (T0 + (argsCodeL nov base tgt T0 0 as).size) entry

/-- 条件つきの値の行 + 自分への末尾呼びの本体の命令列。入口は `a0`(仮引数の `str` の直後)、仮引数は枠の `0..n-1`
(`n = as.length`)。`c` が成り立てば `v`、外れれば `f(as)` の末尾呼び(`sign_asm.py` の `b entry`) -/
def lpV (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (n a0 : Nat) : Array I2 :=
  compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v

def lpFo (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (n a0 : Nat) : Nat :=
  (compileC nov n 0 0 c).size + (lpV nov tgt c v n a0).size + 1

def lpT (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as : List E) (a0 : Nat) : Array I2 :=
  loopT nov as.length tgt as (a0 + lpFo nov tgt c v as.length a0) a0

def loopCode (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (c : Cn) (v : E) (as : List E) (a0 : Nat) : Array I2 :=
  (compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ lpV nov tgt c v as.length a0 ++
    #[I2.base (I.b ((lpT nov tgt c v as a0).size + 1))] ++ lpT nov tgt c v as a0

/-- 関数の表の意味(燃料 `k` 回まで回る) -/
def LΦ (Φ : Nat → List (Option Int) → Option Int) (c : Cn) (v : E) (as : List E) : Nat → (Nat → Option Int) → Option Int
  | 0, _ => none
  | k + 1, ρ => if ctruth ρ c = true then sem2 Φ ρ v else callSem (fun vs => LΦ Φ c v as k (envOf vs)) (as.map (sem2 Φ ρ))

/-- 燃料 `k` 回までに止まる条件(`Term` の自己呼び版) -/
def LDom (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (c : Cn) (v : E) (as : List E) :
    Nat → (Nat → Option Int) → Prop
  | 0, _ => False
  | k + 1, ρ => (ctruth ρ c = true → Term Φ Dom ρ v) ∧
      (ctruth ρ c = false → (∀ x ∈ as, Term Φ Dom ρ x) ∧
        ((∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) → LDom Φ Dom c v as k (envOf (as.map (sem2 Φ ρ)))))

theorem envOf_some (vs : List (Option Int)) : ∀ k, ∃ z, envOf vs k = some z := by
  intro k; unfold envOf
  cases h : vs[k]? with
  | none => exact ⟨0, rfl⟩
  | some v => cases v with
    | none => exact ⟨0, rfl⟩
    | some z => exact ⟨z, rfl⟩

theorem envOf_eq (vs : List (Option Int)) (hall : ∀ v ∈ vs, ∃ z, v = some z) (j : Nat) (hj : j < vs.length) :
    envOf vs j = vs[j] := by
  obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj)
  simp [envOf, List.getElem?_eq_getElem hj, hz]

theorem loop_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : E) (as : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a0 : Nat) (hG : ∀ k x, (loopCode nov tgt c v as a0)[k]? = some x → P[a0 + k]? = some x) :
    ∀ k (ρ : Nat → Option Int), (∀ j, InR (ρ j)) → (∀ j, ∃ z, ρ j = some z) → ∀ (s : St),
      LDom Φ Dom c v as k ρ → s.pc = a0 → (∀ j < as.length, s.m j = encode (ρ j)) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a0 + (loopCode nov tgt c v as a0).size ∧
        s'.r 0 = encode (LΦ Φ c v as k ρ) ∧ s'.stk = s.stk := by
  intro k
  induction k with
  | zero => intro ρ _ _ s hD; exact absurd hD (by simp [LDom])
  | succ k ih =>
      intro ρ hρ hvs s hD hs hm
      obtain ⟨V, hV⟩ : ∃ V, V = lpV nov tgt c v as.length a0 := ⟨_, rfl⟩
      obtain ⟨A, hA⟩ : ∃ A, A = argsCodeL nov as.length tgt (a0 + lpFo nov tgt c v as.length a0) 0 as := ⟨_, rfl⟩
      obtain ⟨St', hSt⟩ : ∃ St', St' = stTail nov as.length 0 as (a0 + lpFo nov tgt c v as.length a0 + A.size) a0 := ⟨_, rfl⟩
      have hCs : (compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).size = (compileC nov as.length 0 0 c).size :=
        compileC_size nov as.length c 0 _ 0
      have hFo : lpFo nov tgt c v as.length a0 = (compileC nov as.length 0 0 c).size + V.size + 1 := by
        rw [hV]; rfl
      have hlc : loopCode nov tgt c v as a0 =
          ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ V) ++
            #[I2.base (I.b ((A ++ St').size + 1))] ++ (A ++ St') := by
        simp only [loopCode, lpT, loopT, hV, hA, hSt]
      have hVs : V = compileS2 nov as.length tgt (a0 + (compileC nov as.length 0 0 c).size) 0 v := by rw [hV]; rfl
      rw [hlc] at hG
      have hG1 := place_left hG
      have hG2 := place_left hG1
      have hGC := place_left hG2
      have hGV : ∀ k x, V[k]? = some x → P[(a0 + ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base).size) + k]? = some x :=
        place_right hG2
      have hGJ := place_right hG1
      have hGT := place_right hG
      -- 条件
      obtain ⟨s1, hC, hct, hcf, hcm⟩ := compileC_ok nov ρ (fun o l r h => hnov1 o l r h ρ) hρ hvs as.length c 0 (lpFo nov tgt c v as.length a0)
        { s with pc := 0 } hc hcv rfl (by intro j hj; exact hm j hj) (by rw [hCs, hFo]; omega)
      have hCe := embed_at hC P a0 hs hGC
      have hCmm : ∀ j < as.length, s1.m j = s.m j := fun j hj => by simpa using hcm j (by omega)
      have hCstk := Steps.ls_eq hC
      by_cases hct' : ctruth ρ c = true
      · -- 条件が成り立つ: 値 `v`
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + (compileC nov as.length 0 0 c).size := by
          simp [hct hct', hCs]; omega
        have hcomp := compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs as.length tgt ar P hcall v hv.1 hv.2.1 hv.2.2
          (a0 + (compileC nov as.length 0 0 c).size) 0
        obtain ⟨s2, h2, p2, r2, _, k2⟩ := hcomp { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
          (by
            intro k x hk
            rw [← hVs] at hk
            have := hGV k x hk
            simpa [hCs, Nat.add_assoc] using this)
          ((hD.1 hct'))
        rw [← hVs] at p2
        have hJpos : s2.pc = a0 + ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ V).size := by
          rw [p2]; simp [hCs]; omega
        have g3 : Steps2 P s2 (step (I.b ((A ++ St').size + 1)) s2) :=
          Steps2.go' (I2.base (I.b ((A ++ St').size + 1))) _ hJpos (by simpa using hGJ 0 _ (by simp)) (Steps2.refl _)
        refine ⟨_, ((hCe.trans h2).trans g3), ?_, ?_, ?_⟩
        · rw [hlc]; simp [step, hJpos, hCs]; omega
        · simp [step, r2, LΦ, hct']
        · simp [step]; rw [k2]; simp [hCstk.2]
      · have hcf' : ctruth ρ c = false := by simpa using hct'
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + lpFo nov tgt c v as.length a0 := by
          simp [hcf hcf']; omega
        have hFo' : a0 + ((compileC nov as.length 0 (lpFo nov tgt c v as.length a0) c).map I2.base ++ V ++
            #[I2.base (I.b ((A ++ St').size + 1))]).size = a0 + lpFo nov tgt c v as.length a0 := by
          simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs]; omega
        have hGT' : ∀ k x, (A ++ St')[k]? = some x → P[(a0 + lpFo nov tgt c v as.length a0) + k]? = some x := by
          intro k x hk; have := hGT k x hk; rw [hFo'] at this; exact this
        have hGA := place_left hGT'
        have hGS := place_right hGT'
        have hGS' : ∀ k x, ((stI nov as.length 0 as).map I2.base ++ #[I2.bk (a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size - a0), I2.base (I.movz 0)])[k]? = some x →
            P[(a0 + lpFo nov tgt c v as.length a0 + A.size) + k]? = some x := by
          have := hGS; rw [hSt] at this; unfold stTail at this; exact this
        have hGI := place_left hGS'
        have hGB := place_right hGS'
        have hcompA : ∀ x ∈ as, ∀ a d, CompOk nov Φ Dom ρ as.length tgt P x a d := fun x hx =>
          compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs as.length tgt ar P hcall x (has x hx).1 (has x hx).2.1 (has x hx).2.2
        have hDt := hD.2 hcf'
        obtain ⟨s3, h3, p3, m3, n3, k3⟩ := args2L_ok nov Φ Dom ρ as.length tgt P as hcompA hDt.1
          (a0 + lpFo nov tgt c v as.length a0) 0 { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
          (by rw [← hA]; exact hGA)
        rw [← hA] at p3
        obtain ⟨s4, h4, k4, hall4, hnone4⟩ := stI_ok nov Φ hΦ hnov ρ hρ hvs as.length as (fun x hx => (has x hx).1) 0
          { s3 with pc := 0 } rfl (by intro j hj hn; exact m3 j hj hn)
        have h4e := embed_at h4 P (a0 + lpFo nov tgt c v as.length a0 + A.size) p3 hGI
        have hs3stk : s3.stk = s.stk := by rw [k3]; exact hCstk.2
        have hs4stk : s4.stk = s3.stk := k4
        by_cases hall : ∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z
        · obtain ⟨hp4, hm4⟩ := hall4 hall
          have hbk : ({ s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) } : St).pc =
              (a0 + lpFo nov tgt c v as.length a0 + A.size) + (stI nov as.length 0 as).size := by
            simp [hp4]; omega
          obtain ⟨s5, hs5⟩ : ∃ s5, s5 = step2 (I2.bk (a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size - a0))
              { s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) } := ⟨_, rfl⟩
          have g5 : Steps2 P { s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) } s5 := by
            rw [hs5]
            exact Steps2.go' _ _ hbk (by simpa using hGB 0 (I2.bk (a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size - a0)) (by simp)) (Steps2.refl _)
          have hvsIn : ∀ v' ∈ as.map (sem2 Φ ρ), InR v' := by
            intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
            exact sem2_inR Φ hΦ ρ hρ x (has x hx).1
          have hvsAll : ∀ v' ∈ as.map (sem2 Φ ρ), ∃ z, v' = some z := by
            intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
            exact hall x hx
          obtain ⟨s6, h6, p6, r6, k6⟩ := ih (envOf (as.map (sem2 Φ ρ))) (envOf_inR_gen _ hvsIn) (envOf_some _) s5
            ((hDt.2 hall))
            (by
              rw [hs5]; simp [step2]
              have : a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size -
                  (a0 + lpFo nov tgt c v as.length a0 + A.size + (stI nov as.length 0 as).size - a0) = a0 := by
                omega
              rw [hp4]; omega)
            (by
              intro j hj
              have hjl : j < (as.map (sem2 Φ ρ)).length := by simpa using hj
              rw [envOf_eq _ hvsAll j hjl]
              rw [hs5]; simp [step2]
              simpa [List.getElem_map] using hm4 j hj)
          have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
          refine ⟨s6, ((hCe.trans h3).trans (h4e.trans (g5.trans h6))), ?_, ?_, ?_⟩
          · exact p6
          · rw [r6]; simp [LΦ, hcf', callSem, hvall]
          · rw [k6, hs5]; simp [step2, hs3stk, hs4stk]
        · have hex : ∃ x ∈ as, sem2 Φ ρ x = none := Classical.byContradiction (fun hn => hall (fun x hx => by
            cases h : sem2 Φ ρ x with
            | none => exact absurd ⟨x, hx, h⟩ hn
            | some z => exact ⟨z, rfl⟩))
          have hp4 := hnone4 hex
          have hmz : ({ s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) } : St).pc =
              (a0 + lpFo nov tgt c v as.length a0 + A.size) + (stI nov as.length 0 as).size + 1 := by
            simp [hp4]; omega
          have hb1 : (a0 + lpFo nov tgt c v as.length a0 + A.size) + (stI nov as.length 0 as).size + 1 =
              (a0 + lpFo nov tgt c v as.length a0 + A.size) + ((stI nov as.length 0 as).map I2.base).size + 1 := by simp
          have g5 : Steps2 P { s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) }
              (step (I.movz 0) { s4 with pc := s4.pc + (a0 + lpFo nov tgt c v as.length a0 + A.size) }) :=
            Steps2.go' (I2.base (I.movz 0)) _ hmz (by
              have := hGB 1 (I2.base (I.movz 0)) (by simp)
              simpa [hb1, Nat.add_assoc] using this) (Steps2.refl _)
          have hnall : ¬ (as.map (sem2 Φ ρ)).all Option.isSome = true := fun h => hall ((all_some_iff2 Φ ρ as).1 h)
          refine ⟨_, ((hCe.trans h3).trans (h4e.trans g5)), ?_, ?_, ?_⟩
          · rw [hlc]; simp [step, hp4, hSt, stTail_size, hCs]; omega
          · simp [step, St.set, LΦ, hcf', callSem, hnall, encode]
          · simp [step, St.set, hs4stk, hs3stk]


/-- 自分への末尾呼びを持つ関数(`fcodeG` の本体が `loopCode`)の契約: 呼び先の表 `Φ`(他の関数)の契約 `hcall` の下で、
燃料 `k` 回までに止まる(`LDom`)なら、`ret` で `lr` へ戻り `x0` に `LΦ`(反復の意味)、呼ぶ側の枠・`lr`・フレームは元のまま -/
theorem selftail_fn_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : E) (as : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a : Nat)
    (hP : ∀ k x, (fcodeG as.length (loopCode nov tgt c v as (a + 1 + as.length)))[k]? = some x → P[a + k]? = some x) :
    ∀ k (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      LDom Φ Dom c v as k (envOf vs) →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (LΦ Φ c v as k (envOf vs)) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k vs s hs hlen hall hin hreg hD
  refine fcodeG_ok_at as.length _ P a hP (envOf vs) (LΦ Φ c v as k (envOf vs)) ?_ s hs ?_
  · intro s' hs' hm hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := loop_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall c v as hc hcv hv has (a + 1 + as.length) hGB
      k (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) s' hD hs' hm
    exact ⟨u, hu, pu, ru, ku⟩
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'


/-! ### 作業領域を取る関数(`pre_alloca`) -/

/-- `sign_asm.py` の `pre_alloca` の関数: 外から呼ばれる入口 `enter; str..; alloca; b E` の後ろに、再帰から入る
`.rec` の入口 `enter; str..` があり、両方が本体 `B`(入口 `E`)に合流する。`a` は関数の先頭の絶対位置。
作業領域の中身(器)は Int だけのこの模型の外なので、`alloca` は見える状態を変えない。 -/
def recEntry (n : Nat) : Array I2 := #[I2.enter] ++ (pstore n).map I2.base

def fcodeA (a n : Nat) (B : Array I2) : Array I2 :=
  fcodeG n (#[I2.alloca, I2.jmp (a + 2 * n + 4)] ++ recEntry n ++ B)

theorem recEntry_size (n : Nat) : (recEntry n).size = 1 + n := by
  simp [recEntry, pstore_size] <;> omega

/-- 外から入る: 作業領域を取って本体 `B`(位置 `a + 2n + 4`)へ。`fcodeG_ok_at` と同じ契約 -/
theorem fcodeA_ok_at (n : Nat) (B : Array I2) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcodeA a n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int)
    (hbody : ∀ s : St, s.pc = a + 2 * n + 4 → (∀ k < n, s.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 2 * n + 4 + k]? = some x) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + 2 * n + 4 + B.size ∧ s'.r 0 = encode res ∧ s'.stk = s.stk)
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (R k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  refine fcodeG_ok_at n (#[I2.alloca, I2.jmp (a + 2 * n + 4)] ++ recEntry n ++ B) P a hG R res ?_ s hs hr
  intro t ht hm hGB
  have hsz := recEntry_size n
  have h0 : (#[I2.alloca, I2.jmp (a + 2 * n + 4)] ++ recEntry n ++ B)[0]? = some I2.alloca := by
    simp [Array.getElem?_append]
  have h1 : (#[I2.alloca, I2.jmp (a + 2 * n + 4)] ++ recEntry n ++ B)[1]? = some (I2.jmp (a + 2 * n + 4)) := by
    simp [Array.getElem?_append]
  have g1 : Steps2 P t (step2 I2.alloca t) :=
    Steps2.go' I2.alloca (a + 1 + n) (by simpa using ht) (by simpa [ht] using hGB 0 _ h0) (Steps2.refl _)
  have p1 : (step2 I2.alloca t).pc = a + 1 + n + 1 := by simp [step2, ht]
  have g2 : Steps2 P (step2 I2.alloca t) (step2 (I2.jmp (a + 2 * n + 4)) (step2 I2.alloca t)) :=
    Steps2.go' _ (a + 1 + n + 1) p1 (by simpa [p1, Nat.add_assoc] using hGB 1 _ h1) (Steps2.refl _)
  obtain ⟨u, hu, pu, ru, ku⟩ := hbody (step2 (I2.jmp (a + 2 * n + 4)) (step2 I2.alloca t)) (by simp [step2]) (by
      intro k hk; simpa [step2] using hm k hk)
    (fun k x hk => by
      have hlt : k < B.size := by
        cases Nat.lt_or_ge k B.size with
        | inl h => exact h
        | inr h => simp [Array.getElem?_eq_none h] at hk
      have := hGB (2 + (1 + n) + k) x (by
        have e3 : 2 + (1 + n) + k - 2 - (1 + n) = k := by omega
        simp [Array.getElem?_append, hsz]
        split
        · exfalso; omega
        · split
          · exfalso; omega
          · rw [e3]; exact hk)
      have e : a + 1 + n + (2 + (1 + n) + k) = a + 2 * n + 4 + k := by omega
      rw [e] at this; exact this)
  refine ⟨u, g1.trans (g2.trans hu), ?_, ru, ?_⟩
  all_goals first | (simp [Array.size_append, hsz] at pu ⊢; omega) | (simp [step2] at ku ⊢; exact ku)

/-- `.rec` から入る: 関数全体の `fcodeG n B`(位置 `a + n + 3`、本体は `a + 2n + 4`)と同じ契約 -/
theorem fcodeA_rec_ok (n : Nat) (B : Array I2) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcodeA a n B)[k]? = some x → P[a + k]? = some x)
    (R : Nat → Option Int) (res : Option Int)
    (hbody : ∀ s : St, s.pc = a + 2 * n + 4 → (∀ k < n, s.m k = encode (R k)) →
      (∀ k x, B[k]? = some x → P[a + 2 * n + 4 + k]? = some x) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a + 2 * n + 4 + B.size ∧ s'.r 0 = encode res ∧ s'.stk = s.stk)
    (s : St) (hs : s.pc = a + n + 3) (hr : ∀ k < n, s.r k = encode (R k)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode res ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  refine fcodeG_ok_at n B P (a + n + 3) ?_ R res ?_ s hs hr
  · intro k x hk
    have hsz := recEntry_size n
    have heq : fcodeA a n B = (recEntry n ++ #[I2.alloca, I2.jmp (a + 2 * n + 4)]) ++ fcodeG n B := by
      simp [fcodeA, fcodeG, recEntry, Array.append_assoc]
    have hix : (fcodeA a n B)[(n + 3) + k]? = (fcodeG n B)[k]? := by
      rw [heq]; simp [Array.getElem?_append, hsz]
      have e1 : ¬ (n + 3 + k < 1 + n) := by omega
      have e2 : ¬ (n + 3 + k - (1 + n) < 2) := by omega
      have e3 : n + 3 + k - (1 + n) - 2 = k := by omega
      rw [if_neg e1, if_neg e2, e3]
    have := hG ((n + 3) + k) x (by rw [hix]; exact hk)
    have e : a + ((n + 3) + k) = a + n + 3 + k := by omega
    rw [e] at this; exact this
  · intro t ht hm hGB
    have e : a + n + 3 + 1 + n = a + 2 * n + 4 := by omega
    rw [e] at ht hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := hbody t ht hm hGB
    exact ⟨u, hu, by omega, ru, ku⟩

/-- 作業領域を取る(`pre_alloca`)自分への末尾呼びの関数: 外から呼ばれる入口(先頭 `a`)の契約。`selftail_fn_ok` と同じ -/
theorem selftailA_fn_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : E) (as : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a : Nat)
    (hP : ∀ k x, (fcodeA a as.length (loopCode nov tgt c v as (a + 2 * as.length + 4)))[k]? = some x → P[a + k]? = some x) :
    ∀ k (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      LDom Φ Dom c v as k (envOf vs) →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (LΦ Φ c v as k (envOf vs)) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k vs s hs hlen hall hin hreg hD
  refine fcodeA_ok_at as.length _ P a hP (envOf vs) (LΦ Φ c v as k (envOf vs)) ?_ s hs ?_
  · intro s' hs' hm hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := loop_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall c v as hc hcv hv has (a + 2 * as.length + 4) hGB
      k (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) s' hD hs' hm
    exact ⟨u, hu, pu, ru, ku⟩
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'

/-- 同じ関数の `.rec` の入口(位置 `a + n + 3`。自分から呼ぶ再帰が入る。作業領域は呼ぶ側のものを使う)も同じ契約 -/
theorem selftailA_rec_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (c : Cn) (v : E) (as : List E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a : Nat)
    (hP : ∀ k x, (fcodeA a as.length (loopCode nov tgt c v as (a + 2 * as.length + 4)))[k]? = some x → P[a + k]? = some x) :
    ∀ k (vs : List (Option Int)) (s : St), s.pc = a + as.length + 3 → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      LDom Φ Dom c v as k (envOf vs) →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (LΦ Φ c v as k (envOf vs)) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k vs s hs hlen hall hin hreg hD
  refine fcodeA_rec_ok as.length _ P a hP (envOf vs) (LΦ Φ c v as k (envOf vs)) ?_ s hs ?_
  · intro s' hs' hm hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := loop_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall c v as hc hcv hv has (a + 2 * as.length + 4) hGB
      k (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) s' hD hs' hm
    exact ⟨u, hu, pu, ru, ku⟩
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'


/-! ### 印 fall の行(値が `!_` なら次の行へ落ちる)

コンパイラが `(c & v) | 残り` を枝に直した内部の形(と `--branch-fall`)だけがこの読みを取る。ソースに書いた枝は `Rows`(下の `rowsSem`)で、
値が `!_` でも答え(設計者の決め 2026-12-31)。それより前は `--strict` の枝がこの読みだったので、名前に `strict` が残っている。 -/

/-- `--strict` の行の値の後ろ: `x13 := niche; cmp x0, x13; b.eq 次の行`(`b end` の 1 つ先まで飛ぶので `2`) -/
def strictChk : Array I := #[I.movz 13, I.cmpR 0 13, I.bc Cond.eq 2]

theorem strictChk_ok (P : Array I2) (b : Nat)
    (hP : ∀ k x, (strictChk.map I2.base)[k]? = some x → P[b + k]? = some x) (s : St) (hs : s.pc = b) :
    ∃ s', Steps2 P s s' ∧ s'.stk = s.stk ∧ s'.r 0 = s.r 0 ∧ s'.m = s.m ∧ s'.lr = s.lr ∧
      (s.r 0 = NICHE → s'.pc = b + 4) ∧ (s.r 0 ≠ NICHE → s'.pc = b + 3) := by
  obtain ⟨t1, h1, p1, r13, rr, m1⟩ := L_movz13 strictChk (by simp [strictChk]) (by simp [strictChk]) { s with pc := 0 } rfl
  obtain ⟨t2, h2, m2, r2, hn, hne⟩ := L_guard strictChk 1 0 2 (by simp [strictChk]) (by simp [strictChk]) (by simp [strictChk])
    t1 p1 (t1.r 0) rfl r13
  have hst := Steps.trans h1 h2
  have hls := Steps.ls_eq hst
  have he := embed_at hst P b hs hP
  refine ⟨_, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hls.2
  · simp [r2, rr 0 (by omega)]
  · simp [m2, m1]
  · simpa using hls.1
  · intro h
    have := hn (by rw [rr 0 (by omega)] at *; simpa using h)
    simp [this]; omega
  · intro h
    have := hne (by rw [rr 0 (by omega)] at *; simpa using h)
    simp [this]; omega


/-- `--strict` の 1 行: 条件(外れたら次の行の頭へ)+ 値 + 値が `!_` なら次の行へ + `b 終わり` -/
def rowSt (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n endA : Nat) (c : Cn) (v : E) (a0 : Nat) : Array I2 :=
  (compileC nov n 0 ((compileC nov n 0 0 c).size + (compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v).size + 4) c).map I2.base
    ++ compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v ++ strictChk.map I2.base
    ++ #[I2.base (I.b (endA - (a0 + (compileC nov n 0 0 c).size + (compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v).size + 3)))]

def rowsBlockSt (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n endA : Nat) : List (Cn × E) → Nat → Array I2
  | [], _ => #[]
  | (c, v) :: rs, a0 =>
      rowSt nov tgt n endA c v a0 ++
        rowsBlockSt nov tgt n endA rs (a0 + (compileC nov n 0 0 c).size + (compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v).size + 4)

theorem rowsBlockSt_size (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n endA endA' : Nat) :
    ∀ (rs : List (Cn × E)) a0, (rowsBlockSt nov tgt n endA rs a0).size = (rowsBlockSt nov tgt n endA' rs a0).size := by
  intro rs
  induction rs with
  | nil => intro a0; rfl
  | cons p rs ih =>
      intro a0
      obtain ⟨c, v⟩ := p
      simp only [rowsBlockSt, rowSt, Array.size_append, Array.size_map, Array.size_singleton, ih]

/-- 最初に「条件が成り立ち、かつ値が `!_` でない」行(`--strict` の読み: 値が `!_` の行は次の行へ落ちる) -/
def rowHitS (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) : List (Cn × E) → Option E
  | [] => none
  | (c, v) :: rs => if ctruth ρ c = true ∧ sem2 Φ ρ v ≠ none then some v else rowHitS Φ ρ rs

/-- 実際に評価する行(最初に当たる行まで)の値の項の仮定 -/
def TermRows (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (ρ : Nat → Option Int) :
    List (Cn × E) → Prop
  | [] => True
  | (c, v) :: rs => (ctruth ρ c = true → Term Φ Dom ρ v ∧ (sem2 Φ ρ v = none → TermRows Φ Dom ρ rs)) ∧
      (ctruth ρ c = false → TermRows Φ Dom ρ rs)

theorem rowsS_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (n endA : Nat) (ρ : Nat → Option Int) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z) :
    ∀ (rs : List (Cn × E)), (∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ n ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ n) →
    ∀ a0, a0 + (rowsBlockSt nov tgt n 0 rs a0).size ≤ endA → ∀ s : St, s.pc = a0 → (∀ j < n, s.m j = encode (ρ j)) →
    (∀ k x, (rowsBlockSt nov tgt n endA rs a0)[k]? = some x → P[a0 + k]? = some x) →
    TermRows Φ Dom ρ rs →
    ∃ s', Steps2 P s s' ∧ s'.stk = s.stk ∧
      (∀ v, rowHitS Φ ρ rs = some v → s'.pc = endA ∧ s'.r 0 = encode (sem2 Φ ρ v)) ∧
      (rowHitS Φ ρ rs = none → s'.pc = a0 + (rowsBlockSt nov tgt n endA rs a0).size ∧ ∀ j < n, s'.m j = s.m j) := by
  intro rs
  induction rs with
  | nil =>
      intro _ a0 _ s hs _ _ _
      exact ⟨s, Steps2.refl _, rfl, by simp [rowHitS], by simp [rowHitS, rowsBlockSt, hs]⟩
  | cons p rs ih =>
      obtain ⟨c, v⟩ := p
      intro hrs a0 hend s hs hm hG hT
      obtain ⟨hc, hcv, hv1, hv2, hv3⟩ := hrs (c, v) (by simp)
      have hrs' : ∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ n ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ n :=
        fun p hp => hrs p (by simp [hp])
      obtain ⟨V, hV⟩ : ∃ V, V = compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v := ⟨_, rfl⟩
      obtain ⟨C0, hC0⟩ : ∃ C0, C0 = (compileC nov n 0 0 c).size := ⟨_, rfl⟩
      have hCs : (compileC nov n 0 (C0 + V.size + 4) c).size = C0 := by
        rw [hC0]; exact compileC_size nov n c 0 _ 0
      have hrow : ∀ e, rowsBlockSt nov tgt n e ((c, v) :: rs) a0 =
          ((((compileC nov n 0 (C0 + V.size + 4) c).map I2.base ++ V) ++ strictChk.map I2.base) ++
            #[I2.base (I.b (e - (a0 + C0 + V.size + 3)))]) ++
            rowsBlockSt nov tgt n e rs (a0 + C0 + V.size + 4) := by
        intro e; subst hV; subst hC0; rfl
      have hchk : (strictChk.map I2.base).size = 3 := by simp [strictChk]
      have hsz : (rowsBlockSt nov tgt n 0 ((c, v) :: rs) a0).size =
          C0 + V.size + 4 + (rowsBlockSt nov tgt n 0 rs (a0 + C0 + V.size + 4)).size := by
        rw [hrow]; simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs, hchk] <;> omega
      have hVs : V = compileS2 nov n tgt (a0 + C0) 0 v := by rw [hV, hC0]
      rw [hrow] at hG
      have hG1 := place_left hG
      have hG2 := place_left hG1
      have hG3 := place_left hG2
      have hGC := place_left hG3
      have hGV := place_right hG3
      have hGK := place_right hG2
      have hGJ := place_right hG1
      have hGR := place_right hG
      have hMs : ((compileC nov n 0 (C0 + V.size + 4) c).map I2.base).size = C0 := by simp [hCs]
      obtain ⟨s1, hC, hct, hcf, hcm⟩ := compileC_ok nov ρ (fun o l r h => hnov1 o l r h ρ) hρ hvs n c 0 (C0 + V.size + 4)
        { s with pc := 0 } hc hcv rfl (fun j hj => hm j hj) (by rw [hCs]; omega)
      have hCe := embed_at hC P a0 hs hGC
      have hCmm : ∀ j < n, s1.m j = s.m j := fun j hj => by simpa using hcm j (by omega)
      have hCstk := Steps.ls_eq hC
      have hFo' : a0 + (((compileC nov n 0 (C0 + V.size + 4) c).map I2.base ++ V ++ strictChk.map I2.base) ++
            #[I2.base (I.b (endA - (a0 + C0 + V.size + 3)))]).size = a0 + C0 + V.size + 4 := by
        simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs, hchk] <;> omega
      have hGR' : ∀ k x, (rowsBlockSt nov tgt n endA rs (a0 + C0 + V.size + 4))[k]? = some x →
          P[(a0 + C0 + V.size + 4) + k]? = some x := by
        intro k x hk; have := hGR k x hk; rw [hFo'] at this; exact this
      by_cases hct' : ctruth ρ c = true
      · obtain ⟨hTv, hTrest⟩ := (hT.1 hct')
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + C0 := by
          simp [hct hct', hCs]; omega
        have hcomp := compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs n tgt ar P hcall v hv1 hv2 hv3 (a0 + C0) 0
        obtain ⟨s2, h2, p2, r2, m2, k2⟩ := hcomp { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
          (by
            intro k x hk
            rw [← hVs] at hk
            have := hGV k x hk
            simpa [hMs] using this)
          hTv
        rw [← hVs] at p2
        have hKpos : s2.pc = a0 + ((compileC nov n 0 (C0 + V.size + 4) c).map I2.base ++ V).size := by
          rw [p2]; simp [hCs]; omega
        obtain ⟨s3, h3, k3, r3, m3, l3, hn3, hne3⟩ := strictChk_ok P s2.pc (by
            intro k x hk; have := hGK k x hk; simpa [hKpos] using this) s2 rfl
        have hqpc : s2.pc = a0 + C0 + V.size := by rw [p2]
        have hinr : InR (sem2 Φ ρ v) := sem2_inR Φ hΦ ρ hρ v hv1
        by_cases hnone : sem2 Φ ρ v = none
        · have hx : s2.r 0 = NICHE := by rw [r2, hnone]; rfl
          have hpc3 : s3.pc = a0 + C0 + V.size + 4 := by rw [hn3 hx, hqpc]
          have hrhs : rowHitS Φ ρ ((c, v) :: rs) = rowHitS Φ ρ rs := by simp [rowHitS, hct', hnone]
          obtain ⟨s', hs', kst, hhit, hmiss⟩ := ih hrs' (a0 + C0 + V.size + 4) (by omega) s3 hpc3
            (by
              intro j hj
              rw [show s3.m j = s2.m j by rw [m3]]
              rw [m2 j (by omega)]; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
            hGR' (hTrest hnone)
          refine ⟨s', ((hCe.trans h2).trans (h3.trans hs')), ?_, ?_, ?_⟩
          · rw [kst, k3, k2]; simp [hCstk.2]
          · intro v' hv'; rw [hrhs] at hv'; exact hhit v' hv'
          · intro hn
            rw [hrhs] at hn
            obtain ⟨hp, hm'⟩ := hmiss hn
            refine ⟨?_, ?_⟩
            · rw [hp]
              have h1 := rowsBlockSt_size nov tgt n endA 0 ((c, v) :: rs) a0
              have h2 := rowsBlockSt_size nov tgt n endA 0 rs (a0 + C0 + V.size + 4)
              omega
            · intro j hj; rw [hm' j hj, m3, m2 j (by omega)]; show s1.m j = _; exact hCmm j hj
        · have hx : s2.r 0 ≠ NICHE := by
            rw [r2]
            cases hh : sem2 Φ ρ v with
            | none => exact absurd hh hnone
            | some z => exact encode_ne_niche z (by rw [← hh]; exact hinr)
          have hpc3 : s3.pc = a0 + C0 + V.size + 3 := by rw [hne3 hx, hqpc]
          have g4 : Steps2 P s3 (step (I.b (endA - (a0 + C0 + V.size + 3))) s3) :=
            Steps2.go' (I2.base (I.b (endA - (a0 + C0 + V.size + 3)))) (a0 + C0 + V.size + 3) hpc3 (by
              have := hGJ 0 (I2.base (I.b (endA - (a0 + C0 + V.size + 3)))) (by simp)
              have e : a0 + ((compileC nov n 0 (C0 + V.size + 4) c).map I2.base ++ V ++ strictChk.map I2.base).size + 0 =
                  a0 + C0 + V.size + 3 := by
                simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs, hchk]; omega
              rw [e] at this; exact this) (Steps2.refl _)
          have hrhs : rowHitS Φ ρ ((c, v) :: rs) = some v := by simp [rowHitS, hct', hnone]
          refine ⟨_, ((hCe.trans h2).trans (h3.trans g4)), ?_, ?_, fun h => by rw [hrhs] at h; cases h⟩
          · simp [step, k3, k2, hCstk.2]
          · intro v' hv'
            rw [hrhs] at hv'; cases hv'
            refine ⟨?_, ?_⟩
            · simp [step, hpc3]; omega
            · simp [step, r3, r2]
      · have hcf' : ctruth ρ c = false := by simpa using hct'
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + C0 + V.size + 4 := by
          simp [hcf hcf']; omega
        have hrhs : rowHitS Φ ρ ((c, v) :: rs) = rowHitS Φ ρ rs := by simp [rowHitS, hct']
        obtain ⟨s', hs', kst, hhit, hmiss⟩ := ih hrs' (a0 + C0 + V.size + 4) (by omega)
          { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj) hGR' (hT.2 hcf')
        refine ⟨s', (hCe.trans hs'), ?_, ?_, ?_⟩
        · rw [kst]; simp [hCstk.2]
        · intro v' hv'; rw [hrhs] at hv'; exact hhit v' hv'
        · intro hn
          rw [hrhs] at hn
          obtain ⟨hp, hm'⟩ := hmiss hn
          refine ⟨?_, ?_⟩
          · rw [hp]
            have h1 := rowsBlockSt_size nov tgt n endA 0 ((c, v) :: rs) a0
            have h2 := rowsBlockSt_size nov tgt n endA 0 rs (a0 + C0 + V.size + 4)
            omega
          · intro j hj; rw [hm' j hj]; exact hCmm j hj


/-- `--strict` の行の並び + 既定の行(値 `dv`)を持つ関数の本体 -/
def strictCode (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n : Nat) (rs : List (Cn × E)) (dv : E) (a0 : Nat) : Array I2 :=
  rowsBlockSt nov tgt n (a0 + (rowsBlockSt nov tgt n 0 rs a0).size + (compileS2 nov n tgt (a0 + (rowsBlockSt nov tgt n 0 rs a0).size) 0 dv).size) rs a0 ++
    compileS2 nov n tgt (a0 + (rowsBlockSt nov tgt n 0 rs a0).size) 0 dv

/-- 意味: 最初に「条件が成り立ち、値が `!_` でない」行の値、無ければ既定の行の値 -/
def LS (Φ : Nat → List (Option Int) → Option Int) (rs : List (Cn × E)) (dv : E) (ρ : Nat → Option Int) : Option Int :=
  match rowHitS Φ ρ rs with
  | some v => sem2 Φ ρ v
  | none => sem2 Φ ρ dv

theorem strictBody_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (n : Nat) (rs : List (Cn × E)) (dv : E)
    (hrs : ∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ n ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ n)
    (hd : dv.lits2 ∧ dv.arOk ar ∧ dv.maxVar ≤ n) (a0 : Nat)
    (hG : ∀ k x, (strictCode nov tgt n rs dv a0)[k]? = some x → P[a0 + k]? = some x)
    (ρ : Nat → Option Int) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z)
    (hT : TermRows Φ Dom ρ rs) (hTd : Term Φ Dom ρ dv) (s : St) (hs : s.pc = a0) (hm : ∀ j < n, s.m j = encode (ρ j)) :
    ∃ s', Steps2 P s s' ∧ s'.pc = a0 + (strictCode nov tgt n rs dv a0).size ∧ s'.r 0 = encode (LS Φ rs dv ρ) ∧ s'.stk = s.stk := by
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = (rowsBlockSt nov tgt n 0 rs a0).size := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = compileS2 nov n tgt (a0 + R0) 0 dv := ⟨_, rfl⟩
  have hcode : strictCode nov tgt n rs dv a0 = rowsBlockSt nov tgt n (a0 + R0 + D.size) rs a0 ++ D := by
    subst hR0; subst hD; rfl
  have hRs : (rowsBlockSt nov tgt n (a0 + R0 + D.size) rs a0).size = R0 := by
    rw [hR0]; exact rowsBlockSt_size nov tgt n _ 0 rs a0
  rw [hcode] at hG
  have hGR := place_left hG
  have hGD := place_right hG
  obtain ⟨s1, h1, k1, hhit, hmiss⟩ := rowsS_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall n (a0 + R0 + D.size) ρ hρ hvs rs hrs a0
    (by rw [← hR0]; omega) s hs hm hGR hT
  have hsz : (strictCode nov tgt n rs dv a0).size = R0 + D.size := by
    rw [hcode]; simp only [Array.size_append, hRs]
  rw [hsz]
  cases hh : rowHitS Φ ρ rs with
  | some v =>
      obtain ⟨hp, hr⟩ := hhit v hh
      refine ⟨s1, h1, by rw [hp]; omega, ?_, k1⟩
      rw [hr]; simp [LS, hh]
  | none =>
      obtain ⟨hp, hm1⟩ := hmiss hh
      rw [hRs] at hp
      have hcomp := compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs n tgt ar P hcall dv hd.1 hd.2.1 hd.2.2 (a0 + R0) 0
      obtain ⟨s2, h2, p2, r2, _, k2⟩ := hcomp s1 (by rw [hp]) (fun j hj => by rw [hm1 j hj]; exact hm j hj)
        (by
          intro k x hk
          rw [← hD] at hk
          have := hGD k x hk
          simpa [hRs] using this) hTd
      refine ⟨s2, h1.trans h2, ?_, ?_, ?_⟩
      · rw [p2, ← hD]; omega
      · rw [r2]; simp [LS, hh]
      · rw [k2, k1]


/-- `--strict` の行を持つ関数の契約(`fcodeG` に接続): 止まる条件 `StDom` の下で `lr` に戻り `x0` に `LS` -/
def StDom (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (rs : List (Cn × E)) (dv : E)
    (ρ : Nat → Option Int) : Prop := TermRows Φ Dom ρ rs ∧ Term Φ Dom ρ dv

theorem strict_fn_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (n : Nat) (rs : List (Cn × E)) (dv : E)
    (hrs : ∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ n ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ n)
    (hd : dv.lits2 ∧ dv.arOk ar ∧ dv.maxVar ≤ n) (a : Nat)
    (hP : ∀ k x, (fcodeG n (strictCode nov tgt n rs dv (a + 1 + n)))[k]? = some x → P[a + k]? = some x) :
    ∀ (vs : List (Option Int)) (s : St), s.pc = a → vs.length = n → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      StDom Φ Dom rs dv (envOf vs) →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (LS Φ rs dv (envOf vs)) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro vs s hs hlen hall hin hreg hD
  refine fcodeG_ok_at n _ P a hP (envOf vs) (LS Φ rs dv (envOf vs)) ?_ s hs ?_
  · intro s' hs' hm hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := strictBody_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall n rs dv hrs hd (a + 1 + n) hGB
      (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) hD.1 hD.2 s' hs' hm
    exact ⟨u, hu, pu, ru, ku⟩
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'

/-! ### 複数行の条件 + 自分への末尾呼び -/

/-- 行の並び `c₁ : v₁, c₂ : v₂, …` で最初に成り立つ行の値(無ければ `none` = 次へ落ちる) -/
def rowHit (ρ : Nat → Option Int) : List (Cn × E) → Option E
  | [] => none
  | (c, v) :: rs => if ctruth ρ c = true then some v else rowHit ρ rs

/-- 条件つきの値の行(成り立てば値を出して絶対位置 `endA` へ `b`、外れれば次の行の頭へ) -/
def rowsBlock (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n endA : Nat) : List (Cn × E) → Nat → Array I2
  | [], _ => #[]
  | (c, v) :: rs, a0 =>
      (compileC nov n 0 ((compileC nov n 0 0 c).size + (compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v).size + 1) c).map I2.base
        ++ compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v
        ++ #[I2.base (I.b (endA - (a0 + (compileC nov n 0 0 c).size + (compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v).size)))]
        ++ rowsBlock nov tgt n endA rs (a0 + (compileC nov n 0 0 c).size + (compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v).size + 1)

theorem rowsBlock_size (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n endA endA' : Nat) :
    ∀ (rs : List (Cn × E)) a0, (rowsBlock nov tgt n endA rs a0).size = (rowsBlock nov tgt n endA' rs a0).size := by
  intro rs
  induction rs with
  | nil => intro a0; rfl
  | cons p rs ih =>
      intro a0
      obtain ⟨c, v⟩ := p
      simp only [rowsBlock, Array.size_append, Array.size_map, Array.size_singleton, ih]

theorem rows_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (n endA : Nat) (ρ : Nat → Option Int) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z) :
    ∀ (rs : List (Cn × E)), (∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ n ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ n) →
    ∀ a0, a0 + (rowsBlock nov tgt n 0 rs a0).size ≤ endA → ∀ s : St, s.pc = a0 → (∀ j < n, s.m j = encode (ρ j)) →
    (∀ k x, (rowsBlock nov tgt n endA rs a0)[k]? = some x → P[a0 + k]? = some x) →
    (∀ v, rowHit ρ rs = some v → Term Φ Dom ρ v) →
    ∃ s', Steps2 P s s' ∧ s'.stk = s.stk ∧
      (∀ v, rowHit ρ rs = some v → s'.pc = endA ∧ s'.r 0 = encode (sem2 Φ ρ v)) ∧
      (rowHit ρ rs = none → s'.pc = a0 + (rowsBlock nov tgt n endA rs a0).size ∧ ∀ j < n, s'.m j = s.m j) := by
  intro rs
  induction rs with
  | nil =>
      intro _ a0 _ s hs _ _ _
      exact ⟨s, Steps2.refl _, rfl, by simp [rowHit], by simp [rowHit, rowsBlock, hs]⟩
  | cons p rs ih =>
      obtain ⟨c, v⟩ := p
      intro hrs a0 hend s hs hm hG hT
      obtain ⟨hc, hcv, hv1, hv2, hv3⟩ := hrs (c, v) (by simp)
      have hrs' : ∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ n ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ n :=
        fun p hp => hrs p (by simp [hp])
      obtain ⟨V, hV⟩ : ∃ V, V = compileS2 nov n tgt (a0 + (compileC nov n 0 0 c).size) 0 v := ⟨_, rfl⟩
      obtain ⟨C0, hC0⟩ : ∃ C0, C0 = (compileC nov n 0 0 c).size := ⟨_, rfl⟩
      have hCs : (compileC nov n 0 (C0 + V.size + 1) c).size = C0 := by
        rw [hC0]; exact compileC_size nov n c 0 _ 0
      have hrow : ∀ e, rowsBlock nov tgt n e ((c, v) :: rs) a0 =
          ((compileC nov n 0 (C0 + V.size + 1) c).map I2.base ++ V) ++ #[I2.base (I.b (e - (a0 + C0 + V.size)))] ++
            rowsBlock nov tgt n e rs (a0 + C0 + V.size + 1) := by
        intro e; subst hV; subst hC0; rfl
      have hsz : (rowsBlock nov tgt n 0 ((c, v) :: rs) a0).size =
          C0 + V.size + 1 + (rowsBlock nov tgt n 0 rs (a0 + C0 + V.size + 1)).size := by
        rw [hrow]; simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs]
      have hVs : V = compileS2 nov n tgt (a0 + C0) 0 v := by rw [hV, hC0]
      rw [hrow] at hG
      have hG1 := place_left hG
      have hG2 := place_left hG1
      have hGC := place_left hG2
      have hGV := place_right hG2
      have hGJ := place_right hG1
      have hGR := place_right hG
      have hMs : ((compileC nov n 0 (C0 + V.size + 1) c).map I2.base).size = C0 := by simp [hCs]
      obtain ⟨s1, hC, hct, hcf, hcm⟩ := compileC_ok nov ρ (fun o l r h => hnov1 o l r h ρ) hρ hvs n c 0 (C0 + V.size + 1)
        { s with pc := 0 } hc hcv rfl (fun j hj => hm j hj) (by rw [hCs]; omega)
      have hCe := embed_at hC P a0 hs hGC
      have hCmm : ∀ j < n, s1.m j = s.m j := fun j hj => by simpa using hcm j (by omega)
      have hCstk := Steps.ls_eq hC
      by_cases hct' : ctruth ρ c = true
      · have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + C0 := by
          simp [hct hct', hCs]; omega
        have hcomp := compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs n tgt ar P hcall v hv1 hv2 hv3 (a0 + C0) 0
        obtain ⟨s2, h2, p2, r2, _, k2⟩ := hcomp { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj)
          (by
            intro k x hk
            rw [← hVs] at hk
            have := hGV k x hk
            simpa [hMs] using this)
          (hT v (by simp [rowHit, hct']))
        rw [← hVs] at p2
        have hJpos : s2.pc = a0 + ((compileC nov n 0 (C0 + V.size + 1) c).map I2.base ++ V).size := by
          rw [p2]; simp [hCs]; omega
        have g3 : Steps2 P s2 (step (I.b (endA - (a0 + C0 + V.size))) s2) :=
          Steps2.go' (I2.base (I.b (endA - (a0 + C0 + V.size)))) _ hJpos (by simpa using hGJ 0 _ (by simp)) (Steps2.refl _)
        refine ⟨_, ((hCe.trans h2).trans g3), ?_, ?_, fun h => by simp [rowHit, hct'] at h⟩
        · simp [step, k2, hCstk.2]
        · intro v' hv'
          simp [rowHit, hct'] at hv'
          subst hv'
          have hsz' := hsz
          refine ⟨?_, ?_⟩
          · simp [step, hJpos, hCs]; omega
          · simp [step, r2]
      · have hcf' : ctruth ρ c = false := by simpa using hct'
        have hpc1 : ({ s1 with pc := s1.pc + a0 } : St).pc = a0 + C0 + V.size + 1 := by
          simp [hcf hcf']; omega
        have hFo' : a0 + ((compileC nov n 0 (C0 + V.size + 1) c).map I2.base ++ V ++
            #[I2.base (I.b (endA - (a0 + C0 + V.size)))]).size = a0 + C0 + V.size + 1 := by
          simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs]; omega
        have hGR' : ∀ k x, (rowsBlock nov tgt n endA rs (a0 + C0 + V.size + 1))[k]? = some x →
            P[(a0 + C0 + V.size + 1) + k]? = some x := by
          intro k x hk; have := hGR k x hk; rw [hFo'] at this; exact this
        obtain ⟨s', hs', kst, hhit, hmiss⟩ := ih hrs' (a0 + C0 + V.size + 1) (by omega)
          { s1 with pc := s1.pc + a0 } hpc1
          (by intro j hj; show s1.m j = _; rw [hCmm j hj]; exact hm j hj) hGR'
          (fun v' hv' => hT v' (by simp [rowHit, hct', hv']))
        refine ⟨s', (hCe.trans hs'), ?_, ?_, ?_⟩
        · rw [kst]; simp [hCstk.2]
        · intro v' hv'
          exact hhit v' (by simpa [rowHit, hct'] using hv')
        · intro hn
          obtain ⟨hp, hm'⟩ := hmiss (by simpa [rowHit, hct'] using hn)
          refine ⟨?_, ?_⟩
          · rw [hp, rowsBlock_size nov tgt n endA 0 rs, hrow endA]
            simp only [Array.size_append, Array.size_map, Array.size_singleton, hCs]
            have := rowsBlock_size nov tgt n endA 0 rs (a0 + C0 + V.size + 1)
            omega
          · intro j hj; rw [hm' j hj]; exact hCmm j hj


def loopCodeS (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (rs : List (Cn × E)) (as : List E) (a0 : Nat) : Array I2 :=
  rowsBlock nov tgt as.length (a0 + (rowsBlock nov tgt as.length 0 rs a0).size +
      (loopT nov as.length tgt as (a0 + (rowsBlock nov tgt as.length 0 rs a0).size) a0).size) rs a0 ++
    loopT nov as.length tgt as (a0 + (rowsBlock nov tgt as.length 0 rs a0).size) a0

def LΦS (Φ : Nat → List (Option Int) → Option Int) (rs : List (Cn × E)) (as : List E) : Nat → (Nat → Option Int) → Option Int
  | 0, _ => none
  | k + 1, ρ => match rowHit ρ rs with
      | some v => sem2 Φ ρ v
      | none => callSem (fun vs => LΦS Φ rs as k (envOf vs)) (as.map (sem2 Φ ρ))

def LDomS (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (rs : List (Cn × E)) (as : List E) :
    Nat → (Nat → Option Int) → Prop
  | 0, _ => False
  | k + 1, ρ => (∀ v, rowHit ρ rs = some v → Term Φ Dom ρ v) ∧
      (rowHit ρ rs = none → (∀ x ∈ as, Term Φ Dom ρ x) ∧
        ((∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) → LDomS Φ Dom rs as k (envOf (as.map (sem2 Φ ρ)))))

theorem loopS_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (rs : List (Cn × E)) (as : List E)
    (hrs : ∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ as.length ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ as.length)
    (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a0 : Nat) (hG : ∀ k x, (loopCodeS nov tgt rs as a0)[k]? = some x → P[a0 + k]? = some x) :
    ∀ k (ρ : Nat → Option Int), (∀ j, InR (ρ j)) → (∀ j, ∃ z, ρ j = some z) → ∀ (s : St),
      LDomS Φ Dom rs as k ρ → s.pc = a0 → (∀ j < as.length, s.m j = encode (ρ j)) →
      ∃ s', Steps2 P s s' ∧ s'.pc = a0 + (loopCodeS nov tgt rs as a0).size ∧
        s'.r 0 = encode (LΦS Φ rs as k ρ) ∧ s'.stk = s.stk := by
  intro k
  induction k with
  | zero => intro ρ _ _ s hD; exact absurd hD (by simp [LDomS])
  | succ k ih =>
      intro ρ hρ hvs s hD hs hm
      obtain ⟨R0, hR0⟩ : ∃ R0, R0 = (rowsBlock nov tgt as.length 0 rs a0).size := ⟨_, rfl⟩
      obtain ⟨A, hA⟩ : ∃ A, A = argsCodeL nov as.length tgt (a0 + R0) 0 as := ⟨_, rfl⟩
      obtain ⟨St', hSt⟩ : ∃ St', St' = stTail nov as.length 0 as (a0 + R0 + A.size) a0 := ⟨_, rfl⟩
      have hT : loopT nov as.length tgt as (a0 + R0) a0 = A ++ St' := by
        simp only [loopT, hA, hSt]
      have hlc : loopCodeS nov tgt rs as a0 = rowsBlock nov tgt as.length (a0 + R0 + (A ++ St').size) rs a0 ++ (A ++ St') := by
        simp only [loopCodeS, ← hR0, hT]
      have hRs : ∀ e, (rowsBlock nov tgt as.length e rs a0).size = R0 := by
        intro e; rw [hR0]; exact rowsBlock_size nov tgt as.length _ 0 rs a0
      rw [hlc] at hG
      have hGR := place_left hG
      have hGT := place_right hG
      have hGT' : ∀ k x, (A ++ St')[k]? = some x → P[(a0 + R0) + k]? = some x := by
        intro k x hk; have := hGT k x hk; rw [hRs] at this; exact this
      obtain ⟨s1, h1, kst, hhit, hmiss⟩ := rows_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall as.length
        (a0 + R0 + (A ++ St').size) ρ hρ hvs rs hrs a0 (by rw [hR0]; omega) s hs hm hGR hD.1
      cases hh : rowHit ρ rs with
      | some v =>
          obtain ⟨hp, hr⟩ := hhit v hh
          refine ⟨s1, h1, ?_, ?_, ?_⟩
          · rw [hlc, hp]; simp only [Array.size_append, hRs]; omega
          · rw [hr]; simp [LΦS, hh]
          · exact kst
      | none =>
          obtain ⟨hp1, hm1⟩ := hmiss hh
          rw [hRs] at hp1
          have hpc1 : s1.pc = a0 + R0 := hp1
          have hGA := place_left hGT'
          have hGS := place_right hGT'
          have hGS' : ∀ k x, ((stI nov as.length 0 as).map I2.base ++ #[I2.bk (a0 + R0 + A.size + (stI nov as.length 0 as).size - a0), I2.base (I.movz 0)])[k]? = some x →
              P[(a0 + R0 + A.size) + k]? = some x := by
            have := hGS; rw [hSt] at this; unfold stTail at this; exact this
          have hGI := place_left hGS'
          have hGB := place_right hGS'
          have hcompA : ∀ x ∈ as, ∀ a d, CompOk nov Φ Dom ρ as.length tgt P x a d := fun x hx =>
            compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs as.length tgt ar P hcall x (has x hx).1 (has x hx).2.1 (has x hx).2.2
          have hDt := hD.2 hh
          obtain ⟨s3, h3, p3, m3, n3, k3⟩ := args2L_ok nov Φ Dom ρ as.length tgt P as hcompA hDt.1
            (a0 + R0) 0 s1 hpc1
            (by intro j hj; rw [hm1 j hj]; exact hm j hj)
            (by rw [← hA]; exact hGA)
          rw [← hA] at p3
          obtain ⟨s4, h4, k4, hall4, hnone4⟩ := stI_ok nov Φ hΦ hnov ρ hρ hvs as.length as (fun x hx => (has x hx).1) 0
            { s3 with pc := 0 } rfl (by intro j hj hn; exact m3 j hj hn)
          have h4e := embed_at h4 P (a0 + R0 + A.size) p3 hGI
          have hs3stk : s3.stk = s.stk := by rw [k3]; exact kst
          have hs4stk : s4.stk = s3.stk := k4
          by_cases hall : ∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z
          · obtain ⟨hp4, hm4⟩ := hall4 hall
            have hbk : ({ s4 with pc := s4.pc + (a0 + R0 + A.size) } : St).pc =
                (a0 + R0 + A.size) + (stI nov as.length 0 as).size := by
              simp [hp4]; omega
            obtain ⟨s5, hs5⟩ : ∃ s5, s5 = step2 (I2.bk (a0 + R0 + A.size + (stI nov as.length 0 as).size - a0))
                { s4 with pc := s4.pc + (a0 + R0 + A.size) } := ⟨_, rfl⟩
            have g5 : Steps2 P { s4 with pc := s4.pc + (a0 + R0 + A.size) } s5 := by
              rw [hs5]
              exact Steps2.go' _ _ hbk (by simpa using hGB 0 (I2.bk (a0 + R0 + A.size + (stI nov as.length 0 as).size - a0)) (by simp)) (Steps2.refl _)
            have hvsIn : ∀ v' ∈ as.map (sem2 Φ ρ), InR v' := by
              intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
              exact sem2_inR Φ hΦ ρ hρ x (has x hx).1
            have hvsAll : ∀ v' ∈ as.map (sem2 Φ ρ), ∃ z, v' = some z := by
              intro v' hv'; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
              exact hall x hx
            obtain ⟨s6, h6, p6, r6, k6⟩ := ih (envOf (as.map (sem2 Φ ρ))) (envOf_inR_gen _ hvsIn) (envOf_some _) s5
              ((hDt.2 hall))
              (by
                rw [hs5]; simp [step2]
                have : a0 + R0 + A.size + (stI nov as.length 0 as).size -
                    (a0 + R0 + A.size + (stI nov as.length 0 as).size - a0) = a0 := by
                  omega
                rw [hp4]; omega)
              (by
                intro j hj
                have hjl : j < (as.map (sem2 Φ ρ)).length := by simpa using hj
                rw [envOf_eq _ hvsAll j hjl]
                rw [hs5]; simp [step2]
                simpa [List.getElem_map] using hm4 j hj)
            have hvall : (as.map (sem2 Φ ρ)).all Option.isSome = true := (all_some_iff2 Φ ρ as).2 hall
            refine ⟨s6, (h1.trans (h3.trans (h4e.trans (g5.trans h6)))), ?_, ?_, ?_⟩
            · exact p6
            · rw [r6]; simp [LΦS, hh, callSem, hvall]
            · rw [k6, hs5]; simp [step2, hs3stk, hs4stk]
          · have hex : ∃ x ∈ as, sem2 Φ ρ x = none := Classical.byContradiction (fun hn => hall (fun x hx => by
              cases h : sem2 Φ ρ x with
              | none => exact absurd ⟨x, hx, h⟩ hn
              | some z => exact ⟨z, rfl⟩))
            have hp4 := hnone4 hex
            have hmz : ({ s4 with pc := s4.pc + (a0 + R0 + A.size) } : St).pc =
                (a0 + R0 + A.size) + (stI nov as.length 0 as).size + 1 := by
              simp [hp4]; omega
            have hb1 : (a0 + R0 + A.size) + (stI nov as.length 0 as).size + 1 =
                (a0 + R0 + A.size) + ((stI nov as.length 0 as).map I2.base).size + 1 := by simp
            have g5 : Steps2 P { s4 with pc := s4.pc + (a0 + R0 + A.size) }
                (step (I.movz 0) { s4 with pc := s4.pc + (a0 + R0 + A.size) }) :=
              Steps2.go' (I2.base (I.movz 0)) _ hmz (by
                have := hGB 1 (I2.base (I.movz 0)) (by simp)
                simpa [hb1, Nat.add_assoc] using this) (Steps2.refl _)
            have hnall : ¬ (as.map (sem2 Φ ρ)).all Option.isSome = true := fun h => hall ((all_some_iff2 Φ ρ as).1 h)
            refine ⟨_, (h1.trans (h3.trans (h4e.trans g5))), ?_, ?_, ?_⟩
            · rw [hlc]; simp [step, hp4, hSt, stTail_size, hRs]; omega
            · simp [step, St.set, LΦS, hh, callSem, hnall, encode]
            · simp [step, St.set, hs4stk, hs3stk]


theorem LΦS_single (Φ : Nat → List (Option Int) → Option Int) (c : Cn) (v : E) (as : List E) :
    ∀ k ρ, LΦS Φ [(c, v)] as k ρ = LΦ Φ c v as k ρ := by
  intro k
  induction k with
  | zero => intro ρ; rfl
  | succ k ih =>
      intro ρ
      by_cases h : ctruth ρ c = true
      · simp [LΦS, LΦ, rowHit, h]
      · simp [LΦS, LΦ, rowHit, h]
        congr 1
        funext vs
        exact ih _

/-- 複数行の条件つきの値 + 自分への末尾呼びの関数(`fcodeG` の本体が `loopCodeS`)の契約 -/
theorem selftailS_fn_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (rs : List (Cn × E)) (as : List E)
    (hrs : ∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ as.length ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ as.length)
    (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a : Nat)
    (hP : ∀ k x, (fcodeG as.length (loopCodeS nov tgt rs as (a + 1 + as.length)))[k]? = some x → P[a + k]? = some x) :
    ∀ k (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      LDomS Φ Dom rs as k (envOf vs) →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (LΦS Φ rs as k (envOf vs)) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k vs s hs hlen hall hin hreg hD
  refine fcodeG_ok_at as.length _ P a hP (envOf vs) (LΦS Φ rs as k (envOf vs)) ?_ s hs ?_
  · intro s' hs' hm hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := loopS_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall rs as hrs has (a + 1 + as.length) hGB
      k (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) s' hD hs' hm
    exact ⟨u, hu, pu, ru, ku⟩
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'



/-! ### 兄弟への末尾呼び(`b g`) -/

/-- 兄弟への末尾呼びの尾(引数を枠の `base+d+i` に置いたあと): `tailI`・`leave`・`jmp 呼び先`、引数が `!_` なら `movz x0`(落ちて関数の終わりへ)。
`sign_asm.py` の `sib`(`@@EPILOGUE; b g`、`unit_l` の `call_unit`) -/
def tgTail (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (d g : Nat) (as : List E) : Array I2 :=
  (tailIL nov base d as).map I2.base ++ #[I2.leave, I2.jmp (tgt g)] ++ (if as.any (mb nov) then #[I2.base (I.movz 0)] else #[])

theorem tgTail_pre (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (d g : Nat) (as : List E) (i : Nat)
    (hi : i < (tailIL nov base d as).size) :
    (tgTail nov base tgt d g as)[i]? = some (I2.base (tailIL nov base d as)[i]) := by
  unfold tgTail; split <;> simp [Array.getElem?_append, Array.getElem?_push, hi, Nat.ne_of_lt hi]

theorem tgTail_leave (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (d g : Nat) (as : List E) :
    (tgTail nov base tgt d g as)[(tailIL nov base d as).size]? = some I2.leave := by
  unfold tgTail; split <;> simp [Array.getElem?_append, Array.getElem?_push, Array.getElem_push]

theorem tgTail_jmp (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (d g : Nat) (as : List E) :
    (tgTail nov base tgt d g as)[(tailIL nov base d as).size + 1]? = some (I2.jmp (tgt g)) := by
  unfold tgTail; split <;> simp [Array.getElem?_append, Array.getElem?_push, Array.getElem_push]

theorem tgTail_mz (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (d g : Nat) (as : List E)
    (h : as.any (mb nov) = true) :
    (tgTail nov base tgt d g as)[(tailIL nov base d as).size + 2]? = some (I2.base (I.movz 0)) := by
  unfold tgTail; simp [h, Array.getElem?_append]

theorem tgTail_size (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (d g : Nat) (as : List E) :
    (tgTail nov base tgt d g as).size = (tailIL nov base d as).size + 2 + (if as.any (mb nov) then 1 else 0) := by
  unfold tgTail; split <;> simp [*]

theorem tgTail_ok_at (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (ρ : Nat → Option Int) (hnov : ∀ o l r, nov o l r = true → ∀ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List E) (hl : ∀ a ∈ as, a.lits2) (d g a' : Nat) (har : ar g = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom g (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (tgTail nov base tgt d g as)[k]? = some x → P[a' + k]? = some x)
    (S s : St) (hs : s.pc = a') (hstk : s.stk = (S.m, S.lr) :: S.stk)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps2 P s s' ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = S.lr ∧ s'.r 0 = encode (Φ g (as.map (sem2 Φ ρ))) ∧ s'.m = S.m ∧ s'.lr = S.lr ∧ s'.stk = S.stk) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) →
        s'.pc = a' + (tgTail nov base tgt d g as).size ∧ s'.r 0 = encode none ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) := by
  obtain ⟨s1, h1, k1, m1, A, B⟩ := tail_okLc_at nov Φ hΦ ρ hnov hρ hvs base as (fun a ha => lits2_c a (hl a ha)) d { s with pc := 0 } rfl
    (by intro j hj hn; exact hslot j hj hn)
  have hT : ∀ k x, ((tailIL nov base d as).map I2.base)[k]? = some x → P[a' + k]? = some x := by
    intro k x hk
    apply hG
    have hlt : k < (tailIL nov base d as).size := by
      cases Nat.lt_or_ge k (tailIL nov base d as).size with
      | inl h => exact h
      | inr h => simp [Array.getElem?_eq_none (by simpa using h)] at hk
    rw [tgTail_pre nov base tgt d g as k hlt]
    simp [Array.getElem?_eq_getElem hlt] at hk
    rw [hk]
  have hemb := embed_at h1 P a' hs hT
  obtain ⟨u0, hu0⟩ : ∃ u0 : St, u0 = { s1 with pc := s1.pc + a' } := ⟨_, rfl⟩
  rw [← hu0] at hemb
  have hlsl := Steps.ls_eq h1
  by_cases hall : ∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z
  · obtain ⟨hpc1, hr1⟩ := A hall
    have hu0pc : u0.pc = a' + (tailIL nov base d as).size := by rw [hu0]; simp [hpc1]; omega
    have hu0stk : u0.stk = (S.m, S.lr) :: S.stk := by rw [hu0]; simp [k1, hstk]
    obtain ⟨u1, hu1⟩ : ∃ u1, u1 = step2 I2.leave u0 := ⟨_, rfl⟩
    have g1 : Steps2 P u0 u1 := by
      rw [hu1]; exact Steps2.go' I2.leave (a' + (tailIL nov base d as).size) hu0pc
        (hG _ _ (tgTail_leave nov base tgt d g as)) (Steps2.refl _)
    have hu1pc : u1.pc = a' + ((tailIL nov base d as).size + 1) := by
      simp [hu1, step2, hu0stk, hu0pc]; omega
    obtain ⟨u2, hu2⟩ : ∃ u2, u2 = step2 (I2.jmp (tgt g)) u1 := ⟨_, rfl⟩
    have g2 : Steps2 P u1 u2 := by
      rw [hu2]; exact Steps2.go' _ (a' + ((tailIL nov base d as).size + 1)) hu1pc
        (hG _ _ (tgTail_jmp nov base tgt d g as)) (Steps2.refl _)
    have u2pc : u2.pc = tgt g := by simp [hu2, step2]
    have u2r : u2.r = u0.r := by simp [hu2, hu1, step2, hu0stk]
    have u2lr : u2.lr = S.lr := by simp [hu2, hu1, step2, hu0stk]
    have u2m : u2.m = S.m := by simp [hu2, hu1, step2, hu0stk]
    have u2k : u2.stk = S.stk := by simp [hu2, hu1, step2, hu0stk]
    obtain ⟨u3, g3, p3, r3, m3, l3, k3⟩ := hcall g (as.map (sem2 Φ ρ)) u2 u2pc (by simp [har]) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact hall a ha) (by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact sem2_inR Φ hΦ ρ hρ a (hl a ha)) (by
      intro k hk
      have hk' : k < as.length := by simpa using hk
      rw [u2r, hu0]; simp [List.getElem_map]; exact hr1 k hk') (hD hall)
    refine ⟨u3, hemb.trans (g1.trans (g2.trans g3)), fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun hex => ?_⟩
    · rw [p3, u2lr]
    · exact r3
    · rw [m3, u2m]
    · rw [l3, u2lr]
    · rw [k3, u2k]
    · obtain ⟨a, ha, hn⟩ := hex
      obtain ⟨z, hz⟩ := hall a ha
      rw [hn] at hz; cases hz
  · have hex : ∃ a ∈ as, sem2 Φ ρ a = none := Classical.byContradiction (fun hn => hall (fun a ha => by
      cases h : sem2 Φ ρ a with
      | none => exact absurd ⟨a, ha, h⟩ hn
      | some z => exact ⟨z, rfl⟩))
    have hpc1 := B hex
    have hany : as.any (mb nov) = true := by
      obtain ⟨a, ha, hn⟩ := hex
      cases h : mb nov a with
      | true => simp [List.any_eq_true]; exact ⟨a, ha, h⟩
      | false =>
          obtain ⟨z, hz⟩ := mb_sound2c_at nov Φ hΦ ρ hnov hρ hvs a (lits2_c a (hl a ha)) h
          rw [hn] at hz; cases hz
    have hu0pc : u0.pc = a' + ((tailIL nov base d as).size + 2) := by rw [hu0]; simp [hpc1]; omega
    obtain ⟨u3, hu3⟩ : ∃ u3, u3 = step2 (I2.base (I.movz 0)) u0 := ⟨_, rfl⟩
    have g3 : Steps2 P u0 u3 := by
      rw [hu3]; exact Steps2.go' _ (a' + ((tailIL nov base d as).size + 2)) hu0pc
        (hG _ _ (tgTail_mz nov base tgt d g as hany)) (Steps2.refl _)
    refine ⟨u3, hemb.trans g3, (fun h => absurd h hall), fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [hu3, step2, step, hu0pc, tgTail_size, hany]; omega
    · simp [hu3, step2, step, St.set, hu0]; rfl
    · simp [hu3, step2, step, St.set, hu0, m1]
    · simp [hu3, step2, step, St.set, hu0, hlsl.1]
    · simp [hu3, step2, step, St.set, hu0, k1]

theorem tgTail_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (as : List E) (hl : ∀ a ∈ as, a.lits2) (d g a' : Nat) (har : ar g = as.length)
    (hD : (∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) → Dom g (as.map (sem2 Φ ρ)))
    (hG : ∀ k x, (tgTail nov base tgt d g as)[k]? = some x → P[a' + k]? = some x)
    (S s : St) (hs : s.pc = a') (hstk : s.stk = (S.m, S.lr) :: S.stk)
    (hslot : ∀ j (h : j < as.length), lateN as[j] = none → s.m (base + d + j) = encode (sem2 Φ ρ as[j])) :
    ∃ s', Steps2 P s s' ∧
      ((∀ a ∈ as, ∃ z, sem2 Φ ρ a = some z) →
        s'.pc = S.lr ∧ s'.r 0 = encode (Φ g (as.map (sem2 Φ ρ))) ∧ s'.m = S.m ∧ s'.lr = S.lr ∧ s'.stk = S.stk) ∧
      ((∃ a ∈ as, sem2 Φ ρ a = none) →
        s'.pc = a' + (tgTail nov base tgt d g as).size ∧ s'.r 0 = encode none ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) :=
  tgTail_ok_at nov Φ Dom hΦ ρ (fun o l r h => hnov o l r h ρ) hρ hvs base tgt ar P hcall as hl d g a' har hD hG S s hs hstk hslot

/-- 末尾呼びの節: 実引数の評価 + `tgTail` -/
def tgBlock (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n g : Nat) (as : List E) (a1 : Nat) : Array I2 :=
  argsCodeL nov n tgt a1 0 as ++ tgTail nov n tgt 0 g as

/-- 条件つきの値の行の並び + 兄弟への末尾呼び `g(as..)` の本体の命令列(入口 `a0`、仮引数は枠の `0..n-1`) -/
def tailBody (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n : Nat) (rs : List (Cn × E)) (g : Nat) (as : List E) (a0 : Nat) : Array I2 :=
  rowsBlock nov tgt n (a0 + (rowsBlock nov tgt n 0 rs a0).size + (tgBlock nov tgt n g as (a0 + (rowsBlock nov tgt n 0 rs a0).size)).size) rs a0 ++
    tgBlock nov tgt n g as (a0 + (rowsBlock nov tgt n 0 rs a0).size)

/-- 意味: 最初に成り立つ行の値、無ければ `g` を実引数で呼んだ値 -/
def LTg (Φ : Nat → List (Option Int) → Option Int) (rs : List (Cn × E)) (g : Nat) (as : List E) (ρ : Nat → Option Int) : Option Int :=
  match rowHit ρ rs with
  | some v => sem2 Φ ρ v
  | none => callSem (Φ g) (as.map (sem2 Φ ρ))

/-- 止まる条件 -/
def TgDom (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop) (rs : List (Cn × E)) (g : Nat) (as : List E)
    (ρ : Nat → Option Int) : Prop :=
  (∀ v, rowHit ρ rs = some v → Term Φ Dom ρ v) ∧
    (rowHit ρ rs = none → (∀ x ∈ as, Term Φ Dom ρ x) ∧
      ((∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z) → Dom g (as.map (sem2 Φ ρ))))

theorem tailBody_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (n : Nat) (rs : List (Cn × E)) (g : Nat) (as : List E) (har : ar g = as.length)
    (hrs : ∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ n ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ n)
    (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ n)
    (a0 : Nat) (hG : ∀ k x, (tailBody nov tgt n rs g as a0)[k]? = some x → P[a0 + k]? = some x)
    (ρ : Nat → Option Int) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z) (S s : St)
    (hD : TgDom Φ Dom rs g as ρ) (hs : s.pc = a0) (hm : ∀ j < n, s.m j = encode (ρ j))
    (hstk : s.stk = (S.m, S.lr) :: S.stk) :
    ∃ u, Steps2 P s u ∧
      ((u.pc = a0 + (tailBody nov tgt n rs g as a0).size ∧ u.r 0 = encode (LTg Φ rs g as ρ) ∧ u.stk = s.stk) ∨
       (u.pc = S.lr ∧ u.r 0 = encode (LTg Φ rs g as ρ) ∧ u.m = S.m ∧ u.lr = S.lr ∧ u.stk = S.stk)) := by
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = (rowsBlock nov tgt n 0 rs a0).size := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = tgBlock nov tgt n g as (a0 + R0) := ⟨_, rfl⟩
  have hbody : tailBody nov tgt n rs g as a0 = rowsBlock nov tgt n (a0 + R0 + T.size) rs a0 ++ T := by
    simp only [tailBody, ← hR0, ← hT]
  have hRs : ∀ e, (rowsBlock nov tgt n e rs a0).size = R0 := by
    intro e; rw [hR0]; exact rowsBlock_size nov tgt n _ 0 rs a0
  rw [hbody] at hG
  have hGR := place_left hG
  have hGT := place_right hG
  have hGT' : ∀ k x, T[k]? = some x → P[(a0 + R0) + k]? = some x := by
    intro k x hk; have := hGT k x hk; rw [hRs] at this; exact this
  obtain ⟨s1, h1, kst, hhit, hmiss⟩ := rows_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall n
    (a0 + R0 + T.size) ρ hρ hvs rs hrs a0 (by rw [hR0]; omega) s hs hm hGR hD.1
  have hsize : (tailBody nov tgt n rs g as a0).size = R0 + T.size := by
    rw [hbody]; simp only [Array.size_append, hRs]
  cases hh : rowHit ρ rs with
  | some v =>
      obtain ⟨hp, hr⟩ := hhit v hh
      refine ⟨s1, h1, Or.inl ⟨?_, ?_, kst⟩⟩
      · rw [hp, hsize]; omega
      · rw [hr]; simp [LTg, hh]
  | none =>
      obtain ⟨hp1, hm1⟩ := hmiss hh
      rw [hRs] at hp1
      have hpc1 : s1.pc = a0 + R0 := hp1
      have hGA : ∀ k x, (argsCodeL nov n tgt (a0 + R0) 0 as)[k]? = some x → P[(a0 + R0) + k]? = some x := by
        have := place_left (A := argsCodeL nov n tgt (a0 + R0) 0 as) (B := tgTail nov n tgt 0 g as)
          (by rw [hT] at hGT'; exact hGT')
        exact this
      have hGTg : ∀ k x, (tgTail nov n tgt 0 g as)[k]? = some x →
          P[((a0 + R0) + (argsCodeL nov n tgt (a0 + R0) 0 as).size) + k]? = some x :=
        place_right (A := argsCodeL nov n tgt (a0 + R0) 0 as) (B := tgTail nov n tgt 0 g as) (by rw [hT] at hGT'; exact hGT')
      have hcompA : ∀ x ∈ as, ∀ a d, CompOk nov Φ Dom ρ n tgt P x a d := fun x hx =>
        compileS2_ok nov Φ Dom hΦ hnov ρ hρ hvs n tgt ar P hcall x (has x hx).1 (has x hx).2.1 (has x hx).2.2
      have hDt := hD.2 hh
      obtain ⟨s3, h3, p3, m3, n3, k3⟩ := args2L_ok nov Φ Dom ρ n tgt P as hcompA hDt.1
        (a0 + R0) 0 s1 hpc1
        (by intro j hj; rw [hm1 j hj]; exact hm j hj) hGA
      have hs3stk : s3.stk = (S.m, S.lr) :: S.stk := by rw [k3, kst]; exact hstk
      obtain ⟨u, hu, hu1, hu2⟩ := tgTail_ok nov Φ Dom hΦ hnov ρ hρ hvs n tgt ar P hcall as (fun x hx => (has x hx).1) 0 g
        ((a0 + R0) + (argsCodeL nov n tgt (a0 + R0) 0 as).size) har hDt.2 hGTg S s3 p3 hs3stk (fun j hj hn => m3 j hj hn)
      by_cases hall : ∀ x ∈ as, ∃ z, sem2 Φ ρ x = some z
      · obtain ⟨hp, hr, hmu, hlu, hku⟩ := hu1 hall
        refine ⟨u, h1.trans (h3.trans hu), Or.inr ⟨hp, ?_, hmu, hlu, hku⟩⟩
        rw [hr]; simp [LTg, hh, callSem, (all_some_iff2 Φ ρ as).2 hall]
      · have hex : ∃ x ∈ as, sem2 Φ ρ x = none := Classical.byContradiction (fun hn => hall (fun x hx => by
          cases h : sem2 Φ ρ x with
          | none => exact absurd ⟨x, hx, h⟩ hn
          | some z => exact ⟨z, rfl⟩))
        obtain ⟨hp, hr, hmu, hlu, hku⟩ := hu2 hex
        refine ⟨u, h1.trans (h3.trans hu), Or.inl ⟨?_, ?_, ?_⟩⟩
        · rw [hp, hsize, hT]; simp only [tgBlock, Array.size_append]; omega
        · rw [hr]
          have : (as.map (sem2 Φ ρ)).all Option.isSome = false := by
            cases h : (as.map (sem2 Φ ρ)).all Option.isSome with
            | false => rfl
            | true => exact absurd ((all_some_iff2 Φ ρ as).1 h) hall
          simp [LTg, hh, callSem, this]
        · rw [hku, hs3stk, hstk]


/-- 兄弟への末尾呼びを持つ関数(`fcodeG` の本体が `tailBody`)の契約: 条件の行が成り立てばその値、全部外れれば `g` を実引数で呼んだ値が、
元の呼び元へ直接戻る(`leave` のあと `jmp g`。`g` が `lr` へ戻る)。枠・`lr`・フレームは元のまま -/
theorem tailg_fn_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (n : Nat) (rs : List (Cn × E)) (g : Nat) (as : List E) (har : ar g = as.length)
    (hrs : ∀ p ∈ rs, p.1.lits ∧ p.1.maxVar ≤ n ∧ p.2.lits2 ∧ p.2.arOk ar ∧ p.2.maxVar ≤ n)
    (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ n)
    (a : Nat)
    (hP : ∀ k x, (fcodeG n (tailBody nov tgt n rs g as (a + 1 + n)))[k]? = some x → P[a + k]? = some x) :
    ∀ (vs : List (Option Int)) (s : St), s.pc = a → vs.length = n → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      TgDom Φ Dom rs g as (envOf vs) →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (LTg Φ rs g as (envOf vs)) ∧ s'.m = s.m ∧
        s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro vs s hs hlen hall hin hreg hD
  refine fcodeT_ok_at n _ P a hP (envOf vs) (LTg Φ rs g as (envOf vs)) s ?_ hs ?_
  · intro t htpc hm hGB hstk hlr
    exact tailBody_ok nov Φ Dom hΦ hnov1 hnov tgt ar P hcall n rs g as har hrs has (a + 1 + n) hGB
      (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) s t hD htpc hm hstk
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'



/-- `b g` でも字面の実引数は枠に書かない -/
theorem tgBlock_late_code (nov : AOp → E → E → Bool) (tgt : Nat → Nat) (n g a1 : Nat) (m : Int)
    (hm : -(2 ^ 62 : Int) < m ∧ m < 2 ^ 62) :
    tgBlock nov tgt n g [.lit m] a1 = tgTail nov n tgt 0 g [.lit m] := by
  have e : lateN (.lit m) = some m := by simp only [lateN]; exact if_pos hm
  simp [tgBlock, argsCodeL, argCode, e]


/-- 自分への末尾呼びでも、字面の実引数は枠に書かず、書き戻しで `movi x9` する -/
theorem moveI_late (base d : Nat) (lt : Nat → Option Int) (n : Nat) (c : Int) (h : lt n = some c) :
    moveI base d lt n = #[I.movi 9 c, I.str 9 n] := by simp [moveI, h]

theorem loopT_late_code (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (T0 entry : Nat) (m : Int)
    (hm : -(2 ^ 62 : Int) < m ∧ m < 2 ^ 62) :
    argsCodeL nov base tgt T0 0 [.lit m] = #[] := by
  have e : lateN (.lit m) = some m := by simp only [lateN]; exact if_pos hm
  simp [argsCodeL, argCode, e]

end SirZT

#print axioms SirZT.compileS_ok
#print axioms SirZT.compileS_ok_real
#print axioms SirZT.compileC_ok
#print axioms SirZT.compileR_ok
#print axioms SirZT.fcode_ok
#print axioms SirZT.call_ok
#print axioms SirZT.args_ok
#print axioms SirZT.guard_ok
#print axioms SirZT.pre_ok
#print axioms SirZT.site_ok
#print axioms SirZT.call_fcode_ok
#print axioms SirZT.compileS2_ok
#print axioms SirZT.hcall_leaf
#print axioms SirZT.fcodeG_ok_at
#print axioms SirZT.hcall_fuel
#print axioms SirZT.compileS2_fuel_ok
#print axioms SirZT.ΦF_mono_le
#print axioms SirZT.sem2_fuel_mono
#print axioms SirZT.stI_ok
#print axioms SirZT.args2_ok
#print axioms SirZT.loop_ok
#print axioms SirZT.selftail_fn_ok
#print axioms SirZT.rows_ok
#print axioms SirZT.loopS_ok
#print axioms SirZT.selftailS_fn_ok
#print axioms SirZT.fcodeT_ok_at
#print axioms SirZT.tgTail_ok
#print axioms SirZT.tailBody_ok
#print axioms SirZT.tailg_fn_ok
#print axioms SirZT.fcodeA_ok_at
#print axioms SirZT.fcodeA_rec_ok
#print axioms SirZT.selftailA_fn_ok
#print axioms SirZT.selftailA_rec_ok
#print axioms SirZT.strictChk_ok
#print axioms SirZT.rowsS_ok
#print axioms SirZT.strictBody_ok
#print axioms SirZT.strict_fn_ok

namespace SirZT

/-! ### 遅い字面の実引数(`late_imm`)

`|n| < 2^62` の字面の実引数は、評価も枠への書きもせず `bl` の直前に `movi` で入れる(`tailIL`/`loadI`)。
`call1_ok`/`call2_ok` は、この遅い字面を含む呼びについて、従来と同じ契約(`CompOk`)を保つことを示す。
-/

/-- 字面の実引数は枠に書かない: 呼びのコードは尾だけ -/
theorem call1_late_code (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a d f : Nat) (n : Int)
    (h : -(2 ^ 62 : Int) < n ∧ n < 2 ^ 62) :
    compileS2 nov base tgt a d (.call1 f (.lit n)) = siteTail nov base tgt a d f [.lit n] := by
  have e : lateN (.lit n) = some n := by simp only [lateN]; exact if_pos h
  simp [compileS2, e]

theorem call2_late_code (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a d f : Nat) (m n : Int)
    (hm : -(2 ^ 62 : Int) < m ∧ m < 2 ^ 62) (hn : -(2 ^ 62 : Int) < n ∧ n < 2 ^ 62) :
    compileS2 nov base tgt a d (.call2 f (.lit m) (.lit n)) = siteTail nov base tgt a d f [.lit m, .lit n] := by
  have e1 : lateN (.lit m) = some m := by simp only [lateN]; exact if_pos hm
  have e2 : lateN (.lit n) = some n := by simp only [lateN]; exact if_pos hn
  simp [compileS2, e1, e2]

/-- 遅い字面の読みは `movi` -/
theorem loadI_late (base d : Nat) (lt : Nat → Option Int) (n : Nat) (c : Int) (h : lt n = some c) :
    loadI base d lt n = I.movi n c := by simp [loadI, h]

end SirZT

#print axioms SirZT.call1_ok
#print axioms SirZT.call2_ok
#print axioms SirZT.call1_late_code
#print axioms SirZT.call2_late_code
#print axioms SirZT.tgTail_ok
#print axioms SirZT.tailg_fn_ok
#print axioms SirZT.tgBlock_late_code
#print axioms SirZT.stI_ok
#print axioms SirZT.loop_ok
#print axioms SirZT.loopS_ok
#print axioms SirZT.loopT_late_code
