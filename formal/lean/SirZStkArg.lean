import SirZFaith
import SirZProg
import SirZSwap
import SirZPromote
open SirZT SirZF

/-!
# スタックで渡す実引数(9 語目から)の呼び出し規約

`sign_asm.py` は 9 語目からの実引数を AAPCS64 のとおりスタックで渡す(`gen_call_core` の `extra`、`finish` の仮引数の写し):
- 呼ぶ側: `sub sp, sp, #area`(`area = 16 × ⌈k/2⌉`、`k` は語数)→ `ldr x9,[x29,#..]; str x9,[sp,#8j]`(`j < k`)→ `bl f` → `add sp, sp, #area`。
- 呼ばれる側(フレーム `frame` バイト): `stp x29, x30, [sp, #-frame]!; mov x29, sp` のあと、`ldr x9,[x29, #frame + 8j]`(呼ぶ側の `sp` の所の第 `j` 語)を自分のスロットへ写す。
ここで証明するのはこの規約の算術と記憶: (1) 呼ばれる側が読む番地は呼ぶ側が書いた番地で、第 `j` 語に当たる値が読める。
(2) 呼ぶ側の置き場は 16 バイトに揃い、`sp` は呼びの前後で元に戻る。(3) 呼ばれる側のスロット(`[x29+16, x29+frame)`)はスタック引数の領域(`[x29+frame, ..)`)と重ならない。
(4) 呼ばれる側のフレームの書き込みは、呼ぶ側の置き場と呼ぶ側のフレームに触れない(フレームの下に収まる)。
`SirZT`・`SirZHeap` の呼びの契約の模型(`St` に `sp` と呼ぶ側の置き場が無い)は変えない。
-/
namespace SirZStkArg

abbrev W := BitVec 64
/-- 番地つきの記憶(語単位。番地は 8 の倍数のものだけ使う) -/
abbrev Mem := Nat → W

def store (m : Mem) (a : Nat) (v : W) : Mem := fun x => if x = a then v else m x

/-- スタックで渡す語数 `k` の置き場の大きさ(バイト): 16 バイトに切り上げ -/
def area (k : Nat) : Nat := 16 * ((k + 1) / 2)

/-- 呼ぶ側が `sp1` から 8 バイトずつ `args` を書く -/
def push (m : Mem) (sp1 : Nat) : List W → Nat → Mem
  | [], _ => m
  | v :: vs, j => push (store m (sp1 + 8 * j) v) sp1 vs (j + 1)

theorem area_mod (k : Nat) : area k % 16 = 0 := by unfold area; omega
theorem area_ge (k : Nat) : 8 * k ≤ area k := by unfold area; omega

/-- 書いた番地は `[sp1 + 8 j0, sp1 + 8 (j0 + n))` の中だけが変わる(それより下・上は元のまま) -/
theorem push_frame (m : Mem) (sp1 : Nat) (args : List W) (j0 : Nat) (x : Nat)
    (hx : x < sp1 + 8 * j0 ∨ sp1 + 8 * (j0 + args.length) ≤ x) : push m sp1 args j0 x = m x := by
  induction args generalizing m j0 with
  | nil => rfl
  | cons v vs ih =>
    simp only [push]
    simp only [List.length_cons] at hx
    rw [ih _ _ (by omega)]
    simp only [store]
    split
    · omega
    · rfl

/-- 第 `j` 語(`j < n`)の番地に、第 `j` 語が書かれている(`j0 + j` の番地は `args[j]`) -/
theorem push_read (m : Mem) (sp1 : Nat) (args : List W) (j0 : Nat) (j : Nat) (hj : j < args.length) :
    push m sp1 args j0 (sp1 + 8 * (j0 + j)) = args[j] := by
  induction args generalizing m j0 j with
  | nil => simp at hj
  | cons v vs ih =>
    simp only [push]
    cases j with
    | zero =>
      rw [push_frame _ _ _ _ _ (Or.inl (by omega))]
      simp [store]
    | succ j =>
      have := ih (store m (sp1 + 8 * j0) v) (j0 + 1) j (by simpa using hj)
      rw [show j0 + 1 + j = j0 + (j + 1) by omega] at this
      simpa using this

/-- 呼ばれる側が読む番地: フレーム `frame` を取ったあとの `x29 = sp1 - frame`、`ldr x9,[x29, #frame + 8 j]` -/
def calleeAddr (sp1 frame j : Nat) : Nat := (sp1 - frame) + (frame + 8 * j)

/-- (1) 呼ばれる側が `[x29, #frame + 8 j]` から読む値は、呼ぶ側が書いた第 `j` 語 -/
theorem callee_reads (m : Mem) (sp1 frame : Nat) (args : List W) (h : frame ≤ sp1) (j : Nat) (hj : j < args.length) :
    push m sp1 args 0 (calleeAddr sp1 frame j) = args[j] := by
  have e : calleeAddr sp1 frame j = sp1 + 8 * (0 + j) := by unfold calleeAddr; omega
  rw [e]; exact push_read m sp1 args 0 j hj

/-- (2) `sp` は呼びの前後で元に戻り、置き場は 16 バイトの倍数(`sp0` が 16 バイトに揃っていれば `sp1` も) -/
theorem sp_restored (sp0 k : Nat) (h : area k ≤ sp0) : (sp0 - area k) + area k = sp0 := by omega
theorem sp_aligned (sp0 k : Nat) (h0 : sp0 % 16 = 0) (h : area k ≤ sp0) : (sp0 - area k) % 16 = 0 := by
  have := area_mod k; omega

/-- フレームの大きさ(`finish` の `frame = 16 + ⌈8·cells/16⌉·16`)は 16 の倍数で、スロット `i < cells` のバイト範囲 `[16 + 8 i, 16 + 8 i + 8)` が `[16, frame)` に収まる -/
def frameOf (cells : Nat) : Nat := 16 + ((cells * 8 + 15) / 16) * 16
theorem frameOf_mod (cells : Nat) : frameOf cells % 16 = 0 := by unfold frameOf; omega
theorem slot_in_frame (cells i : Nat) (h : i < cells) : 16 + 8 * i + 8 ≤ frameOf cells := by unfold frameOf; omega

/-- (3) 呼ばれる側のスロット(`i < cells`)の番地は、スタック引数の番地と重ならない(`x29` からの相対) -/
theorem slot_ne_stackarg (cells i j : Nat) (h : i < cells) : 16 + 8 * i ≠ frameOf cells + 8 * j := by
  have := slot_in_frame cells i h; omega

/-- (4) 呼ばれる側のフレームの中(`[sp1 - frame, sp1)`)の番地への書き込みは、呼ぶ側の置き場 `[sp1, sp0)` を変えない -/
theorem frame_write_disjoint (sp0 sp1 frame a : Nat) (h : sp1 - frame ≤ a ∧ a < sp1) (_hs : sp1 ≤ sp0) :
    ∀ x, sp1 ≤ x → x < sp0 → x ≠ a := by
  intro x h1 h2; omega

/-- 呼ぶ側の置き場全体(`push` の結果)が呼ばれる側のフレームへの書き込み(フレームの下)で変わらない:
`m'` がフレームの外(`[sp1 - frame, sp1)` の外)で `m` と同じなら、置き場は両方で同じ値を読む -/
theorem args_survive (m m' : Mem) (sp1 frame : Nat) (hf : ∀ x, x < sp1 - frame ∨ sp1 ≤ x → m' x = m x) (j : Nat) :
    m' (calleeAddr sp1 frame j) = m (calleeAddr sp1 frame j) := by
  apply hf; unfold calleeAddr; omega

/-! ## `norm_frame` の健全性(枠の大きさが違っても積み上げ引数は同じ番地)

`peep_validate.norm_frame` は `[x29, #o]`(`o ≥ F`)を `ARGBASE + (o - F)` 番に書き換える。promote は枠を大きく(保存の枠を足す)ので、
最適化の前後で `F` が違う。同じ呼び出し元(同じ `sp1`)の下では `x29 = sp1 - F` なので、積み上げ引数の絶対番地は `sp1 + (o - F)` で `F` によらない。
局所のスロット(`o < F`)は `sp1` より下で、どの積み上げ引数(`≥ sp1`)とも重ならない。 -/

/-- 積み上げ引数 `o ≥ F` の絶対番地は `sp1 + (o - F)` -/
theorem norm_addr (sp1 F o : Nat) (hF : F ≤ sp1) (ho : F ≤ o) : (sp1 - F) + o = sp1 + (o - F) := by omega

/-- 前後で枠が `Fa`・`Fb`、正規化後の番号が同じ(`oa - Fa = ob - Fb`)なら、絶対番地は同じ -/
theorem norm_agree (sp1 Fa Fb oa ob : Nat) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1) (hoa : Fa ≤ oa) (hob : Fb ≤ ob)
    (h : oa - Fa = ob - Fb) : (sp1 - Fa) + oa = (sp1 - Fb) + ob := by omega

/-- 局所のスロット(`o < F`)の絶対番地は `sp1` より下: 積み上げ引数(`≥ sp1`)とは重ならない -/
theorem local_below (sp1 F o : Nat) (hF : F ≤ sp1) (ho : o < F) : (sp1 - F) + o < sp1 := by omega

/-- 前後で局所のスロットの番地が違っても(`Fa ≠ Fb`)、局所と積み上げ引数は互いに素 -/
theorem local_ne_arg (sp1 F o Fb ob : Nat) (hF : F ≤ sp1) (hFb : Fb ≤ sp1) (ho : o < F) (hob : Fb ≤ ob) :
    (sp1 - F) + o ≠ (sp1 - Fb) + ob := by omega

/-- 検証側のスロット番号 `n`(局所なら `x29` からの相対 `o < F`、積み上げ引数なら `ARGBASE + (o - F)`)の絶対番地。
`F` は枠の大きさ、`sp1` は呼び出し直後の `sp`(`x29 = sp1 - F`) -/
def view (ARGBASE sp1 F n : Nat) : Nat := if n < ARGBASE then (sp1 - F) + n else sp1 + (n - ARGBASE)

/-- 番号から番地への対応は単射(局所は `sp1` より下、引数は `sp1` 以上。`F ≤ sp1`、局所の番号は `F` 未満) -/
theorem view_inj (ARGBASE sp1 F n m : Nat) (hF : F ≤ sp1) (hn : n < F ∨ ARGBASE ≤ n) (hm : m < F ∨ ARGBASE ≤ m)
    (hA : F ≤ ARGBASE) (h : view ARGBASE sp1 F n = view ARGBASE sp1 F m) : n = m := by
  unfold view at h; split at h <;> split at h <;> omega

/-- 引数の番号の番地は枠によらない: 前後で枠が違っても、同じ番号は同じ番地 -/
theorem view_arg (ARGBASE sp1 Fa Fb n : Nat) (hn : ARGBASE ≤ n) : view ARGBASE sp1 Fa n = view ARGBASE sp1 Fb n := by
  unfold view; split <;> first | omega | rfl

/-- 実際の記憶 `rm`(番地 → 語)を、検証側のスロット番号の記憶に見る: `absMem rm n = rm (view n)` -/
def absMem (ARGBASE sp1 F : Nat) (rm : Mem) : Nat → W := fun n => rm (view ARGBASE sp1 F n)

/-- 実際の記憶への書き込み(`x29` 相対のスロット `n`)は、スロット番号の記憶の書き込みに対応する(単射性があるので他の番号は変わらない) -/
theorem abs_store (ARGBASE sp1 F : Nat) (hF : F ≤ sp1) (hA : F ≤ ARGBASE) (rm : Mem) (n : Nat) (v : W)
    (hn : n < F ∨ ARGBASE ≤ n) (k : Nat) (hk : k < F ∨ ARGBASE ≤ k) :
    absMem ARGBASE sp1 F (store rm (view ARGBASE sp1 F n) v) k = if k = n then v else absMem ARGBASE sp1 F rm k := by
  unfold absMem store
  by_cases h : k = n
  · subst h; simp
  · have : view ARGBASE sp1 F k ≠ view ARGBASE sp1 F n := fun e => h (view_inj ARGBASE sp1 F k n hF hk hn hA e)
    simp [this, h]

/-- 前後で枠が違っても、引数の番号の記憶は同じ実際の記憶から同じ値に見える -/
theorem abs_arg_agree (ARGBASE sp1 Fa Fb : Nat) (rm : Mem) (n : Nat) (hn : ARGBASE ≤ n) :
    absMem ARGBASE sp1 Fa rm n = absMem ARGBASE sp1 Fb rm n := by
  unfold absMem; rw [view_arg ARGBASE sp1 Fa Fb n hn]

/-! ## `x29` 相対の実機の `ldr`・`str` と、スロット番号の機械 `fstep` の対応

実機側の状態は `FSt`(`m` が番地 → 語の実際の記憶、`r 29` が `x29`)。`ldr xd,[x29,#o]`・`str xa,[x29,#o]` を実機の意味で定義し、
`toAbs`(記憶をスロット番号の記憶に見る)越しに `fstep (.ldr d n)`・`fstep (.str a n)` と一致することを示す。 -/

/-- スロット番号 `n` の `x29` からのバイト差 `o`(局所は `n`、積み上げ引数は `n - ARGBASE + F`) -/
def slotOff (ARGBASE F n : Nat) : Nat := if n < ARGBASE then n else (n - ARGBASE) + F

/-- 実機の `ldr xd, [x29, #o]` -/
def realLdr (d o : Nat) (s : FSt) : FSt :=
  { s with pc := s.pc + 1, r := fun i => if i = d then s.m ((s.r 29).toNat + o) else s.r i }

/-- 実機の `str xa, [x29, #o]` -/
def realStr (a o : Nat) (s : FSt) : FSt :=
  { s with pc := s.pc + 1, m := fun x => if x = (s.r 29).toNat + o then s.r a else s.m x }

/-- 実機の状態をスロット番号の機械の状態に見る -/
def toAbs (ARGBASE sp1 F : Nat) (s : FSt) : FSt := { s with m := absMem ARGBASE sp1 F s.m }

theorem view_eq_x29 (ARGBASE sp1 F n : Nat) (hF : F ≤ sp1) (x29 : Nat) (h : x29 = sp1 - F) :
    view ARGBASE sp1 F n = x29 + slotOff ARGBASE F n := by
  unfold view slotOff; subst h; split <;> omega

/-- `ldr`: `x29 = sp1 - F` のとき、スロット番号の機械の `ldr xd,[n]` は実機の `ldr xd,[x29,#o]` と対応する -/
theorem ldr_sim (ARGBASE sp1 F d n : Nat) (hF : F ≤ sp1) (s : FSt) (h29 : (s.r 29).toNat = sp1 - F) :
    fstep (.ldr d n) (toAbs ARGBASE sp1 F s) = toAbs ARGBASE sp1 F (realLdr d (slotOff ARGBASE F n) s) := by
  have hv := view_eq_x29 ARGBASE sp1 F n hF _ h29
  simp only [fstep, FSt.set, toAbs, realLdr, absMem]
  rw [hv]

/-- `str`: 有効なスロット番号(局所 `< F` または引数 `≥ ARGBASE`)の記憶は一致する。ほかの成分は等しい -/
theorem str_sim (ARGBASE sp1 F a n : Nat) (hF : F ≤ sp1) (hA : F ≤ ARGBASE) (hn : n < F ∨ ARGBASE ≤ n)
    (s : FSt) (h29 : (s.r 29).toNat = sp1 - F) :
    (fstep (.str a n) (toAbs ARGBASE sp1 F s)).pc = (toAbs ARGBASE sp1 F (realStr a (slotOff ARGBASE F n) s)).pc ∧
    (fstep (.str a n) (toAbs ARGBASE sp1 F s)).r = (toAbs ARGBASE sp1 F (realStr a (slotOff ARGBASE F n) s)).r ∧
    ∀ k, (k < F ∨ ARGBASE ≤ k) →
      (fstep (.str a n) (toAbs ARGBASE sp1 F s)).m k = (toAbs ARGBASE sp1 F (realStr a (slotOff ARGBASE F n) s)).m k := by
  have hv := view_eq_x29 ARGBASE sp1 F n hF _ h29
  refine ⟨rfl, rfl, fun k hk => ?_⟩
  simp only [fstep, toAbs, realStr, absMem]
  rw [← hv]
  by_cases e : k = n
  · subst e; simp
  · have : view ARGBASE sp1 F k ≠ view ARGBASE sp1 F n := fun e' => e (view_inj ARGBASE sp1 F k n hF hk hn hA e')
    simp [e, this]

/-! ## 記憶を触らない命令(`ldr`・`str`・世界の命令・`call` 以外)

これらの `fstep` は `m` を読まず・書かないので、実機の状態でもスロット番号の機械でも同じ。 -/

/-- 記憶(`m`)を読み書きしない命令 -/
def pureI : FI → Bool
  | .ldr .. => false
  | .str .. => false
  | .pld .. => false
  | .pst .. => false
  | .pldx .. => false
  | .call .. => false
  | _ => true

theorem holds_m (c : FCond) (f : FSt) (g : Nat → W) : c.holds { f with m := g } = c.holds f := by
  cases c <;> rfl

theorem fstep_pure_m (i : FI) (h : pureI i = true) (s : FSt) (g : Nat → W) :
    fstep i { s with m := g } = { fstep i s with m := g } := by
  cases i with
  | bc c t =>
    have hh := holds_m c s g
    simp only [fstep, hh]
    by_cases hc : c.holds s = true <;> simp [hc]
  | csel d a b c =>
    have hh := holds_m c s g
    simp only [fstep, hh] <;> rfl
  | ccmp0 a c =>
    have hh := holds_m c s g
    simp only [fstep, hh]
    by_cases hc : c.holds s = true <;> simp [hc, FSt.flagsSub]
  | bvsC => simp only [fstep]; by_cases hv : s.v = true <;> simp [hv, FSt.set]
  | _ => first | (simp [pureI] at h; done) | rfl

theorem fstep_pure_keep (i : FI) (h : pureI i = true) (s : FSt) : (fstep i s).m = s.m := by
  cases i with
  | bc c t =>
    simp only [fstep]
    by_cases hc : c.holds s = true <;> simp [hc]
  | csel d a b c => simp only [fstep] <;> rfl
  | ccmp0 a c => simp only [fstep]; by_cases hc : c.holds s = true <;> simp [hc, FSt.flagsSub]
  | bvsC => simp only [fstep]; by_cases hv : s.v = true <;> simp [hv, FSt.set]
  | _ => first | (simp [pureI] at h; done) | rfl

/-- 記憶を触らない命令は `toAbs` と可換: `fstep i (toAbs s) = toAbs (fstep i s)` -/
theorem pure_sim (ARGBASE sp1 F : Nat) (i : FI) (h : pureI i = true) (s : FSt) :
    fstep i (toAbs ARGBASE sp1 F s) = toAbs ARGBASE sp1 F (fstep i s) := by
  unfold toAbs
  rw [fstep_pure_m i h, fstep_pure_keep i h]

/-! ## 世界の命令(`pld`・`pst`・`pldx`・`call`)

スロット番号の機械の世界の枠 `m WORLD` は、実機では 1 つの番地 `wa = view WORLD` の記憶として持つ。実機の意味は `fstep` の式の `s.m WORLD` を `s.m wa` に読み替えたもの。
`WORLD` も有効な番号(`ARGBASE ≤ WORLD`)とする。 -/

/-- 状態 `a`・`b` が、レジスタ・旗・`pc` と有効な番号の記憶で一致する -/
def AbsEq (ARGBASE F : Nat) (a b : FSt) : Prop :=
  a.pc = b.pc ∧ a.r = b.r ∧ a.n = b.n ∧ a.z = b.z ∧ a.c = b.c ∧ a.v = b.v ∧ a.iovf = b.iovf ∧ ∀ k, (k < F ∨ ARGBASE ≤ k) → a.m k = b.m k

/-- 世界の枠を番地 `wa` に置いた見方(`callmix` 用) -/
def wview (wa : Nat) (s : FSt) : FSt := { s with m := fun k => if k = WORLD then s.m wa else s.m k }

def realPld (d p sz wa : Nat) (s : FSt) : FSt :=
  { s with pc := s.pc + 1, r := fun i => if i = d then s.m wa * BitVec.ofNat 64 37 + s.r p * BitVec.ofNat 64 41 + BitVec.ofNat 64 sz else s.r i }

def realPldx (d p q sh sz wa : Nat) (s : FSt) : FSt :=
  { s with pc := s.pc + 1, r := fun i => if i = d then s.m wa * BitVec.ofNat 64 37 + (s.r p + s.r q * BitVec.ofNat 64 (2 ^ sh)) * BitVec.ofNat 64 41 + BitVec.ofNat 64 sz else s.r i }

def realPst (v p sz wa : Nat) (s : FSt) : FSt :=
  { s with pc := s.pc + 1, m := fun x => if x = wa then s.m wa * BitVec.ofNat 64 43 + s.r p * BitVec.ofNat 64 47 + s.r v * BitVec.ofNat 64 53 + BitVec.ofNat 64 sz else s.m x }

/-- 実機側の呼びの出力のもと: 神託の表の番地(番号 `ORC + …`)を番地の対応 `v` で読む -/
def callmixV (v : Nat → Nat) (id : Nat) (s : FSt) : W :=
  s.m (v (ORC + encO id (s.r 0) (s.r 1) (s.r 2) (s.r 3) (s.r 4) (s.r 5) (s.r 6) (s.r 7) (s.m WORLD)))

def realCall (id wa : Nat) (v : Nat → Nat) (s : FSt) : FSt :=
  let t : FSt := { s with pc := s.pc + 1, r := fun x => if x < 19 then callmixV v id (wview wa s) + BitVec.ofNat 64 x else s.r x }
  ({ t with m := fun k => if k = wa then callmixV v id (wview wa s) * BitVec.ofNat 64 31 + 1 else s.m k }).flagsSub 0 0

theorem pld_sim (ARGBASE sp1 F d p sz : Nat) (s : FSt) :
    AbsEq ARGBASE F (fstep (.pld d p sz) (toAbs ARGBASE sp1 F s)) (toAbs ARGBASE sp1 F (realPld d p sz (view ARGBASE sp1 F WORLD) s)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem pldx_sim (ARGBASE sp1 F d p q sh sz : Nat) (s : FSt) :
    AbsEq ARGBASE F (fstep (.pldx d p q sh sz) (toAbs ARGBASE sp1 F s)) (toAbs ARGBASE sp1 F (realPldx d p q sh sz (view ARGBASE sp1 F WORLD) s)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- 世界の枠の番地への書き込みは、番号 `WORLD` の書き込みに対応する -/
theorem abs_world_store (ARGBASE sp1 F : Nat) (hF : F ≤ sp1) (hA : F ≤ ARGBASE) (hW : ARGBASE ≤ WORLD)
    (m : Nat → W) (v : W) (k : Nat) (hk : k < F ∨ ARGBASE ≤ k) :
    absMem ARGBASE sp1 F (fun x => if x = view ARGBASE sp1 F WORLD then v else m x) k
      = if k = WORLD then v else absMem ARGBASE sp1 F m k := by
  unfold absMem
  by_cases e : k = WORLD
  · subst e; simp
  · have : view ARGBASE sp1 F k ≠ view ARGBASE sp1 F WORLD :=
      fun e' => e (view_inj ARGBASE sp1 F k WORLD hF hk (Or.inr hW) hA e')
    simp [e, this]

theorem pst_sim (ARGBASE sp1 F v p sz : Nat) (hF : F ≤ sp1) (hA : F ≤ ARGBASE) (hW : ARGBASE ≤ WORLD) (s : FSt) :
    AbsEq ARGBASE F (fstep (.pst v p sz) (toAbs ARGBASE sp1 F s)) (toAbs ARGBASE sp1 F (realPst v p sz (view ARGBASE sp1 F WORLD) s)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
  simp only [fstep, toAbs, realPst]
  rw [abs_world_store ARGBASE sp1 F hF hA hW _ _ k hk]
  by_cases e : k = WORLD
  · subst e; simp [absMem]
  · simp [e, absMem]

theorem callmix_abs (ARGBASE sp1 F id : Nat) (hW : ARGBASE ≤ WORLD) (s : FSt) :
    callmix id (toAbs ARGBASE sp1 F s) = callmixV (view ARGBASE sp1 F) id (wview (view ARGBASE sp1 F WORLD) s) := by
  have hw : (toAbs ARGBASE sp1 F s).m WORLD = s.m (view ARGBASE sp1 F WORLD) := rfl
  have hW' : ARGBASE ≤ 1000000 := hW
  have hv : ∀ n, ARGBASE ≤ n → view ARGBASE sp1 F n = sp1 + (n - ARGBASE) := fun n hn => by unfold view; simp; omega
  simp only [callmix, callmixV, toAbs, wview, absMem, FSt.mk.injEq]
  have hne : view ARGBASE sp1 F (ORC + encO id (s.r 0) (s.r 1) (s.r 2) (s.r 3) (s.r 4) (s.r 5) (s.r 6) (s.r 7) (s.m (view ARGBASE sp1 F WORLD))) ≠ WORLD := by
    rw [hv _ (by unfold ORC; omega)]; unfold ORC WORLD; omega
  simp [hne, hw]

theorem call_sim (ARGBASE sp1 F id : Nat) (hF : F ≤ sp1) (hA : F ≤ ARGBASE) (hW : ARGBASE ≤ WORLD) (s : FSt) :
    AbsEq ARGBASE F (fstep (.call id) (toAbs ARGBASE sp1 F s)) (toAbs ARGBASE sp1 F (realCall id (view ARGBASE sp1 F WORLD) (view ARGBASE sp1 F) s)) := by
  have hcmA := callmix_abs ARGBASE sp1 F id hW s
  simp only [toAbs] at hcmA
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
  · simp only [fstep, toAbs, realCall, FSt.flagsSub, hcmA]
  simp only [fstep, toAbs, realCall, FSt.flagsSub]
  rw [abs_world_store ARGBASE sp1 F hF hA hW _ _ k hk]
  by_cases e : k = WORLD
  · subst e; simp [absMem, wview, hcmA]
  · simp [e, absMem]

/-! ## 命令列の実行への持ち上げ(1): 一致 `AbsEq` を 1 命令で保つ -/

/-- 命令の読み書きするスロットの番号が有効(局所 `< F` か引数 `≥ ARGBASE`) -/
def slotsOK (ARGBASE F : Nat) : FI → Prop
  | .ldr _ n => n < F ∨ ARGBASE ≤ n
  | .str _ n => n < F ∨ ARGBASE ≤ n
  | _ => True

theorem AbsEq.symm {A F : Nat} {a b : FSt} (h : AbsEq A F a b) : AbsEq A F b a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h7⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h8.symm, fun k hk => (h7 k hk).symm⟩

theorem AbsEq.trans {A F : Nat} {a b c : FSt} (h : AbsEq A F a b) (h' : AbsEq A F b c) : AbsEq A F a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h7⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g8, g7⟩ := h'
  exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h8.trans g8, fun k hk => (h7 k hk).trans (g7 k hk)⟩

/-- `AbsEq` なら、`b` は `a` の記憶だけを取り替えたもの -/
theorem AbsEq.eta {A F : Nat} {a b : FSt} (h : AbsEq A F a b) : b = { a with m := b.m } := by
  obtain ⟨hp, hr, hn, hz, hc, hv, hi, _⟩ := h
  cases a; cases b
  simp only at hp hr hn hz hc hv hi ⊢
  subst hp hr hn hz hc hv hi
  rfl

/-- 記憶を触らない命令は `AbsEq` を保つ -/
theorem pure_congr (A F : Nat) (i : FI) (hi : pureI i = true) (a b : FSt) (h : AbsEq A F a b) :
    AbsEq A F (fstep i a) (fstep i b) := by
  have e := h.eta
  obtain ⟨hp, hr, hn, hz, hc, hv, hi', hm⟩ := h
  rw [e, fstep_pure_m i hi a b.m]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
  simp only [fstep_pure_keep i hi]
  exact hm k hk

/-- 記憶 `g` が `a` の記憶と有効な番号で一致するとき、`a` と `{a with m := g}` から 1 命令進めた状態は `AbsEq` -/
theorem fstep_congr_aux (A F : Nat) (hW : A ≤ WORLD) (i : FI) (hi : slotsOK A F i) (a : FSt) (g : Nat → W)
    (hm : ∀ k, (k < F ∨ A ≤ k) → a.m k = g k) :
    AbsEq A F (fstep i a) (fstep i { a with m := g }) := by
  by_cases hp : pureI i = true
  · have := pure_congr A F i hp a { a with m := g } ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩
    exact this
  · have hw : a.m WORLD = g WORLD := hm WORLD (Or.inr hW)
    cases i with
    | ldr d n =>
      have hn := hm n hi
      refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun k hk => hm k hk⟩
      simp only [fstep, FSt.set]
      rw [hn]
    | str x n =>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
      simp only [fstep]
      by_cases e : k = n <;> simp [e, hm k hk]
    | pld d p sz =>
      refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun k hk => hm k hk⟩
      simp only [fstep, FSt.set]
      rw [hw]
    | pldx d p q sh sz =>
      refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun k hk => hm k hk⟩
      simp only [fstep, FSt.set]
      rw [hw]
    | pst v p sz =>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
      simp only [fstep]
      by_cases e : k = WORLD <;> simp [e, hw, hm k hk]
    | call id =>
      have hcm : callmix id { a with m := g } = callmix id a := by
        simp only [callmix]; rw [hw]
        exact (hm _ (Or.inr (by have := hW; unfold WORLD at this; unfold ORC; omega))).symm
      simp only [fstep, FSt.flagsSub, hcm]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
      by_cases e : k = WORLD <;> simp [e, hm k hk]
    | _ => exact absurd (by simp [pureI]) hp

/-- 1 命令は `AbsEq` を保つ(読み書きするスロットが有効、`WORLD` も有効) -/
theorem fstep_congr (A F : Nat) (hW : A ≤ WORLD) (i : FI) (hi : slotsOK A F i) (a b : FSt) (h : AbsEq A F a b) :
    AbsEq A F (fstep i a) (fstep i b) := by
  have e := h.eta
  obtain ⟨_, _, _, _, _, _, _, hm⟩ := h
  rw [e]
  exact fstep_congr_aux A F hW i hi a b.m hm

/-! ## 命令列の実行への持ち上げ(2): 実機の 1 命令 `rfi`・1 項目 `rlstep` と実行 -/

/-- 実機の 1 命令(`x29` 相対の `ldr`/`str`・世界の枠の番地。ほかは `fstep` のまま) -/
def rfi (A sp1 F : Nat) : FI → FSt → FSt
  | .ldr d n, s => realLdr d (slotOff A F n) s
  | .str x n, s => realStr x (slotOff A F n) s
  | .pld d p sz, s => realPld d p sz (view A sp1 F WORLD) s
  | .pldx d p q sh sz, s => realPldx d p q sh sz (view A sp1 F WORLD) s
  | .pst v p sz, s => realPst v p sz (view A sp1 F WORLD) s
  | .call id, s => realCall id (view A sp1 F WORLD) (view A sp1 F) s
  | i, s => fstep i s

/-- `x29` を書かない命令 -/
def keep29 : FI → Prop
  | .ldr d _ => 29 ≠ d
  | .str .. => True
  | .pld d .. => 29 ≠ d
  | .pldx d .. => 29 ≠ d
  | .pst .. => True
  | .call .. => True
  | i => i.nb = true ∧ Loc.reg 29 ∉ i.wrL

theorem AbsEq.refl (A F : Nat) (a : FSt) : AbsEq A F a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem rfi_pure (A sp1 F : Nat) (i : FI) (h : pureI i = true) (s : FSt) : rfi A sp1 F i s = fstep i s := by
  cases i <;> first | (simp [pureI] at h; done) | rfl

theorem rfi_sim (A sp1 F : Nat) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (i : FI) (hs : slotsOK A F i)
    (s : FSt) (h29 : (s.r 29).toNat = sp1 - F) :
    AbsEq A F (fstep i (toAbs A sp1 F s)) (toAbs A sp1 F (rfi A sp1 F i s)) := by
  by_cases hp : pureI i = true
  · rw [rfi_pure A sp1 F i hp, pure_sim A sp1 F i hp]; exact AbsEq.refl A F _
  · cases i with
    | ldr d n => simp only [rfi]; rw [ldr_sim A sp1 F d n hF s h29]; exact AbsEq.refl A F _
    | str x n =>
      simp only [rfi]
      obtain ⟨h1, h2, h3⟩ := str_sim A sp1 F x n hF hA hs s h29
      exact ⟨h1, h2, rfl, rfl, rfl, rfl, rfl, h3⟩
    | pld d p sz => simp only [rfi]; exact pld_sim A sp1 F d p sz s
    | pldx d p q sh sz => simp only [rfi]; exact pldx_sim A sp1 F d p q sh sz s
    | pst v p sz => simp only [rfi]; exact pst_sim A sp1 F v p sz hF hA hW s
    | call id => simp only [rfi]; exact call_sim A sp1 F id hF hA hW s
    | _ => exact absurd (by simp [pureI]) hp

theorem rfi_r29 (A sp1 F : Nat) (i : FI) (hk : keep29 i) (s : FSt) : (rfi A sp1 F i s).r 29 = s.r 29 := by
  by_cases hp : pureI i = true
  · rw [rfi_pure A sp1 F i hp]
    have hk' : i.nb = true ∧ Loc.reg 29 ∉ i.wrL := by
      cases i <;> first | exact hk | exact absurd hp (by simp [pureI])
    have := fstep_frame i hk'.1 s (.reg 29) hk'.2
    simpa [FSt.get] using this
  · cases i with
    | ldr d n => have h' : 29 ≠ d := hk
                 simp [rfi, realLdr, h']
    | str x n => simp [rfi, realStr]
    | pld d p sz => have h' : 29 ≠ d := hk
                    simp [rfi, realPld, h']
    | pldx d p q sh sz => have h' : 29 ≠ d := hk
                          simp [rfi, realPldx, h']
    | pst v p sz => simp [rfi, realPst]
    | call id => simp [rfi, realCall, FSt.flagsSub]
    | _ => exact absurd (by simp [pureI]) hp

/-! ## 命令列の実行への持ち上げ(3): `rlstep` と `RHalts` -/

/-- 命令でない項目(ラベル・分岐)の 1 歩は、記憶を触らず、記憶の入れ替えと可換 -/
theorem lstep_nonins (P : List Item) (f : FSt) (g : Nat → W) (h : ∀ i, P[f.pc]? ≠ some (Item.ins i)) :
    lstep P { f with m := g } = { lstep P f with m := g } ∧ (lstep P f).m = f.m ∧ (lstep P f).r 29 = f.r 29 := by
  unfold lstep
  cases hP : P[f.pc]? with
  | none => simp [hP]
  | some it =>
    cases it with
    | ins i => exact absurd hP (h i)
    | lab l => simp [hP]
    | bcL c l => simp [hP, holds_m] <;> (try split) <;> (try simp)
    | bL l => simp [hP]
    | tbzL nz r b l => simp [hP] <;> (try split) <;> (try simp)
    | cbzL nz r l => simp [hP] <;> (try split) <;> (try simp)
    | ovL l => simp only [hP]; split <;> simp [FSt.ov, FSt.set]

/-- 実機の 1 項目 -/
def rlstep (A sp1 F : Nat) (P : List Item) (s : FSt) : FSt :=
  match P[s.pc]? with
  | some (.ins i) => rfi A sp1 F i s
  | _ => lstep P s

/-- 命令の項目は、読み書きするスロットが有効で `x29` を書かない -/
def PV (A F : Nat) (P : List Item) : Prop := ∀ (p : Nat) (i : FI), P[p]? = some (Item.ins i) → slotsOK A F i ∧ keep29 i

theorem rlstep_r29 (A sp1 F : Nat) (P : List Item) (hv : PV A F P) (s : FSt) : (rlstep A sp1 F P s).r 29 = s.r 29 := by
  unfold rlstep
  cases hP : P[s.pc]? with
  | none => simp [lstep, hP]
  | some it =>
    cases it with
    | ins i => exact rfi_r29 A sp1 F i (hv s.pc i hP).2 s
    | _ =>
      have hn : ∀ i, P[s.pc]? ≠ some (Item.ins i) := fun i e => by rw [hP] at e; cases e
      simp only [hP]
      exact (lstep_nonins P s s.m hn).2.2

theorem nonins_sim (A sp1 F : Nat) (P : List Item) (s a : FSt) (h : AbsEq A F a (toAbs A sp1 F s))
    (hn : ∀ i, P[s.pc]? ≠ some (Item.ins i)) : AbsEq A F (lstep P a) (toAbs A sp1 F (lstep P s)) := by
  have hpc : a.pc = s.pc := h.1
  have hna : ∀ i, P[a.pc]? ≠ some (Item.ins i) := fun i => by rw [hpc]; exact hn i
  have K : lstep P (toAbs A sp1 F s) = { lstep P a with m := (toAbs A sp1 F s).m } :=
    (congrArg (lstep P) h.eta).trans (lstep_nonins P a (toAbs A sp1 F s).m hna).1
  have K2 : lstep P (toAbs A sp1 F s) = toAbs A sp1 F (lstep P s) := by
    unfold toAbs
    rw [(lstep_nonins P s (absMem A sp1 F s.m) hn).1, (lstep_nonins P s s.m hn).2.1]
  have E : toAbs A sp1 F (lstep P s) = { lstep P a with m := (toAbs A sp1 F s).m } := K2.symm.trans K
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
  show (lstep P a).m k = (toAbs A sp1 F s).m k
  rw [(lstep_nonins P a (toAbs A sp1 F s).m hna).2.1]
  exact h.2.2.2.2.2.2.2 k hk

theorem rlstep_sim (A sp1 F : Nat) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (P : List Item) (hv : PV A F P)
    (s a : FSt) (h29 : (s.r 29).toNat = sp1 - F) (h : AbsEq A F a (toAbs A sp1 F s)) :
    AbsEq A F (lstep P a) (toAbs A sp1 F (rlstep A sp1 F P s)) := by
  have hpc : a.pc = s.pc := h.1
  cases hP : P[s.pc]? with
  | none =>
    have hn : ∀ i, P[s.pc]? ≠ some (Item.ins i) := fun i e => by rw [hP] at e; cases e
    have e2 : rlstep A sp1 F P s = lstep P s := by simp [rlstep, hP]
    rw [e2]; exact nonins_sim A sp1 F P s a h hn
  | some it =>
    cases it with
    | ins i =>
      have e1 : lstep P a = fstep i a := by simp [lstep, hpc, hP]
      have e2 : rlstep A sp1 F P s = rfi A sp1 F i s := by simp [rlstep, hP]
      rw [e1, e2]
      exact (fstep_congr A F hW i (hv s.pc i hP).1 a _ h).trans (rfi_sim A sp1 F hF hA hW i (hv s.pc i hP).1 s h29)
    | _ =>
      have hn : ∀ i, P[s.pc]? ≠ some (Item.ins i) := fun i e => by rw [hP] at e; cases e
      have e2 : rlstep A sp1 F P s = lstep P s := by simp [rlstep, hP]
      rw [e2]; exact nonins_sim A sp1 F P s a h hn

/-- 実機の実行(`pc` がプログラムの外に出たら終わり) -/
inductive RHalts (A sp1 F : Nat) (P : List Item) : FSt → FSt → Prop
  | stop (s : FSt) (h : P.length ≤ s.pc) : RHalts A sp1 F P s s
  | step (s t : FSt) (h : s.pc < P.length) : RHalts A sp1 F P (rlstep A sp1 F P s) t → RHalts A sp1 F P s t

/-- スロット番号の機械の実行 `Halts P a g` は、`a` に対応する実機の状態 `s` からの実機の実行に対応する -/
theorem halts_real (A sp1 F : Nat) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (P : List Item) (hv : PV A F P)
    (a g : FSt) (hh : Halts P a g) :
    ∀ s, (s.r 29).toNat = sp1 - F → AbsEq A F a (toAbs A sp1 F s) →
      ∃ t, RHalts A sp1 F P s t ∧ AbsEq A F g (toAbs A sp1 F t) := by
  induction hh with
  | stop f h =>
    intro s _ hs
    exact ⟨s, RHalts.stop s (by have := hs.1; simp [toAbs] at this; omega), hs⟩
  | step f f2 h _ ih =>
    intro s h29 hs
    have hsim := rlstep_sim A sp1 F hF hA hW P hv s f h29 hs
    have h29' : ((rlstep A sp1 F P s).r 29).toNat = sp1 - F := by rw [rlstep_r29 A sp1 F P hv s]; exact h29
    obtain ⟨t, ht, hg⟩ := ih (rlstep A sp1 F P s) h29' hsim
    have hlt : s.pc < P.length := by have := hs.1; simp [toAbs] at this; omega
    exact ⟨t, RHalts.step s t hlt ht, hg⟩

/-! ## promote の主定理を実機の状態で(枠の大きさが前後で違ってよい)

前 `P`(枠 `Fa`)と後 `Q`(枠 `Fb`)は同じ呼び出し元の下(同じ `sp1`)で、`x29` はそれぞれ `sp1 - Fa`・`sp1 - Fb`。
抽象の状態 `f`(スロット番号の記憶)が前後の実機の始状態 `sa`・`sb` の両方に `AbsEq` で対応するとき、
前の実行が抽象で止まるなら、前後の実機の実行はどちらも止まり、終了状態で `pc`・網でないレジスタ・網でない有効なスロット(絶対番地は `view` で枠ごとに別)が等しい。 -/

theorem promote_real (A sp1 Fa Fb : Nat) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1) (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0)
    (sa sb : FSt) (ha29 : (sa.r 29).toNat = sp1 - Fa) (hb29 : (sb.r 29).toNat = sp1 - Fb)
    (hfa : AbsEq A Fa f (toAbs A sp1 Fa sa)) (hfb : AbsEq A Fb f (toAbs A sp1 Fb sb)) :
    ∃ ta tb, RHalts A sp1 Fa P sa ta ∧ RHalts A sp1 Fb Q sb tb ∧
      ta.pc = tb.pc ∧
      (∀ x, Fresh ws (.reg x) = true → ta.r x = tb.r x) ∧
      (∀ n, (n < Fa ∨ A ≤ n) → (n < Fb ∨ A ≤ n) → Fresh ws (.mem n) = true → ta.m (view A sp1 Fa n) = tb.m (view A sp1 Fb n)) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → ta.r w.r = tb.r w.r) := by
  obtain ⟨g', hg', hpc, hfresh, hexit⟩ := promote_valid ws P Q hok f g hh hf
  obtain ⟨ta, hta, hga⟩ := halts_real A sp1 Fa hFa hAa hW P hvP f g hh sa ha29 hfa
  obtain ⟨tb, htb, hgb⟩ := halts_real A sp1 Fb hFb hAb hW Q hvQ f g' hg' sb hb29 hfb
  refine ⟨ta, tb, hta, htb, ?_, ?_, ?_, ?_⟩
  · have h1 : g.pc = ta.pc := hga.1
    have h2 : g'.pc = tb.pc := hgb.1
    omega
  · intro x hx
    have := hfresh (.reg x) hx
    have h1 : g.r x = ta.r x := congrFun hga.2.1 x
    have h2 : g'.r x = tb.r x := congrFun hgb.2.1 x
    simp only [FSt.get] at this
    rw [← h1, ← h2]; exact this
  · intro n hna hnb hx
    have := hfresh (.mem n) hx
    have h1 : g.m n = ta.m (view A sp1 Fa n) := hga.2.2.2.2.2.2.2 n hna
    have h2 : g'.m n = tb.m (view A sp1 Fb n) := hgb.2.2.2.2.2.2.2 n hnb
    simp only [FSt.get] at this
    rw [← h1, ← h2]; exact this
  · intro hp w hw hE
    have h1 : g.r w.r = ta.r w.r := congrFun hga.2.1 w.r
    have h2 : g'.r w.r = tb.r w.r := congrFun hgb.2.1 w.r
    rw [← h1, ← h2]; exact hexit hp w hw hE

/-! ## `PV` の検査器(Python が出す `decide +kernel` の文のための計算できる版) -/

def slotsOKb (A F : Nat) : FI → Bool
  | .ldr _ n => decide (n < F ∨ A ≤ n)
  | .str _ n => decide (n < F ∨ A ≤ n)
  | _ => true

def keep29b : FI → Bool
  | .ldr d _ => decide (29 ≠ d)
  | .str .. => true
  | .pld d .. => decide (29 ≠ d)
  | .pldx d .. => decide (29 ≠ d)
  | .pst .. => true
  | .call .. => true
  | i => i.nb && !(i.wrL.contains (Loc.reg 29))

def itemPVb (A F : Nat) : Item → Bool
  | .ins i => slotsOKb A F i && keep29b i
  | _ => true

/-- 命令の項目すべてを検査する -/
def pvCheck (A F : Nat) (P : List Item) : Bool := P.all (itemPVb A F)

theorem slotsOKb_sound (A F : Nat) (i : FI) (h : slotsOKb A F i = true) : slotsOK A F i := by
  cases i <;> simp_all [slotsOKb, slotsOK]

theorem keep29b_sound (i : FI) (h : keep29b i = true) : keep29 i := by
  cases i <;> simp_all [keep29b, keep29]

/-- 検査が通れば `PV`(`rlstep_sim`・`halts_real`・`promote_real` の前提) -/
theorem pvCheck_sound (A F : Nat) (P : List Item) (h : pvCheck A F P = true) : PV A F P := by
  intro p i hp
  unfold pvCheck at h
  have hm : Item.ins i ∈ P := List.mem_of_getElem? hp
  have := List.all_eq_true.mp h _ hm
  simp only [itemPVb, Bool.and_eq_true] at this
  exact ⟨slotsOKb_sound A F i this.1, keep29b_sound i this.2⟩

/-! ## 入口の `stp x29, x30, [sp, #-F]!` と `mov x29, sp`(`x29 = sp1 - F` の導出)

`sp` は `r 31`(語として持つ)。`sp1` は呼び出し直後の `sp`(入口の値)。 -/

/-- 入口の 2 命令 `stp x29, x30, [sp, #-F]!`・`mov x29, sp` の合成した働き -/
def prologue (F : Nat) (s : FSt) : FSt :=
  let sp' := s.r 31 - BitVec.ofNat 64 F
  { s with
    r := fun i => if i = 29 then sp' else if i = 31 then sp' else s.r i
    m := fun a => if a = sp'.toNat then s.r 29 else if a = sp'.toNat + 8 then s.r 30 else s.m a
    pc := s.pc }      -- 本体 `P` の `pc` は入口の 2 命令を数えない(本体は番号 0 から)

/-- 入口のあと `x29 = sp1 - F`(`F ≤ sp1`。語の幅で折り返さない) -/
theorem prologue_x29 (F : Nat) (s : FSt) (h : F ≤ (s.r 31).toNat) :
    ((prologue F s).r 29).toNat = (s.r 31).toNat - F := by
  have hF : F < 2 ^ 64 := Nat.lt_of_le_of_lt h (s.r 31).isLt
  simp only [prologue, if_true]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF]
  have := (s.r 31).isLt
  have h2 : 2 ^ 64 - F + (s.r 31).toNat = ((s.r 31).toNat - F) + 2 ^ 64 := by omega
  rw [h2, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- `promote_real` を入口の状態から言う: 前後とも入口の `sp` は同じ `sp1`、`x29` は入口の 2 命令で決まる -/
theorem promote_real_entry (A sp1 Fa Fb : Nat) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1) (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1)
    (hfa : AbsEq A Fa f (toAbs A sp1 Fa (prologue Fa ea))) (hfb : AbsEq A Fb f (toAbs A sp1 Fb (prologue Fb eb))) :
    ∃ ta tb, RHalts A sp1 Fa P (prologue Fa ea) ta ∧ RHalts A sp1 Fb Q (prologue Fb eb) tb ∧
      ta.pc = tb.pc ∧
      (∀ x, Fresh ws (.reg x) = true → ta.r x = tb.r x) ∧
      (∀ n, (n < Fa ∨ A ≤ n) → (n < Fb ∨ A ≤ n) → Fresh ws (.mem n) = true → ta.m (view A sp1 Fa n) = tb.m (view A sp1 Fb n)) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → ta.r w.r = tb.r w.r) :=
  promote_real A sp1 Fa Fb hFa hFb hAa hAb hW ws P Q hok hvP hvQ f g hh hf (prologue Fa ea) (prologue Fb eb)
    (by rw [prologue_x29 Fa ea (by omega), hea]) (by rw [prologue_x29 Fb eb (by omega), heb]) hfa hfb

/-! ## 出口 `mov sp, x29`・`ldp x29, x30, [sp], #F`: 本体が入口の保存領域と `x29` を壊さない

保存領域は `[sp1 - F, sp1 - F + 16)`(`x29`・`x30` の保存先)。本体の `str` は番号 16 以上(枠の局所は 16 から)、世界の枠は `sp1` 以上。
本体の途中で `sp` は動いてよい(呼び出しの前の `sub sp, sp, #N`)。出口は `mov sp, x29` で戻してから `ldp` する。 -/

/-- 保存領域(`str` の番号は 16 以上) -/
def noSave : FI → Prop
  | .str _ n => 16 ≤ n
  | _ => True

/-- 1 命令は、保存領域の 2 語(`a0`・`a0 + 8`、`a0 = sp1 - F`)を書き換えない -/
theorem rfi_saved (A sp1 F : Nat) (hF16 : 16 ≤ F) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (i : FI)
    (hn : noSave i) (s : FSt) (h29 : (s.r 29).toNat = sp1 - F) :
    (rfi A sp1 F i s).m (sp1 - F) = s.m (sp1 - F) ∧ (rfi A sp1 F i s).m (sp1 - F + 8) = s.m (sp1 - F + 8) := by
  by_cases hp : pureI i = true
  · rw [rfi_pure A sp1 F i hp, fstep_pure_keep i hp]; exact ⟨rfl, rfl⟩
  · cases i with
    | ldr d n => exact ⟨rfl, rfl⟩
    | str x n =>
      have h16 : 16 ≤ slotOff A F n := by unfold slotOff; split <;> first | omega | (have : 16 ≤ n := hn; omega)
      simp only [rfi, realStr, h29]
      constructor <;> (have : 16 ≤ slotOff A F n := h16; split <;> first | rfl | omega)
    | pld d p sz => exact ⟨rfl, rfl⟩
    | pldx d p q sh sz => exact ⟨rfl, rfl⟩
    | pst v p sz =>
      have hv : view A sp1 F WORLD = sp1 + (WORLD - A) := by unfold view; split <;> omega
      simp only [rfi, realPst, hv]
      constructor <;> (split <;> first | rfl | omega)
    | call id =>
      have hv : view A sp1 F WORLD = sp1 + (WORLD - A) := by unfold view; split <;> omega
      simp only [rfi, realCall, FSt.flagsSub, hv]
      constructor <;> (split <;> first | rfl | omega)
    | _ => exact absurd (by simp [pureI]) hp

/-- 命令の項目は、保存領域を壊さない -/
def PS (P : List Item) : Prop := ∀ (p : Nat) (i : FI), P[p]? = some (Item.ins i) → noSave i

/-- 実行中ずっと保たれるもの: `x29`・保存領域の 2 語 -/
def Inv (sp1 F : Nat) (x v0 v1 : W) (s : FSt) : Prop :=
  s.r 29 = x ∧ s.m (sp1 - F) = v0 ∧ s.m (sp1 - F + 8) = v1

theorem rlstep_inv (A sp1 F : Nat) (hF16 : 16 ≤ F) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (P : List Item)
    (hv : PV A F P) (hps : PS P) (x v0 v1 : W) (hx : x.toNat = sp1 - F) (s : FSt) (h : Inv sp1 F x v0 v1 s) :
    Inv sp1 F x v0 v1 (rlstep A sp1 F P s) := by
  obtain ⟨h29, hm0, hm1⟩ := h
  have e29 := rlstep_r29 A sp1 F P hv s
  refine ⟨by rw [e29]; exact h29, ?_, ?_⟩
  all_goals
    unfold rlstep
    cases hP : P[s.pc]? with
    | none =>
      have hn : ∀ i, P[s.pc]? ≠ some (Item.ins i) := fun i e => by rw [hP] at e; cases e
      have a1 := (lstep_nonins P s s.m hn).2.1
      simp only [hP]
      first | (rw [a1]; exact hm0) | (rw [a1]; exact hm1)
    | some it =>
      cases it with
      | ins i =>
        simp only [hP]
        have hk := hps s.pc i hP
        have hsv := rfi_saved A sp1 F hF16 hF hA hW i hk s (by rw [h29, hx])
        first | (rw [hsv.1]; exact hm0) | (rw [hsv.2]; exact hm1)
      | _ =>
        have hn : ∀ i, P[s.pc]? ≠ some (Item.ins i) := fun i e => by rw [hP] at e; cases e
        have a1 := (lstep_nonins P s s.m hn).2.1
        simp only [hP]
        first | (rw [a1]; exact hm0) | (rw [a1]; exact hm1)

theorem RHalts_inv (A sp1 F : Nat) (hF16 : 16 ≤ F) (hF : F ≤ sp1) (hA : F ≤ A) (hW : A ≤ WORLD) (P : List Item)
    (hv : PV A F P) (hps : PS P) (x v0 v1 : W) (hx : x.toNat = sp1 - F) {s t : FSt} (hr : RHalts A sp1 F P s t)
    (h : Inv sp1 F x v0 v1 s) : Inv sp1 F x v0 v1 t := by
  induction hr with
  | stop s _ => exact h
  | step s t _ _ ih => exact ih (rlstep_inv A sp1 F hF16 hF hA hW P hv hps x v0 v1 hx s h)

/-- 出口 `mov sp, x29`・`ldp x29, x30, [sp], #F` -/
def epilogue (F : Nat) (s : FSt) : FSt :=
  { s with
    r := fun i => if i = 29 then s.m (s.r 29).toNat else if i = 30 then s.m ((s.r 29).toNat + 8)
      else if i = 31 then s.r 29 + BitVec.ofNat 64 F else s.r i
    pc := s.pc + 3 }

/-- 入口 `ea` から本体を走らせて終わった状態 `t` に出口を行うと、`x29`・`x30`・`sp` は入口の値に戻る -/
theorem epilogue_restores (sp1 F : Nat) (hF : F ≤ sp1) (ea t : FSt) (hea : (ea.r 31).toNat = sp1)
    (hI : Inv sp1 F ((prologue F ea).r 29) (ea.r 29) (ea.r 30) t) :
    (epilogue F t).r 29 = ea.r 29 ∧ (epilogue F t).r 30 = ea.r 30 ∧ (epilogue F t).r 31 = ea.r 31 := by
  obtain ⟨h29, hm0, hm1⟩ := hI
  have hx : ((prologue F ea).r 29).toNat = sp1 - F := by rw [prologue_x29 F ea (by omega), hea]
  have ht : (t.r 29).toNat = sp1 - F := by rw [h29]; exact hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [epilogue, if_true, ht]; exact hm0
  · simp only [epilogue, ht]; simpa using hm1
  · simp only [epilogue, h29, prologue]
    simp only [if_neg (by decide : ¬ (31 = 29)), if_pos rfl]
    exact BitVec.sub_add_cancel _ _

def noSaveb : FI → Bool
  | .str _ n => decide (16 ≤ n)
  | _ => true

def itemPSb : Item → Bool
  | .ins i => noSaveb i
  | _ => true

def psCheck (P : List Item) : Bool := P.all itemPSb

theorem noSaveb_sound (i : FI) (h : noSaveb i = true) : noSave i := by
  cases i <;> simp_all [noSaveb, noSave]

/-- 検査が通れば `PS`(`RHalts_inv`・`epilogue_restores` の前提) -/
theorem psCheck_sound (P : List Item) (h : psCheck P = true) : PS P := by
  intro p i hp
  have hm : Item.ins i ∈ P := List.mem_of_getElem? hp
  have := List.all_eq_true.mp h _ hm
  simp only [itemPSb] at this
  exact noSaveb_sound i this

/-! ## 枠の大きさが前後で違うときの始状態: `x29`・`sp` を除いて等しい `Ev`

入口 `prologue F` は `x29`・`sp` を `sp1 - F` にするので、前後(`Fa ≠ Fb`)の実機の始状態は `x29`・`sp` が違う。
抽象の状態 `f` を `AbsEq` で両方に対応させるのは不可能(`AbsEq` はレジスタ全体の一致を求める)。
そこで `x29`・`sp` だけ違う抽象の状態 `fa`・`fb` を使う。本体が `x29`・`sp` を読む命令を、`sp` だけを書くものに限れば、
抽象の実行は `x29`・`sp` の値によらない(`Ev` を保つ)。 -/

/-- `x29`・`sp`(`r 29`・`r 31`)を除いて等しい -/
def Ev (a b : FSt) : Prop :=
  a.pc = b.pc ∧ (∀ x, x ≠ 29 → x ≠ 31 → a.r x = b.r x) ∧ a.n = b.n ∧ a.z = b.z ∧ a.c = b.c ∧ a.v = b.v ∧ a.iovf = b.iovf ∧ a.m = b.m

theorem Ev.refl (a : FSt) : Ev a a := ⟨rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Ev.get {a b : FSt} (h : Ev a b) (l : Loc) (h29 : l ≠ .reg 29) (h31 : l ≠ .reg 31) : a.get l = b.get l := by
  obtain ⟨_, hr, hn, hz, hc, hv, hi, hm⟩ := h
  cases l with
  | reg k => exact hr k (fun e => h29 (by rw [e])) (fun e => h31 (by rw [e]))
  | mem k => simp [FSt.get, hm]
  | fN => simp [FSt.get, hn]
  | fZ => simp [FSt.get, hz]
  | fC => simp [FSt.get, hc]
  | fV => simp [FSt.get, hv]
  | fI => simp [FSt.get, hi]

theorem Ev.of_get {a b : FSt} (hpc : a.pc = b.pc) (h : ∀ l, l ≠ .reg 29 → l ≠ .reg 31 → a.get l = b.get l) : Ev a b := by
  refine ⟨hpc, fun x h1 h2 => h (.reg x) (fun e => h1 (by injection e)) (fun e => h2 (by injection e)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h .fN (by simp) (by simp); simp only [FSt.get] at this; by_cases ha : a.n <;> by_cases hb : b.n <;> simp_all
  · have := h .fZ (by simp) (by simp); simp only [FSt.get] at this; by_cases ha : a.z <;> by_cases hb : b.z <;> simp_all
  · have := h .fC (by simp) (by simp); simp only [FSt.get] at this; by_cases ha : a.c <;> by_cases hb : b.c <;> simp_all
  · have := h .fV (by simp) (by simp); simp only [FSt.get] at this; by_cases ha : a.v <;> by_cases hb : b.v <;> simp_all
  · have := h .fI (by simp) (by simp); simp only [FSt.get] at this; by_cases ha : a.iovf <;> by_cases hb : b.iovf <;> simp_all
  · funext k; exact h (.mem k) (by simp) (by simp)

/-- `x29`・`sp` を読む命令は `sp` だけを書く(分岐でない) -/
def spOK (i : FI) : Prop :=
  i.nb = true ∧ ((Loc.reg 29 ∈ i.rdL ∨ Loc.reg 31 ∈ i.rdL) → ∀ l ∈ i.wrL, l = Loc.reg 31)

theorem fstep_Ev (i : FI) (hi : spOK i) (a b : FSt) (h : Ev a b) : Ev (fstep i a) (fstep i b) := by
  obtain ⟨hnb, hc⟩ := hi
  refine Ev.of_get (by rw [fstep_pc_nb i a hnb, fstep_pc_nb i b hnb, h.1]) (fun l h29 h31 => ?_)
  by_cases hw : l ∈ i.wrL
  · have hrd : Loc.reg 29 ∉ i.rdL ∧ Loc.reg 31 ∉ i.rdL := by
      constructor <;> intro hh
      · exact h31 (hc (Or.inl hh) l hw)
      · exact h31 (hc (Or.inr hh) l hw)
    apply fstep_reads i hnb a b (fun k _ => by rw [h.2.2.2.2.2.2.2]) _ l hw
    intro l' hl'
    exact h.get l' (fun e => hrd.1 (e ▸ hl')) (fun e => hrd.2 (e ▸ hl'))
  · rw [fstep_frame i hnb a l hw, fstep_frame i hnb b l hw]
    exact h.get l h29 h31

/-- 項目の条件: 命令は `spOK`、`tbz`/`cbz` は `x29`・`sp` を読まない -/
def itemSP : Item → Prop
  | .ins i => spOK i
  | .tbzL _ r _ _ => r ≠ 29 ∧ r ≠ 31
  | .cbzL _ r _ => r ≠ 29 ∧ r ≠ 31
  | _ => True

def SP (P : List Item) : Prop := ∀ (p : Nat) (it : Item), P[p]? = some it → itemSP it

theorem holds_Ev (c : FCond) (a b : FSt) (h : Ev a b) : c.holds a = c.holds b := by
  apply holds_congr
  intro l hl
  apply h.get l
  · intro e; rw [e] at hl; cases c <;> simp [FCond.rdL] at hl
  · intro e; rw [e] at hl; cases c <;> simp [FCond.rdL] at hl

theorem lstep_Ev (P : List Item) (hsp : SP P) (a b : FSt) (h : Ev a b) : Ev (lstep P a) (lstep P b) := by
  have hpc : a.pc = b.pc := h.1
  obtain ⟨_, hr, hn, hz, hc, hv, hi, hm⟩ := h
  have h' : Ev a b := ⟨hpc, hr, hn, hz, hc, hv, hi, hm⟩
  unfold lstep
  rw [← hpc]
  cases hP : P[a.pc]? with
  | none => exact h'
  | some it =>
    have hit := hsp a.pc it hP
    cases it with
    | ins i => exact fstep_Ev i hit a b h'
    | lab l => exact ⟨by simp [hpc], hr, hn, hz, hc, hv, hi, hm⟩
    | bcL c l =>
      have := holds_Ev c a b h'
      simp only [this]
      split <;> exact ⟨by simp [hpc], hr, hn, hz, hc, hv, hi, hm⟩
    | bL l => exact ⟨rfl, hr, hn, hz, hc, hv, hi, hm⟩
    | tbzL nz r bt l =>
      have e : a.r r = b.r r := hr r hit.1 hit.2
      simp only [e]
      split <;> exact ⟨rfl, hr, hn, hz, hc, hv, hi, hm⟩
    | cbzL nz r l =>
      have e : a.r r = b.r r := hr r hit.1 hit.2
      simp only [e]
      split <;> exact ⟨by simp [hpc], hr, hn, hz, hc, hv, hi, hm⟩
    | ovL l =>
      simp only []
      by_cases hh : a.v = true
      · rw [if_pos hh, if_pos (hv ▸ hh)]
        refine ⟨rfl, fun x h1 h2 => ?_, hn, hz, hc, hv, rfl, hm⟩
        simp only [FSt.ov, FSt.set]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact hr x h1 h2
      · rw [if_neg hh, if_neg (hv ▸ hh)]
        exact ⟨by simp [hpc], hr, hn, hz, hc, hv, hi, hm⟩

/-- 抽象の実行は `x29`・`sp` の値によらない -/
theorem Halts_Ev (P : List Item) (hsp : SP P) {a g : FSt} (hh : Halts P a g) :
    ∀ a', Ev a a' → ∃ g', Halts P a' g' ∧ Ev g g' := by
  induction hh with
  | stop f h => intro a' ha; exact ⟨a', Halts.stop a' (by rw [← ha.1]; exact h), ha⟩
  | step f f2 h _ ih =>
    intro a' ha
    obtain ⟨g', hg', hE⟩ := ih (lstep P a') (lstep_Ev P hsp f a' ha)
    exact ⟨g', Halts.step a' g' (by rw [← ha.1]; exact h) hg', hE⟩

/-- `promote_real` の、枠の大きさが前後で違ってよい版: 抽象の始状態は `x29`・`sp` を除いて `f` と等しい `fa`・`fb`(前後の実機の始状態にそれぞれ `AbsEq`)。
前後の列は `SP`(`x29`・`sp` を読む命令は `sp` だけを書く)を満たし、網のレジスタは `x29`・`sp` でない。 -/
theorem promote_real_ev (A sp1 Fa Fb : Nat) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1) (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (hspP : SP P) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0) (fa fb : FSt) (hEa : Ev f fa) (hEb : Ev f fb)
    (sa sb : FSt) (ha29 : (sa.r 29).toNat = sp1 - Fa) (hb29 : (sb.r 29).toNat = sp1 - Fb)
    (hfa : AbsEq A Fa fa (toAbs A sp1 Fa sa)) (hfb : AbsEq A Fb fb (toAbs A sp1 Fb sb)) :
    ∃ ta tb, RHalts A sp1 Fa P sa ta ∧ RHalts A sp1 Fb Q sb tb ∧
      ta.pc = tb.pc ∧
      (∀ x, x ≠ 29 → x ≠ 31 → Fresh ws (.reg x) = true → ta.r x = tb.r x) ∧
      (∀ n, (n < Fa ∨ A ≤ n) → (n < Fb ∨ A ≤ n) → Fresh ws (.mem n) = true → ta.m (view A sp1 Fa n) = tb.m (view A sp1 Fb n)) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → ta.r w.r = tb.r w.r) := by
  obtain ⟨g', hg', hpc, hfresh, hexit⟩ := promote_valid ws P Q hok f g hh hf
  obtain ⟨ga, hga, hEga⟩ := Halts_Ev P hspP hh fa hEa
  obtain ⟨gb, hgb, hEgb⟩ := Halts_Ev Q hspQ hg' fb hEb
  obtain ⟨ta, hta, hta'⟩ := halts_real A sp1 Fa hFa hAa hW P hvP fa ga hga sa ha29 hfa
  obtain ⟨tb, htb, htb'⟩ := halts_real A sp1 Fb hFb hAb hW Q hvQ fb gb hgb sb hb29 hfb
  refine ⟨ta, tb, hta, htb, ?_, ?_, ?_, ?_⟩
  · have h1 : ga.pc = ta.pc := hta'.1
    have h2 : gb.pc = tb.pc := htb'.1
    have e1 : g.pc = ga.pc := hEga.1
    have e2 : g'.pc = gb.pc := hEgb.1
    omega
  · intro x h29 h31 hx
    have := hfresh (.reg x) hx
    have h1 : ga.r x = ta.r x := congrFun hta'.2.1 x
    have h2 : gb.r x = tb.r x := congrFun htb'.2.1 x
    have e1 : g.r x = ga.r x := hEga.2.1 x h29 h31
    have e2 : g'.r x = gb.r x := hEgb.2.1 x h29 h31
    simp only [FSt.get] at this
    rw [← h1, ← h2, ← e1, ← e2]; exact this
  · intro n hna hnb hx
    have := hfresh (.mem n) hx
    have h1 : ga.m n = ta.m (view A sp1 Fa n) := hta'.2.2.2.2.2.2.2 n hna
    have h2 : gb.m n = tb.m (view A sp1 Fb n) := htb'.2.2.2.2.2.2.2 n hnb
    have e1 : g.m = ga.m := hEga.2.2.2.2.2.2.2
    have e2 : g'.m = gb.m := hEgb.2.2.2.2.2.2.2
    simp only [FSt.get] at this
    rw [← h1, ← h2, ← e1, ← e2]; exact this
  · intro hp w hw hE
    have h1 : ga.r w.r = ta.r w.r := congrFun hta'.2.1 w.r
    have h2 : gb.r w.r = tb.r w.r := congrFun htb'.2.1 w.r
    have e1 : g.r w.r = ga.r w.r := hEga.2.1 w.r (hws w hw).1 (hws w hw).2
    have e2 : g'.r w.r = gb.r w.r := hEgb.2.1 w.r (hws w hw).1 (hws w hw).2
    rw [← h1, ← h2, ← e1, ← e2]; exact hexit hp w hw hE

/-- `promote_real_ev` の入口版: 始状態は入口 2 命令(`prologue`)の後 -/
theorem promote_real_entry_ev (A sp1 Fa Fb : Nat) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1) (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (hspP : SP P) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0) (fa fb : FSt) (hEa : Ev f fa) (hEb : Ev f fb)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1)
    (hfa : AbsEq A Fa fa (toAbs A sp1 Fa (prologue Fa ea))) (hfb : AbsEq A Fb fb (toAbs A sp1 Fb (prologue Fb eb))) :
    ∃ ta tb, RHalts A sp1 Fa P (prologue Fa ea) ta ∧ RHalts A sp1 Fb Q (prologue Fb eb) tb ∧
      ta.pc = tb.pc ∧
      (∀ x, x ≠ 29 → x ≠ 31 → Fresh ws (.reg x) = true → ta.r x = tb.r x) ∧
      (∀ n, (n < Fa ∨ A ≤ n) → (n < Fb ∨ A ≤ n) → Fresh ws (.mem n) = true → ta.m (view A sp1 Fa n) = tb.m (view A sp1 Fb n)) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → ta.r w.r = tb.r w.r) :=
  promote_real_ev A sp1 Fa Fb hFa hFb hAa hAb hW ws P Q hok hvP hvQ hspP hspQ hws f g hh hf fa fb hEa hEb
    (prologue Fa ea) (prologue Fb eb)
    (by rw [prologue_x29 Fa ea (by omega), hea]) (by rw [prologue_x29 Fb eb (by omega), heb]) hfa hfb

def spOKb (i : FI) : Bool :=
  i.nb && (!(i.rdL.contains (Loc.reg 29) || i.rdL.contains (Loc.reg 31)) || i.wrL.all (fun l => decide (l = Loc.reg 31)))

def itemSPb : Item → Bool
  | .ins i => spOKb i
  | .tbzL _ r _ _ => decide (r ≠ 29) && decide (r ≠ 31)
  | .cbzL _ r _ => decide (r ≠ 29) && decide (r ≠ 31)
  | _ => true

def spCheck (P : List Item) : Bool := P.all itemSPb

theorem spOKb_sound (i : FI) (h : spOKb i = true) : spOK i := by
  simp only [spOKb, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hr l hl => ?_⟩
  rcases h.2 with h2 | h2
  · exfalso
    simp only [Bool.or_eq_false_iff] at h2
    rcases hr with hr | hr
    · have := List.contains_iff_mem.mpr hr; rw [h2.1] at this; cases this
    · have := List.contains_iff_mem.mpr hr; rw [h2.2] at this; cases this
  · exact of_decide_eq_true (List.all_eq_true.mp h2 l hl)

theorem spCheck_sound (P : List Item) (h : spCheck P = true) : SP P := by
  intro p it hp
  have hm : it ∈ P := List.mem_of_getElem? hp
  have := List.all_eq_true.mp h _ hm
  cases it with
  | ins i => exact spOKb_sound i this
  | tbzL nz r b l => simp only [itemSPb, Bool.and_eq_true, decide_eq_true_eq] at this; exact this
  | cbzL nz r l => simp only [itemSPb, Bool.and_eq_true, decide_eq_true_eq] at this; exact this
  | _ => trivial

/-! ## 入口の状態と抽象の始状態の対応(呼び出し規約)

呼び元の状態 `e`(入口の直前、`sp = sp1`)から、入口 2 命令の後 `prologue F e` の抽象の見え方(`toAbs`)に、`x29`・`sp` だけ差し替えた抽象の始状態 `entryAbs F f e` が `AbsEq` で対応する。
条件は呼び出し規約そのもの: 引数のスロット(番号 `≥ A`)の値は呼び元が `[sp1 + 8j]` に置いた語、レジスタ・旗は入口のまま、局所のスロットは入口の時点の記憶。
局所のスロットは枠の大きさ `F` ごとに別の番地なので、`Fa ≠ Fb` の両方に当てはまるのは、本体が初期化前の局所を読まないときだけ
(その検査 = 読む前に必ず書く、は未了。`hloc` が前提として残る)。 -/

def entryAbs (F : Nat) (f e : FSt) : FSt :=
  { f with r := fun i => if i = 29 then (prologue F e).r 29 else if i = 31 then (prologue F e).r 31 else f.r i }

theorem entry_ev (F : Nat) (f e : FSt) : Ev f (entryAbs F f e) :=
  ⟨rfl, fun x h1 h2 => by simp [entryAbs, h1, h2], rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem entry_absEq (A sp1 F : Nat) (hF16 : 16 ≤ F) (hF : F ≤ sp1) (hA : F ≤ A) (f e : FSt)
    (hea : (e.r 31).toNat = sp1) (hpc : f.pc = e.pc)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → f.r x = e.r x) (hn : f.n = e.n) (hz : f.z = e.z) (hc : f.c = e.c) (hv : f.v = e.v) (hi : f.iovf = e.iovf)
    (hargs : ∀ k, A ≤ k → f.m k = e.m (sp1 + (k - A)))
    (hloc : ∀ k, k < F → f.m k = (prologue F e).m (sp1 - F + k)) :
    AbsEq A F (entryAbs F f e) (toAbs A sp1 F (prologue F e)) := by
  have hsp : ((prologue F e).r 29).toNat = sp1 - F := by rw [prologue_x29 F e (by omega), hea]
  have hsp' : ((e.r 31 - BitVec.ofNat 64 F)).toNat = sp1 - F := by
    have := prologue_x29 F e (by omega)
    simp only [prologue, if_true] at this
    rw [this, hea]
  refine ⟨by simp [entryAbs, toAbs, prologue, hpc], ?_, hn, hz, hc, hv, by simp [entryAbs, toAbs, prologue, hi], ?_⟩
  · funext x
    by_cases h29 : x = 29
    · subst h29; simp [entryAbs, toAbs]
    · by_cases h31 : x = 31
      · subst h31; simp [entryAbs, toAbs]
      · simp [entryAbs, toAbs, prologue, h29, h31, hr x h29 h31]
  · intro k hk
    simp only [entryAbs, toAbs, absMem]
    rcases hk with hk | hk
    · rw [hloc k hk]; unfold view; split <;> first | rfl | (exfalso; omega)
    · have hv' : view A sp1 F k = sp1 + (k - A) := by unfold view; split <;> omega
      rw [hv', hargs k hk]
      simp only [prologue]
      have h1 : sp1 + (k - A) ≠ (e.r 31 - BitVec.ofNat 64 F).toNat := by rw [hsp']; omega
      have h2 : sp1 + (k - A) ≠ (e.r 31 - BitVec.ofNat 64 F).toNat + 8 := by rw [hsp']; omega
      rw [if_neg h1, if_neg h2]

/-! ## 局所スロットの確定代入(読む前に必ず書く)

局所スロット(番号 `< F`)の初期値は枠ごとに別の番地の「ごみ」。本体が初期化前の局所を読まなければ、実行はその値によらない。
証明書 `D`(`pc` ごとの「書き済みの番号」の集合、長さ `P.length + 1`、最後は出口)を Python が出し、Lean が整合を検査する。
`D[t]` は、`t` に来る全ての `p` について `D[p]` と `p` が書く番号の和に含まれる(必ず書き済み)。 -/

def slotRd : FI → List Nat
  | .ldr _ k => [k]
  | _ => []

def slotWr : FI → List Nat
  | .str _ k => [k]
  | _ => []

theorem cond_nomem (c : FCond) (k : Nat) : Loc.mem k ∉ c.rdL := by cases c <;> simp [FCond.rdL]

theorem rd_mem (i : FI) (k : Nat) (h : Loc.mem k ∈ i.rdL) : k ∈ slotRd i ∨ k = WORLD := by
  cases i <;> simp_all [FI.rdL, slotRd, cond_nomem]

theorem wr_mem (i : FI) (k : Nat) (h : k ∈ slotWr i) : Loc.mem k ∈ i.wrL := by
  cases i <;> simp_all [FI.wrL, slotWr]

def itemRd : Item → List Nat
  | .ins i => slotRd i
  | _ => []

def itemWr : Item → List Nat
  | .ins i => slotWr i
  | _ => []

def succs (P : List Item) (p : Nat) : Item → List Nat
  | .ins _ => [p + 1]
  | .lab _ => [p + 1]
  | .bcL _ l => [p + 1, lidx P l]
  | .bL l => [lidx P l]
  | .tbzL _ _ _ l => [p + 1, lidx P l]
  | .cbzL _ _ l => [p + 1, lidx P l]
  | .ovL l => [p + 1, lidx P l]

/-- 証明書の整合: 読む番号は引数(`≥ A`)か書き済み。後続 `t` の書き済みは、`p` の書き済み + `p` が書く番号に含まれる -/
def DAok (A : Nat) (P : List Item) (D : List (List Nat)) : Prop :=
  D.length = P.length + 1 ∧ ∀ (p : Nat) (it : Item), P[p]? = some it →
    (∀ k ∈ itemRd it, A ≤ k ∨ k ∈ D.getD p []) ∧
    ∀ t ∈ succs P p it, ∀ k ∈ D.getD (min t P.length) [], k ∈ D.getD p [] ∨ k ∈ itemWr it

/-- 2 つの抽象の状態の関係: レジスタ・旗・`pc` が等しく、引数と書き済みの番号の記憶が等しい -/
def DInv (A : Nat) (P : List Item) (D : List (List Nat)) (a b : FSt) : Prop :=
  a.pc = b.pc ∧ a.r = b.r ∧ a.n = b.n ∧ a.z = b.z ∧ a.c = b.c ∧ a.v = b.v ∧ a.iovf = b.iovf ∧
  ∀ k, (A ≤ k ∨ k ∈ D.getD (min a.pc P.length) []) → a.m k = b.m k

theorem DInv.ov {A : Nat} {P : List Item} {D : List (List Nat)} {g g' : FSt} (h : DInv A P D g g') :
    DInv A P D g.ov g'.ov := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, by simp [FSt.ov, FSt.set, h2], h3, h4, h5, h6, rfl, h8⟩

theorem fstep_DA (A : Nat) (hW : A ≤ WORLD) (i : FI) (hnb : i.nb = true) (Dp Dq : List Nat)
    (hrd : ∀ k ∈ slotRd i, A ≤ k ∨ k ∈ Dp) (hwr : ∀ k ∈ Dq, k ∈ Dp ∨ k ∈ slotWr i)
    (a b : FSt) (hpc : a.pc = b.pc) (hr : a.r = b.r) (hn : a.n = b.n) (hz : a.z = b.z) (hc : a.c = b.c) (hv : a.v = b.v) (hi : a.iovf = b.iovf)
    (hm : ∀ k, (A ≤ k ∨ k ∈ Dp) → a.m k = b.m k) :
    (fstep i a).pc = (fstep i b).pc ∧ (fstep i a).r = (fstep i b).r ∧ (fstep i a).n = (fstep i b).n ∧
    (fstep i a).z = (fstep i b).z ∧ (fstep i a).c = (fstep i b).c ∧ (fstep i a).v = (fstep i b).v ∧
    (fstep i a).iovf = (fstep i b).iovf ∧ ∀ k, (A ≤ k ∨ k ∈ Dq) → (fstep i a).m k = (fstep i b).m k := by
  -- 引数と書き済みの番号の `get` は一致
  have hag : ∀ l, (∀ k, l = Loc.mem k → A ≤ k ∨ k ∈ Dp) → a.get l = b.get l := by
    intro l hl
    cases l with
    | reg x => simp [FSt.get, hr]
    | mem k => simpa [FSt.get] using hm k (hl k rfl)
    | fN => simp [FSt.get, hn]
    | fZ => simp [FSt.get, hz]
    | fC => simp [FSt.get, hc]
    | fV => simp [FSt.get, hv]
    | fI => simp [FSt.get, hi]
  have hrdag : ∀ l ∈ i.rdL, a.get l = b.get l := by
    intro l hl
    apply hag
    intro k hk
    subst hk
    rcases rd_mem i k hl with h | h
    · exact hrd k h
    · left; rw [h]; exact hW
  have hall : ∀ l, (∀ k, l = Loc.mem k → A ≤ k ∨ k ∈ Dp ∨ k ∈ slotWr i) → (fstep i a).get l = (fstep i b).get l := by
    intro l hl
    by_cases hw : l ∈ i.wrL
    · exact fstep_reads i hnb a b (fun k hk => hm k (Or.inl (by have := hW; unfold WORLD at this; unfold ORC at hk; omega))) hrdag l hw
    · rw [fstep_frame i hnb a l hw, fstep_frame i hnb b l hw]
      apply hag
      intro k hk
      subst hk
      rcases hl k rfl with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (wr_mem i k h) hw
  refine ⟨by rw [fstep_pc_nb i a hnb, fstep_pc_nb i b hnb, hpc], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x; exact hall (.reg x) (fun k hk => by cases hk)
  · have := hall .fN (fun k hk => by cases hk); simp only [FSt.get] at this
    by_cases h1 : (fstep i a).n <;> by_cases h2 : (fstep i b).n <;> simp_all
  · have := hall .fZ (fun k hk => by cases hk); simp only [FSt.get] at this
    by_cases h1 : (fstep i a).z <;> by_cases h2 : (fstep i b).z <;> simp_all
  · have := hall .fC (fun k hk => by cases hk); simp only [FSt.get] at this
    by_cases h1 : (fstep i a).c <;> by_cases h2 : (fstep i b).c <;> simp_all
  · have := hall .fV (fun k hk => by cases hk); simp only [FSt.get] at this
    by_cases h1 : (fstep i a).v <;> by_cases h2 : (fstep i b).v <;> simp_all
  · have := hall .fI (fun k hk => by cases hk); simp only [FSt.get] at this
    by_cases h1 : (fstep i a).iovf <;> by_cases h2 : (fstep i b).iovf <;> simp_all
  · intro k hk
    have := hall (.mem k) (fun k' hk' => by
      injection hk' with e; subst e
      rcases hk with h | h
      · exact Or.inl h
      · rcases hwr k h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h'))
    simpa [FSt.get] using this

theorem holds_eq (c : FCond) (a b : FSt) (hn : a.n = b.n) (hz : a.z = b.z) (hc : a.c = b.c) (hv : a.v = b.v) :
    c.holds a = c.holds b := by
  cases c <;> simp [FCond.holds, hn, hz, hc, hv]

theorem lstep_DA (A : Nat) (hW : A ≤ WORLD) (P : List Item) (D : List (List Nat)) (hD : DAok A P D)
    (hnb : ∀ (p : Nat) (i : FI), P[p]? = some (Item.ins i) → i.nb = true)
    (a b : FSt) (h : DInv A P D a b) (hlt : a.pc < P.length) : DInv A P D (lstep P a) (lstep P b) := by
  obtain ⟨hpc, hr, hn, hz, hc, hv, hi, hm⟩ := h
  have hmin : min a.pc P.length = a.pc := Nat.min_eq_left (by omega)
  rw [hmin] at hm
  obtain ⟨it, hit⟩ : ∃ it, P[a.pc]? = some it := ⟨P[a.pc], by simp [hlt]⟩
  obtain ⟨hrd, hsu⟩ := hD.2 a.pc it hit
  have hit' : P[b.pc]? = some it := by rw [← hpc]; exact hit
  -- 項目が命令でないとき、`pc` を `t` にしただけの 2 状態は関係を保つ
  have fin : ∀ t, t ∈ succs P a.pc it → itemWr it = [] →
      DInv A P D { a with pc := t } { b with pc := t } := by
    intro t ht hw
    refine ⟨rfl, hr, hn, hz, hc, hv, hi, fun k hk => ?_⟩
    rcases hk with hk | hk
    · exact hm k (Or.inl hk)
    · rcases hsu t ht k hk with h1 | h1
      · exact hm k (Or.inr h1)
      · rw [hw] at h1; cases h1
  cases it with
  | ins i =>
    have hnbi := hnb a.pc i hit
    simp only [lstep, hit, hit']
    have hsu1 := hsu (a.pc + 1) (by simp [succs])
    have hf := fstep_DA A hW i hnbi (D.getD a.pc []) (D.getD (min (a.pc + 1) P.length) [])
      (fun k hk => hrd k hk) (fun k hk => by simpa [itemWr] using hsu1 k hk) a b hpc hr hn hz hc hv hi hm
    obtain ⟨f1, f2, f3, f4, f5, f6, f8, f7⟩ := hf
    refine ⟨f1, f2, f3, f4, f5, f6, f8, fun k hk => ?_⟩
    have e : (fstep i a).pc = a.pc + 1 := fstep_pc_nb i a hnbi
    rw [e] at hk
    exact f7 k hk
  | lab l => simp only [lstep, hit, hit']; rw [← hpc]; exact fin _ (by simp [succs]) rfl
  | bL l => simp only [lstep, hit, hit']; exact fin _ (by simp [succs]) rfl
  | bcL c l =>
    simp only [lstep, hit, hit', ← holds_eq c a b hn hz hc hv]
    rw [← hpc]
    split
    · exact fin _ (by simp [succs]) rfl
    · exact fin _ (by simp [succs]) rfl
  | tbzL nz r bt l =>
    have e : b.r r = a.r r := by rw [hr]
    simp only [lstep, hit, hit', e]
    rw [← hpc]
    split
    · exact fin _ (by simp [succs]) rfl
    · exact fin _ (by simp [succs]) rfl
  | cbzL nz r l =>
    have e : b.r r = a.r r := by rw [hr]
    simp only [lstep, hit, hit', e]
    rw [← hpc]
    split
    · exact fin _ (by simp [succs]) rfl
    · exact fin _ (by simp [succs]) rfl
  | ovL l =>
    simp only [lstep, hit, hit']
    rw [← hpc]
    by_cases hh : a.v = true
    · rw [if_pos hh, if_pos (hv ▸ hh)]
      exact (fin _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl).ov
    · rw [if_neg hh, if_neg (hv ▸ hh)]
      exact fin _ (List.mem_cons_self ..) rfl

/-- 確定代入の証明書があれば、局所の初期値だけが違う 2 つの始状態からの実行は、止まり方が同じで、
終わりの状態は レジスタ・旗・`pc`・引数・出口の書き済みの番号で等しい -/
theorem Halts_DA (A : Nat) (hW : A ≤ WORLD) (P : List Item) (D : List (List Nat)) (hD : DAok A P D)
    (hnb : ∀ (p : Nat) (i : FI), P[p]? = some (Item.ins i) → i.nb = true) {a g : FSt} (hh : Halts P a g) :
    ∀ b, DInv A P D a b → ∃ g', Halts P b g' ∧ DInv A P D g g' := by
  induction hh with
  | stop f h => intro b hb; exact ⟨b, Halts.stop b (by rw [← hb.1]; exact h), hb⟩
  | step f f2 h _ ih =>
    intro b hb
    obtain ⟨g', hg', hE⟩ := ih (lstep P b) (lstep_DA A hW P D hD hnb f b hb h)
    exact ⟨g', Halts.step b g' (by rw [← hb.1]; exact h) hg', hE⟩

theorem Halts_exit (P : List Item) {a g : FSt} (hh : Halts P a g) : P.length ≤ g.pc := by
  induction hh with
  | stop f h => exact h
  | step f f2 h _ ih => exact ih

/-- `promote_real_ev` の、後の列 `Q` の始状態の局所スロットが前と違ってよい版(確定代入の証明書 `DQ` つき)。
後の抽象の始状態 `fb` は、`f` と レジスタ・旗・`pc` が `x29`・`sp` を除いて等しく、引数が等しい(局所は何でもよい)。
結論の記憶の一致は、引数と `Q` の出口で書き済みの番号に限る。 -/
theorem promote_real_ev_da (A sp1 Fa Fb : Nat) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1) (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (hspP : SP P) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (p : Nat) (i : FI), Q[p]? = some (Item.ins i) → i.nb = true)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0) (fa fb : FSt) (hEa : Ev f fa)
    (hbpc : fb.pc = f.pc) (hbr : ∀ x, x ≠ 29 → x ≠ 31 → f.r x = fb.r x)
    (hbn : f.n = fb.n) (hbz : f.z = fb.z) (hbc : f.c = fb.c) (hbv : f.v = fb.v) (hbi : f.iovf = fb.iovf) (hbm : ∀ k, A ≤ k → f.m k = fb.m k)
    (sa sb : FSt) (ha29 : (sa.r 29).toNat = sp1 - Fa) (hb29 : (sb.r 29).toNat = sp1 - Fb)
    (hfa : AbsEq A Fa fa (toAbs A sp1 Fa sa)) (hfb : AbsEq A Fb fb (toAbs A sp1 Fb sb)) :
    ∃ ta tb, RHalts A sp1 Fa P sa ta ∧ RHalts A sp1 Fb Q sb tb ∧
      ta.pc = tb.pc ∧
      (∀ x, x ≠ 29 → x ≠ 31 → Fresh ws (.reg x) = true → ta.r x = tb.r x) ∧
      (∀ n, (n < Fa ∨ A ≤ n) → (n < Fb ∨ A ≤ n) → (A ≤ n ∨ n ∈ DQ.getD Q.length []) → Fresh ws (.mem n) = true →
        ta.m (view A sp1 Fa n) = tb.m (view A sp1 Fb n)) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → ta.r w.r = tb.r w.r) := by
  obtain ⟨g', hg', hpc, hfresh, hexit⟩ := promote_valid ws P Q hok f g hh hf
  obtain ⟨ga, hga, hEga⟩ := Halts_Ev P hspP hh fa hEa
  -- 後の列: まず `x29`・`sp` を `fb` のものに(`Ev`)、次に局所の記憶を `fb` のものに(`DInv`)
  let f' : FSt := { f with r := fb.r }
  have hEf' : Ev f f' := ⟨rfl, fun x h1 h2 => hbr x h1 h2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, hg1, hEg1⟩ := Halts_Ev Q hspQ hg' f' hEf'
  have hinv : DInv A Q DQ f' fb := by
    refine ⟨by simp [f', hbpc], rfl, hbn, hbz, hbc, hbv, hbi, fun k hk => ?_⟩
    have : min f'.pc Q.length = 0 := by simp [f', hf]
    rw [this, hDQ0] at hk
    rcases hk with hk | hk
    · exact hbm k hk
    · cases hk
  obtain ⟨gb, hgb, hDg⟩ := Halts_DA A hW Q DQ hDQ hnbQ hg1 fb hinv
  obtain ⟨ta, hta, hta'⟩ := halts_real A sp1 Fa hFa hAa hW P hvP fa ga hga sa ha29 hfa
  obtain ⟨tb, htb, htb'⟩ := halts_real A sp1 Fb hFb hAb hW Q hvQ fb gb hgb sb hb29 hfb
  have hex : Q.length ≤ g1.pc := Halts_exit Q hg1
  have hminq : min g1.pc Q.length = Q.length := Nat.min_eq_right hex
  refine ⟨ta, tb, hta, htb, ?_, ?_, ?_, ?_⟩
  · have h1 : ga.pc = ta.pc := hta'.1
    have h2 : gb.pc = tb.pc := htb'.1
    have e1 : g.pc = ga.pc := hEga.1
    have e2 : g'.pc = g1.pc := hEg1.1
    have e3 : g1.pc = gb.pc := hDg.1
    omega
  · intro x h29 h31 hx
    have := hfresh (.reg x) hx
    have h1 : ga.r x = ta.r x := congrFun hta'.2.1 x
    have h2 : gb.r x = tb.r x := congrFun htb'.2.1 x
    have e1 : g.r x = ga.r x := hEga.2.1 x h29 h31
    have e2 : g'.r x = g1.r x := hEg1.2.1 x h29 h31
    have e3 : g1.r x = gb.r x := congrFun hDg.2.1 x
    simp only [FSt.get] at this
    rw [← h1, ← h2, ← e1, ← e3, ← e2]; exact this
  · intro n hna hnb hq hx
    have := hfresh (.mem n) hx
    have h1 : ga.m n = ta.m (view A sp1 Fa n) := hta'.2.2.2.2.2.2.2 n hna
    have h2 : gb.m n = tb.m (view A sp1 Fb n) := htb'.2.2.2.2.2.2.2 n hnb
    have e1 : g.m = ga.m := hEga.2.2.2.2.2.2.2
    have e2 : g'.m = g1.m := hEg1.2.2.2.2.2.2.2
    have e3 : g1.m n = gb.m n := hDg.2.2.2.2.2.2.2 n (by rw [hminq]; exact hq)
    simp only [FSt.get] at this
    rw [← h1, ← h2, ← e1, ← e3, ← e2]; exact this
  · intro hp w hw hE
    have h1 : ga.r w.r = ta.r w.r := congrFun hta'.2.1 w.r
    have h2 : gb.r w.r = tb.r w.r := congrFun htb'.2.1 w.r
    have e1 : g.r w.r = ga.r w.r := hEga.2.1 w.r (hws w hw).1 (hws w hw).2
    have e2 : g'.r w.r = g1.r w.r := hEg1.2.1 w.r (hws w hw).1 (hws w hw).2
    have e3 : g1.r w.r = gb.r w.r := congrFun hDg.2.1 w.r
    rw [← h1, ← h2, ← e1, ← e3, ← e2]; exact hexit hp w hw hE

def daCheck (A : Nat) (P : List Item) (D : List (List Nat)) : Bool :=
  (D.length == P.length + 1) && (List.range P.length).all fun p =>
    match P[p]? with
    | none => true
    | some it =>
      (itemRd it).all (fun k => decide (A ≤ k) || (D.getD p []).contains k) &&
      (succs P p it).all fun t => (D.getD (min t P.length) []).all fun k => (D.getD p []).contains k || (itemWr it).contains k

theorem daCheck_sound (A : Nat) (P : List Item) (D : List (List Nat)) (h : daCheck A P D = true) : DAok A P D := by
  simp only [daCheck, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun p it hp => ?_⟩
  have hlt : p < P.length := (List.getElem?_eq_some_iff.mp hp).1
  have := List.all_eq_true.mp h.2 p (List.mem_range.mpr hlt)
  rw [hp] at this
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  exact ⟨fun k hk => this.1 k hk, fun t ht k hk => by
    rcases this.2 t ht k hk with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1⟩

/-- 入口の後の引数スロットは、呼び元の `[sp1 + 8j]` の語(`F` によらない) -/
theorem entry_arg (A sp1 F : Nat) (hF16 : 16 ≤ F) (hF : F ≤ sp1) (hA : F ≤ A) (e : FSt) (hea : (e.r 31).toNat = sp1)
    (k : Nat) (hk : A ≤ k) : (toAbs A sp1 F (prologue F e)).m k = e.m (sp1 + (k - A)) := by
  have hsp' : ((e.r 31 - BitVec.ofNat 64 F)).toNat = sp1 - F := by
    have := prologue_x29 F e (by omega)
    simp only [prologue, if_true] at this
    rw [this, hea]
  have hv' : view A sp1 F k = sp1 + (k - A) := by unfold view; split <;> omega
  simp only [toAbs, absMem, hv', prologue]
  have h1 : sp1 + (k - A) ≠ (e.r 31 - BitVec.ofNat 64 F).toNat := by rw [hsp']; omega
  have h2 : sp1 + (k - A) ≠ (e.r 31 - BitVec.ofNat 64 F).toNat + 8 := by rw [hsp']; omega
  rw [if_neg h1, if_neg h2]

/-- 呼ぶ側の出力引数領域 `out`(`SirZT` の `St.out`)と実機械のメモリの対応:
`out j` は実メモリの `[sp1 + 8j]` の語(語の添字で `sp1 + j`)。`n` 個の実引数が積まれている。 -/
def OutRel (out : Nat → W) (e : FSt) (sp1 n : Nat) : Prop := ∀ j < n, e.m (sp1 + j) = out j

/-- 入口の後の引数スロット `k ≥ A` は、`OutRel` の下で `out (k - A)`。 -/
theorem entry_out (A sp1 F : Nat) (hF16 : 16 ≤ F) (hF : F ≤ sp1) (hA : F ≤ A) (e : FSt) (hea : (e.r 31).toNat = sp1)
    (out : Nat → W) (n : Nat) (h : OutRel out e sp1 n) (k : Nat) (hk : A ≤ k) (hkn : k - A < n) :
    (toAbs A sp1 F (prologue F e)).m k = out (k - A) := by
  rw [entry_arg A sp1 F hF16 hF hA e hea k hk]; exact h _ hkn

/-- 呼ぶ側の 2 つの状態(最適化の前後)の積んだ引数が `out` と合い、`n` 語より先のメモリが同じなら、
`promote_function` の `hargs` が出る。 -/
theorem outrel_hargs (out : Nat → W) (ea eb : FSt) (sp1 n : Nat) (ha : OutRel out ea sp1 n) (hb : OutRel out eb sp1 n)
    (hrest : ∀ j, n ≤ j → ea.m (sp1 + j) = eb.m (sp1 + j)) : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j) := by
  intro j
  by_cases hj : j < n
  · rw [ha j hj, hb j hj]
  · exact hrest j (by omega)

/-- 関数 1 つの `promote`(前 `P`・枠 `Fa`、後 `Q`・枠 `Fb`)を、呼び元の状態 `ea`・`eb`(同じ `sp1`・同じ引数・同じレジスタ)から始めた実機の実行で。
局所スロットのごみは前後で違ってよい(`Q` は確定代入の証明書 `DQ`)。 -/
theorem promote_function (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (hspP : SP P) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (p : Nat) (i : FI), Q[p]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (g : FSt) (hh : Halts P (toAbs A sp1 Fa (prologue Fa ea)) g) :
    ∃ ta tb, RHalts A sp1 Fa P (prologue Fa ea) ta ∧ RHalts A sp1 Fb Q (prologue Fb eb) tb ∧
      ta.pc = tb.pc ∧
      (∀ x, x ≠ 29 → x ≠ 31 → Fresh ws (.reg x) = true → ta.r x = tb.r x) ∧
      (∀ n, (n < Fa ∨ A ≤ n) → (n < Fb ∨ A ≤ n) → (A ≤ n ∨ n ∈ DQ.getD Q.length []) → Fresh ws (.mem n) = true →
        ta.m (view A sp1 Fa n) = tb.m (view A sp1 Fb n)) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → ta.r w.r = tb.r w.r) := by
  have rx : ∀ F (e : FSt) x, x ≠ 29 → x ≠ 31 → (prologue F e).r x = e.r x := by
    intro F e x h1 h2; simp [prologue, h1, h2]
  refine promote_real_ev_da A sp1 Fa Fb hFa hFb hAa hAb hW ws P Q hok hvP hvQ hspP hspQ hws DQ hDQ hDQ0 hnbQ
    (toAbs A sp1 Fa (prologue Fa ea)) g hh (by simp [toAbs, prologue, hpa])
    (toAbs A sp1 Fa (prologue Fa ea)) (toAbs A sp1 Fb (prologue Fb eb)) (Ev.refl _)
    (by simp [toAbs, prologue, hpa, hpb]) (fun x h1 h2 => by simp only [toAbs]; rw [rx _ _ x h1 h2, rx _ _ x h1 h2]; exact hr x h1 h2)
    (by simp [toAbs, prologue, hn]) (by simp [toAbs, prologue, hz]) (by simp [toAbs, prologue, hc]) (by simp [toAbs, prologue, hv]) (by simp [toAbs, prologue, hio])
    (fun k hk => ?_) (prologue Fa ea) (prologue Fb eb)
    (by rw [prologue_x29 Fa ea (by omega), hea]) (by rw [prologue_x29 Fb eb (by omega), heb])
    (AbsEq.refl _ _ _) (AbsEq.refl _ _ _)
  rw [entry_arg A sp1 Fa hF16a hFa hAa ea hea k hk, entry_arg A sp1 Fb hF16b hFb hAb eb heb k hk]
  exact hargs (k - A)

/-- 実機の実行は決定的: 同じ状態から止まる状態は 1 つ -/
theorem RHalts_det (A sp1 F : Nat) (P : List Item) {s t t' : FSt} (h : RHalts A sp1 F P s t) (h' : RHalts A sp1 F P s t') :
    t = t' := by
  induction h with
  | stop s hs =>
    cases h' with
    | stop _ _ => rfl
    | step _ _ hlt _ => omega
  | step s t hlt _ ih =>
    cases h' with
    | stop _ hs => omega
    | step _ _ _ h2 => exact ih h2

/-- **値の橋(前 → 後)**: 前の `P` がスロット番号の機械で `g` に止まり `x0` が `v` なら、
後の `Q` も実機で止まり、`x0` が web の外(`Fresh`)である限り `x0` は同じ `v`。
`promote_function` の結論に `halts_real` と `RHalts_det` を合わせて、前の実行の値を後の実行に移す。 -/
theorem callee_transport (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (hspP : SP P) (hspQ : SP Q) (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31)
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (p : Nat) (i : FI), Q[p]? = some (Item.ins i) → i.nb = true)
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (g : FSt) (hh : Halts P (toAbs A sp1 Fa (prologue Fa ea)) g)
    (v : W) (hg0 : g.r 0 = v) (hfresh : Fresh ws (.reg 0) = true) :
    ∃ tb, RHalts A sp1 Fb Q (prologue Fb eb) tb ∧ tb.r 0 = v := by
  obtain ⟨ta, tb, hta, htb, _, hreg, _⟩ := promote_function A sp1 Fa Fb hF16a hF16b hFa hFb hAa hAb hW ws P Q hok hvP hvQ
    hspP hspQ hws DQ hDQ hDQ0 hnbQ ea eb hea heb hpa hpb hr hn hz hc hv hio hargs g hh
  have hsp' : ((prologue Fa ea).r 29).toNat = sp1 - Fa := by
    rw [prologue_x29 Fa ea (by omega), hea]
  obtain ⟨t', ht', hab⟩ := halts_real A sp1 Fa hFa hAa hW P hvP _ g hh (prologue Fa ea) hsp' (AbsEq.refl _ _ _)
  have hta' : ta = t' := RHalts_det A sp1 Fa P hta ht'
  subst hta'
  refine ⟨tb, htb, ?_⟩
  have h0 : ta.r 0 = tb.r 0 := hreg 0 (by omega) (by omega) hfresh
  rw [← h0, ← hg0]
  have := hab.2.1
  simp only [toAbs] at this
  exact (congrFun this 0).symm

/-! ## 食い違いを許すレジスタの集合 `T`(`mov x8, sp` など)

`Ev` を一般化する。`x29`・`sp` のほかに、集合 `T` のレジスタも食い違ってよい(`pc` ごとの証明書 `Tc`)。
`sp` を読んで `x8` に入れる命令は、`x8` を `T` に入れる。呼びは `x0〜x18` を書くので、次の呼びで `x8` は `T` から出る。
食い違うレジスタを読む命令は、書く先も食い違う(`T'` に入れる)か、書かない。旗・記憶・分岐の判定は食い違うレジスタを読まない。 -/

def regsOf (l : List Loc) : List Nat := l.filterMap fun | .reg k => some k | _ => none

/-- 命令の読むレジスタが、`x29`・`sp`・`T` でない(読んだ値は 2 つの状態で等しい) -/
def cleanRd (i : FI) (T : List Nat) : Bool :=
  (regsOf i.rdL).all fun k => !T.contains k && decide (k ≠ 29) && decide (k ≠ 31)

/-- 命令 `i` が `T`(前)・`T'`(後)で関係を保つ検査 -/
def insOKb (i : FI) (T T' : List Nat) : Bool :=
  i.nb && (i.wrL.all fun l => match l with
      | .reg d => decide (d = 29) || decide (d = 31) || T'.contains d || cleanRd i T
      | _ => cleanRd i T) &&
    T.all fun r => i.wrL.contains (Loc.reg r) || T'.contains r

/-- `x29`・`sp`・`T` を除いて等しい -/
def EvT (a b : FSt) (T : List Nat) : Prop :=
  a.pc = b.pc ∧ (∀ x, x ≠ 29 → x ≠ 31 → x ∉ T → a.r x = b.r x) ∧ a.n = b.n ∧ a.z = b.z ∧ a.c = b.c ∧ a.v = b.v ∧ a.iovf = b.iovf ∧ a.m = b.m

theorem EvT.get {a b : FSt} {T : List Nat} (h : EvT a b T) (l : Loc) (hl : ∀ k, l = Loc.reg k → k ≠ 29 ∧ k ≠ 31 ∧ k ∉ T) :
    a.get l = b.get l := by
  obtain ⟨_, hr, hn, hz, hc, hv, hi, hm⟩ := h
  cases l with
  | reg k => exact hr k (hl k rfl).1 (hl k rfl).2.1 (hl k rfl).2.2
  | mem k => simp [FSt.get, hm]
  | fN => simp [FSt.get, hn]
  | fZ => simp [FSt.get, hz]
  | fC => simp [FSt.get, hc]
  | fV => simp [FSt.get, hv]
  | fI => simp [FSt.get, hi]

theorem EvT.of_get {a b : FSt} {T : List Nat} (hpc : a.pc = b.pc)
    (h : ∀ l, (∀ k, l = Loc.reg k → k ≠ 29 ∧ k ≠ 31 ∧ k ∉ T) → a.get l = b.get l) : EvT a b T := by
  refine ⟨hpc, fun x h1 h2 h3 => h (.reg x) (fun k hk => by injection hk with e; subst e; exact ⟨h1, h2, h3⟩), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h .fN (fun k hk => by cases hk); simp only [FSt.get] at this; by_cases ha : a.n <;> by_cases hb : b.n <;> simp_all
  · have := h .fZ (fun k hk => by cases hk); simp only [FSt.get] at this; by_cases ha : a.z <;> by_cases hb : b.z <;> simp_all
  · have := h .fC (fun k hk => by cases hk); simp only [FSt.get] at this; by_cases ha : a.c <;> by_cases hb : b.c <;> simp_all
  · have := h .fV (fun k hk => by cases hk); simp only [FSt.get] at this; by_cases ha : a.v <;> by_cases hb : b.v <;> simp_all
  · have := h .fI (fun k hk => by cases hk); simp only [FSt.get] at this; by_cases ha : a.iovf <;> by_cases hb : b.iovf <;> simp_all
  · funext k; exact h (.mem k) (fun k' hk => by cases hk)

theorem fstep_EvT (i : FI) (T T' : List Nat) (hi : insOKb i T T' = true) (a b : FSt) (h : EvT a b T) :
    EvT (fstep i a) (fstep i b) T' := by
  simp only [insOKb, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨⟨hnb, hw⟩, hc'⟩ := hi
  have hc : ∀ r ∈ T, Loc.reg r ∈ i.wrL ∨ r ∈ T' := fun r hr => by
    have := hc' r hr
    simpa [Bool.or_eq_true, List.contains_iff_mem] using this
  have hclean : cleanRd i T = true → ∀ l ∈ i.rdL, a.get l = b.get l := by
    intro hcl l hl
    apply h.get
    intro k hk; subst hk
    simp only [cleanRd, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcl
    have := hcl k (by simp only [regsOf, List.mem_filterMap]; exact ⟨_, hl, rfl⟩)
    exact ⟨this.1.2, this.2, by intro hh; have := this.1.1; simp_all⟩
  refine EvT.of_get (by rw [fstep_pc_nb i a hnb, fstep_pc_nb i b hnb, h.1]) (fun l hl => ?_)
  by_cases hwl : l ∈ i.wrL
  · apply fstep_reads i hnb a b (fun k _ => by rw [h.2.2.2.2.2.2.2]) _ l hwl
    cases l with
    | reg d =>
      have hd := hl d rfl
      have this : (decide (d = 29) || decide (d = 31) || T'.contains d || cleanRd i T) = true := hw _ hwl
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
      rcases this with ((h1 | h1) | h1) | h1
      · exact absurd h1 hd.1
      · exact absurd h1 hd.2.1
      · exact absurd h1 hd.2.2
      · exact hclean h1
    | mem k =>
      have this : cleanRd i T = true := hw _ hwl
      exact hclean this
    | fN => exact hclean (hw _ hwl)
    | fZ => exact hclean (hw _ hwl)
    | fC => exact hclean (hw _ hwl)
    | fV => exact hclean (hw _ hwl)
    | fI => exact hclean (hw _ hwl)
  · rw [fstep_frame i hnb a l hwl, fstep_frame i hnb b l hwl]
    apply h.get
    intro k hk; subst hk
    obtain ⟨h1, h2, h3⟩ := hl k rfl
    refine ⟨h1, h2, fun hT => ?_⟩
    rcases hc k hT with h4 | h4
    · exact hwl h4
    · exact h3 h4

def tcRd (Tc : List (List Nat)) (p : Nat) (n : Nat) : Item → Prop
  | .ins i => insOKb i (Tc.getD p []) (Tc.getD (min (p + 1) n) []) = true
  | .tbzL _ r _ _ => r ≠ 29 ∧ r ≠ 31 ∧ r ∉ Tc.getD p []
  | .cbzL _ r _ => r ≠ 29 ∧ r ≠ 31 ∧ r ∉ Tc.getD p []
  | _ => True

def tcSub (P : List Item) (Tc : List (List Nat)) (p : Nat) : Item → Prop
  | .ins _ => True
  | it => ∀ t ∈ succs P p it, ∀ x ∈ Tc.getD p [], x ∈ Tc.getD (min t P.length) []

/-- 食い違いレジスタの証明書の整合(長さ `P.length + 1`、最後が出口) -/
def TcOK (P : List Item) (Tc : List (List Nat)) : Prop :=
  Tc.length = P.length + 1 ∧ ∀ (p : Nat) (it : Item), P[p]? = some it → tcRd Tc p P.length it ∧ tcSub P Tc p it

theorem lstep_EvT (P : List Item) (Tc : List (List Nat)) (hT : TcOK P Tc) (a b : FSt)
    (h : EvT a b (Tc.getD (min a.pc P.length) [])) (hlt : a.pc < P.length) :
    EvT (lstep P a) (lstep P b) (Tc.getD (min (lstep P a).pc P.length) []) := by
  have hpc : a.pc = b.pc := h.1
  have hmin : min a.pc P.length = a.pc := Nat.min_eq_left (by omega)
  rw [hmin] at h
  obtain ⟨it, hit⟩ : ∃ it, P[a.pc]? = some it := ⟨P[a.pc], by simp [hlt]⟩
  obtain ⟨hrd, hsub⟩ := hT.2 a.pc it hit
  have hit' : P[b.pc]? = some it := by rw [← hpc]; exact hit
  obtain ⟨_, hr, hn, hz, hc, hv, hi, hm⟩ := h
  have h' : EvT a b (Tc.getD a.pc []) := ⟨hpc, hr, hn, hz, hc, hv, hi, hm⟩
  -- pc だけ変える場合
  have fin : ∀ t, (∀ x ∈ Tc.getD a.pc [], x ∈ Tc.getD (min t P.length) []) →
      EvT { a with pc := t } { b with pc := t } (Tc.getD (min t P.length) []) := by
    intro t ht
    exact ⟨rfl, fun x h1 h2 h3 => hr x h1 h2 (fun hh => h3 (ht x hh)), hn, hz, hc, hv, hi, hm⟩
  cases it with
  | ins i =>
    simp only [lstep, hit, hit']
    have hrd' : insOKb i (Tc.getD a.pc []) (Tc.getD (min (a.pc + 1) P.length) []) = true := hrd
    have hf := fstep_EvT i _ _ hrd' a b h'
    have hnb : i.nb = true := by simp only [insOKb, Bool.and_eq_true] at hrd'; exact hrd'.1.1
    have e : (fstep i a).pc = a.pc + 1 := fstep_pc_nb i a hnb
    rw [e]
    exact hf
  | lab l =>
    simp only [lstep, hit, hit']; rw [← hpc]
    exact fin _ (fun x hx => hsub (a.pc + 1) (by simp [succs]) x hx)
  | bL l =>
    simp only [lstep, hit, hit']
    exact fin _ (fun x hx => hsub _ (by simp [succs]) x hx)
  | bcL c l =>
    simp only [lstep, hit, hit', ← holds_eq c a b hn hz hc hv]
    rw [← hpc]
    split
    · exact fin _ (fun x hx => hsub _ (by simp [succs]) x hx)
    · exact fin _ (fun x hx => hsub _ (by simp [succs]) x hx)
  | tbzL nz r bt l =>
    have e : b.r r = a.r r := (hr r hrd.1 hrd.2.1 hrd.2.2).symm
    simp only [lstep, hit, hit', e]
    rw [← hpc]
    split
    · exact fin _ (fun x hx => hsub _ (by simp [succs]) x hx)
    · exact fin _ (fun x hx => hsub _ (by simp [succs]) x hx)
  | cbzL nz r l =>
    have e : b.r r = a.r r := (hr r hrd.1 hrd.2.1 hrd.2.2).symm
    simp only [lstep, hit, hit', e]
    rw [← hpc]
    split
    · exact fin _ (fun x hx => hsub _ (by simp [succs]) x hx)
    · exact fin _ (fun x hx => hsub _ (by simp [succs]) x hx)
  | ovL l =>
    simp only [lstep, hit, hit']
    rw [← hpc]
    by_cases hh : a.v = true
    · rw [if_pos hh, if_pos (hv ▸ hh)]
      have e := fin (lidx P l) (fun x hx => hsub _ (by simp [succs]) x hx)
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
      refine ⟨e1, fun x h1 h2 h3 => ?_, e3, e4, e5, e6, rfl, e8⟩
      have := e2 x h1 h2 h3
      simp only [FSt.ov, FSt.set] at this ⊢
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact this
    · rw [if_neg hh, if_neg (hv ▸ hh)]
      exact fin _ (fun x hx => hsub _ (by simp [succs]) x hx)

theorem Halts_EvT (P : List Item) (Tc : List (List Nat)) (hT : TcOK P Tc) {a g : FSt} (hh : Halts P a g) :
    ∀ b, EvT a b (Tc.getD (min a.pc P.length) []) →
      ∃ g', Halts P b g' ∧ EvT g g' (Tc.getD (min g.pc P.length) []) := by
  induction hh with
  | stop f h => intro b hb; exact ⟨b, Halts.stop b (by rw [← hb.1]; exact h), hb⟩
  | step f f2 h _ ih =>
    intro b hb
    obtain ⟨g', hg', hE⟩ := ih (lstep P b) (lstep_EvT P Tc hT f b hb h)
    exact ⟨g', Halts.step b g' (by rw [← hb.1]; exact h) hg', hE⟩

/-- `promote_real_ev_da` の、`mov x8, sp` など `sp` を読む命令を許す版: `SP` のかわりに食い違いレジスタの証明書 `TP`・`TQ`
(`TcOK`)を使う。結論のレジスタの一致は、出口で食い違いうるレジスタを除く。 -/
theorem promote_real_evt (A sp1 Fa Fb : Nat) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1) (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (TP TQ : List (List Nat)) (hTP : TcOK P TP) (hTQ : TcOK Q TQ)
    (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31 ∧ w.r ∉ TP.getD P.length [] ∧ w.r ∉ TQ.getD Q.length [])
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (hnbQ : ∀ (p : Nat) (i : FI), Q[p]? = some (Item.ins i) → i.nb = true)
    (f g : FSt) (hh : Halts P f g) (hf : f.pc = 0) (fa fb : FSt) (hEa : EvT f fa (TP.getD 0 []))
    (hbpc : fb.pc = f.pc) (hbr : ∀ x, x ≠ 29 → x ≠ 31 → f.r x = fb.r x)
    (hbn : f.n = fb.n) (hbz : f.z = fb.z) (hbc : f.c = fb.c) (hbv : f.v = fb.v) (hbi : f.iovf = fb.iovf) (hbm : ∀ k, A ≤ k → f.m k = fb.m k)
    (sa sb : FSt) (ha29 : (sa.r 29).toNat = sp1 - Fa) (hb29 : (sb.r 29).toNat = sp1 - Fb)
    (hfa : AbsEq A Fa fa (toAbs A sp1 Fa sa)) (hfb : AbsEq A Fb fb (toAbs A sp1 Fb sb)) :
    ∃ ta tb, RHalts A sp1 Fa P sa ta ∧ RHalts A sp1 Fb Q sb tb ∧
      ta.pc = tb.pc ∧
      (∀ x, x ≠ 29 → x ≠ 31 → x ∉ TP.getD P.length [] → x ∉ TQ.getD Q.length [] → Fresh ws (.reg x) = true → ta.r x = tb.r x) ∧
      (∀ n, (n < Fa ∨ A ≤ n) → (n < Fb ∨ A ≤ n) → (A ≤ n ∨ n ∈ DQ.getD Q.length []) → Fresh ws (.mem n) = true →
        ta.m (view A sp1 Fa n) = tb.m (view A sp1 Fb n)) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → ta.r w.r = tb.r w.r) := by
  obtain ⟨g', hg', hpc, hfresh, hexit⟩ := promote_valid ws P Q hok f g hh hf
  have hfa' : EvT f fa (TP.getD (min f.pc P.length) []) := by
    have : min f.pc P.length = 0 := by simp [hf]
    rw [this]; exact hEa
  obtain ⟨ga, hga, hEga⟩ := Halts_EvT P TP hTP hh fa hfa'
  let f' : FSt := { f with r := fb.r }
  have hEf' : EvT f f' (TQ.getD (min f.pc Q.length) []) :=
    ⟨rfl, fun x h1 h2 _ => hbr x h1 h2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, hg1, hEg1⟩ := Halts_EvT Q TQ hTQ hg' f' hEf'
  have hinv : DInv A Q DQ f' fb := by
    refine ⟨by simp [f', hbpc], rfl, hbn, hbz, hbc, hbv, hbi, fun k hk => ?_⟩
    have : min f'.pc Q.length = 0 := by simp [f', hf]
    rw [this, hDQ0] at hk
    rcases hk with hk | hk
    · exact hbm k hk
    · cases hk
  obtain ⟨gb, hgb, hDg⟩ := Halts_DA A hW Q DQ hDQ hnbQ hg1 fb hinv
  obtain ⟨ta, hta, hta'⟩ := halts_real A sp1 Fa hFa hAa hW P hvP fa ga hga sa ha29 hfa
  obtain ⟨tb, htb, htb'⟩ := halts_real A sp1 Fb hFb hAb hW Q hvQ fb gb hgb sb hb29 hfb
  have hexP : P.length ≤ g.pc := Halts_exit P hh
  have hexQ : Q.length ≤ g'.pc := Halts_exit Q hg'
  have hex : Q.length ≤ g1.pc := Halts_exit Q hg1
  have hminq : min g1.pc Q.length = Q.length := Nat.min_eq_right hex
  have hminP : min g.pc P.length = P.length := Nat.min_eq_right hexP
  have hminQ' : min g'.pc Q.length = Q.length := Nat.min_eq_right hexQ
  rw [hminP] at hEga
  rw [hminQ'] at hEg1
  refine ⟨ta, tb, hta, htb, ?_, ?_, ?_, ?_⟩
  · have h1 : ga.pc = ta.pc := hta'.1
    have h2 : gb.pc = tb.pc := htb'.1
    have e1 : g.pc = ga.pc := hEga.1
    have e2 : g'.pc = g1.pc := hEg1.1
    have e3 : g1.pc = gb.pc := hDg.1
    omega
  · intro x h29 h31 hxP hxQ hx
    have := hfresh (.reg x) hx
    have h1 : ga.r x = ta.r x := congrFun hta'.2.1 x
    have h2 : gb.r x = tb.r x := congrFun htb'.2.1 x
    have e1 : g.r x = ga.r x := hEga.2.1 x h29 h31 hxP
    have e2 : g'.r x = g1.r x := hEg1.2.1 x h29 h31 hxQ
    have e3 : g1.r x = gb.r x := congrFun hDg.2.1 x
    simp only [FSt.get] at this
    rw [← h1, ← h2, ← e1, ← e3, ← e2]; exact this
  · intro n hna hnb hq hx
    have := hfresh (.mem n) hx
    have h1 : ga.m n = ta.m (view A sp1 Fa n) := hta'.2.2.2.2.2.2.2 n hna
    have h2 : gb.m n = tb.m (view A sp1 Fb n) := htb'.2.2.2.2.2.2.2 n hnb
    have e1 : g.m = ga.m := hEga.2.2.2.2.2.2.2
    have e2 : g'.m = g1.m := hEg1.2.2.2.2.2.2.2
    have e3 : g1.m n = gb.m n := hDg.2.2.2.2.2.2.2 n (by rw [hminq]; exact hq)
    simp only [FSt.get] at this
    rw [← h1, ← h2, ← e1, ← e3, ← e2]; exact this
  · intro hp w hw hE
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hws w hw
    have h1 : ga.r w.r = ta.r w.r := congrFun hta'.2.1 w.r
    have h2 : gb.r w.r = tb.r w.r := congrFun htb'.2.1 w.r
    have e1 : g.r w.r = ga.r w.r := hEga.2.1 w.r hw1 hw2 hw3
    have e2 : g'.r w.r = g1.r w.r := hEg1.2.1 w.r hw1 hw2 hw4
    have e3 : g1.r w.r = gb.r w.r := congrFun hDg.2.1 w.r
    rw [← h1, ← h2, ← e1, ← e3, ← e2]; exact hexit hp w hw hE

def tcSubb (P : List Item) (Tc : List (List Nat)) (p : Nat) (it : Item) : Bool :=
  (succs P p it).all fun t => (Tc.getD p []).all fun x => (Tc.getD (min t P.length) []).contains x

def tcItemb (P : List Item) (Tc : List (List Nat)) (p : Nat) : Item → Bool
  | .ins i => insOKb i (Tc.getD p []) (Tc.getD (min (p + 1) P.length) [])
  | .tbzL nz r b l => decide (r ≠ 29) && decide (r ≠ 31) && !(Tc.getD p []).contains r && tcSubb P Tc p (.tbzL nz r b l)
  | .cbzL nz r l => decide (r ≠ 29) && decide (r ≠ 31) && !(Tc.getD p []).contains r && tcSubb P Tc p (.cbzL nz r l)
  | it => tcSubb P Tc p it

def tcCheck (P : List Item) (Tc : List (List Nat)) : Bool :=
  (Tc.length == P.length + 1) && (List.range P.length).all fun p =>
    match P[p]? with
    | none => true
    | some it => tcItemb P Tc p it

theorem tcCheck_sound (P : List Item) (Tc : List (List Nat)) (h : tcCheck P Tc = true) : TcOK P Tc := by
  simp only [tcCheck, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun p it hp => ?_⟩
  have hlt : p < P.length := (List.getElem?_eq_some_iff.mp hp).1
  have := List.all_eq_true.mp h.2 p (List.mem_range.mpr hlt)
  rw [hp] at this
  have sub : ∀ it, tcSubb P Tc p it = true → tcSub P Tc p it := by
    intro it hs
    cases it with
    | ins _ => trivial
    | _ =>
      simp only [tcSubb, List.all_eq_true, List.contains_iff_mem] at hs
      exact fun t ht x hx => hs t ht x hx
  cases it with
  | ins i => exact ⟨this, trivial⟩
  | lab l => exact ⟨trivial, sub _ this⟩
  | bcL c l => exact ⟨trivial, sub _ this⟩
  | bL l => exact ⟨trivial, sub _ this⟩
  | tbzL nz r bt l =>
    simp only [tcItemb, Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨⟨this.1.1.1, this.1.1.2, fun hh => ?_⟩, sub _ this.2⟩
    have := this.1.2
    simp only [Bool.not_eq_true'] at this
    have h2 := List.contains_iff_mem.mpr hh
    rw [h2] at this; cases this
  | cbzL nz r l =>
    simp only [tcItemb, Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨⟨this.1.1.1, this.1.1.2, fun hh => ?_⟩, sub _ this.2⟩
    have := this.1.2
    simp only [Bool.not_eq_true'] at this
    have h2 := List.contains_iff_mem.mpr hh
    rw [h2] at this; cases this
  | ovL l => exact ⟨trivial, sub _ this⟩

def tcOut (i : FI) (T : List Nat) : List Nat :=
  T.filter (fun r => !(i.wrL.contains (Loc.reg r))) ++
    (regsOf i.wrL).filter fun d => decide (d ≠ 29) && decide (d ≠ 31) && !cleanRd i T

def tcOutItem (T : List Nat) : Item → List Nat
  | .ins i => tcOut i T
  | _ => T

/-- 食い違いレジスタの証明書の 1 回の更新(各 `pc` の出力を後続に足す) -/
def tcStep (P : List Item) (Tc : List (List Nat)) : List (List Nat) :=
  (List.range (P.length + 1)).map fun t =>
    ((Tc.getD t []) ++ ((List.range P.length).flatMap fun p =>
      match P[p]? with
      | none => []
      | some it => if (succs P p it).any (fun s => min s P.length == t) then tcOutItem (Tc.getD p []) it else [])).eraseDups

/-- 証明書を計算で作る(最小不動点を `fuel` 回の更新で。収束しなければ検査 `tcCheck` が落ちるだけ) -/
def tcGen (P : List Item) : Nat → List (List Nat)
  | 0 => List.replicate (P.length + 1) []
  | n + 1 => tcStep P (tcGen P n)

theorem EvT.refl (a : FSt) (T : List Nat) : EvT a a T := ⟨rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `promote_function` の、`mov x8, sp` など `sp` を読む命令を許す版(`SP` のかわりに食い違いレジスタの証明書 `TP`・`TQ`) -/
theorem promote_function_t (A sp1 Fa Fb : Nat) (hF16a : 16 ≤ Fa) (hF16b : 16 ≤ Fb) (hFa : Fa ≤ sp1) (hFb : Fb ≤ sp1)
    (hAa : Fa ≤ A) (hAb : Fb ≤ A) (hW : A ≤ WORLD)
    (ws : List Web) (P Q : List Item) (hok : promoteOK ws P Q = true) (hvP : PV A Fa P) (hvQ : PV A Fb Q)
    (TP TQ : List (List Nat)) (hTP : TcOK P TP) (hTQ : TcOK Q TQ)
    (hws : ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31 ∧ w.r ∉ TP.getD P.length [] ∧ w.r ∉ TQ.getD Q.length [])
    (DQ : List (List Nat)) (hDQ : DAok A Q DQ) (hDQ0 : DQ.getD 0 [] = [])
    (ea eb : FSt) (hea : (ea.r 31).toNat = sp1) (heb : (eb.r 31).toNat = sp1) (hpa : ea.pc = 0) (hpb : eb.pc = 0)
    (hr : ∀ x, x ≠ 29 → x ≠ 31 → ea.r x = eb.r x) (hn : ea.n = eb.n) (hz : ea.z = eb.z) (hc : ea.c = eb.c) (hv : ea.v = eb.v) (hio : ea.iovf = eb.iovf)
    (hargs : ∀ j, ea.m (sp1 + j) = eb.m (sp1 + j))
    (g : FSt) (hh : Halts P (toAbs A sp1 Fa (prologue Fa ea)) g) :
    ∃ ta tb, RHalts A sp1 Fa P (prologue Fa ea) ta ∧ RHalts A sp1 Fb Q (prologue Fb eb) tb ∧
      ta.pc = tb.pc ∧
      (∀ x, x ≠ 29 → x ≠ 31 → x ∉ TP.getD P.length [] → x ∉ TQ.getD Q.length [] → Fresh ws (.reg x) = true → ta.r x = tb.r x) ∧
      (∀ n, (n < Fa ∨ A ≤ n) → (n < Fb ∨ A ≤ n) → (A ≤ n ∨ n ∈ DQ.getD Q.length []) → Fresh ws (.mem n) = true →
        ta.m (view A sp1 Fa n) = tb.m (view A sp1 Fb n)) ∧
      (g.pc = P.length → ∀ w ∈ ws, w.hasE P.length = true → ta.r w.r = tb.r w.r) := by
  have rx : ∀ F (e : FSt) x, x ≠ 29 → x ≠ 31 → (prologue F e).r x = e.r x := by
    intro F e x h1 h2; simp [prologue, h1, h2]
  have hnbQ : ∀ (p : Nat) (i : FI), Q[p]? = some (Item.ins i) → i.nb = true := by
    intro p i hp
    have h1 : insOKb i (TQ.getD p []) (TQ.getD (min (p + 1) Q.length) []) = true := (hTQ.2 p _ hp).1
    simp only [insOKb, Bool.and_eq_true] at h1; exact h1.1.1
  refine promote_real_evt A sp1 Fa Fb hFa hFb hAa hAb hW ws P Q hok hvP hvQ TP TQ hTP hTQ hws DQ hDQ hDQ0 hnbQ
    (toAbs A sp1 Fa (prologue Fa ea)) g hh (by simp [toAbs, prologue, hpa])
    (toAbs A sp1 Fa (prologue Fa ea)) (toAbs A sp1 Fb (prologue Fb eb)) (EvT.refl _ _)
    (by simp [toAbs, prologue, hpa, hpb]) (fun x h1 h2 => by simp only [toAbs]; rw [rx _ _ x h1 h2, rx _ _ x h1 h2]; exact hr x h1 h2)
    (by simp [toAbs, prologue, hn]) (by simp [toAbs, prologue, hz]) (by simp [toAbs, prologue, hc]) (by simp [toAbs, prologue, hv]) (by simp [toAbs, prologue, hio])
    (fun k hk => ?_) (prologue Fa ea) (prologue Fb eb)
    (by rw [prologue_x29 Fa ea (by omega), hea]) (by rw [prologue_x29 Fb eb (by omega), heb])
    (AbsEq.refl _ _ _) (AbsEq.refl _ _ _)
  rw [entry_arg A sp1 Fa hF16a hFa hAa ea hea k hk, entry_arg A sp1 Fb hF16b hFb hAb eb heb k hk]
  exact hargs (k - A)

def wsOKb (ws : List Web) (P Q : List Item) (TP TQ : List (List Nat)) : Bool :=
  ws.all fun w => decide (w.r ≠ 29) && decide (w.r ≠ 31) && !(TP.getD P.length []).contains w.r && !(TQ.getD Q.length []).contains w.r

theorem wsOKb_sound (ws : List Web) (P Q : List Item) (TP TQ : List (List Nat)) (h : wsOKb ws P Q TP TQ = true) :
    ∀ w ∈ ws, w.r ≠ 29 ∧ w.r ≠ 31 ∧ w.r ∉ TP.getD P.length [] ∧ w.r ∉ TQ.getD Q.length [] := by
  intro w hw
  have := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨h1, h2, fun hh => ?_, fun hh => ?_⟩
  · rw [List.contains_iff_mem.mpr hh] at h3; cases h3
  · rw [List.contains_iff_mem.mpr hh] at h4; cases h4


/-! ## 本体の書き込みの範囲の前提 `PW`(書くスロットの番号が `WORLD` 以下)とその検査器 -/

/-- 書くスロットの番号が `WORLD` 以下 -/
def inW : FI → Prop
  | .str _ n => n ≤ WORLD
  | _ => True

def PW (P : List Item) : Prop := ∀ (p : Nat) (i : FI), P[p]? = some (Item.ins i) → inW i

/-- `PW` の検査器(実際の関数の最適化後の `Q` について Python が `decide +kernel` の文にできる) -/
def inWb : FI → Bool
  | .str _ n => decide (n ≤ WORLD)
  | _ => true

def itemPWb : Item → Bool
  | .ins i => inWb i
  | _ => true

def pwCheck (P : List Item) : Bool := P.all itemPWb

theorem inWb_sound (i : FI) (h : inWb i = true) : inW i := by
  cases i <;> simp_all [inWb, inW]

theorem pwCheck_sound (P : List Item) (h : pwCheck P = true) : PW P := by
  intro p i hp
  have hm : Item.ins i ∈ P := List.mem_of_getElem? hp
  have := List.all_eq_true.mp h _ hm
  simp only [itemPWb] at this
  exact inWb_sound i this

end SirZStkArg

