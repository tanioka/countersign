/-
Early.lean — すぐ返る呼びを、枠を作る前に返す段(sign_early.py)の正しさ。

元の形:   入口 → 枠を積む → E1 → 比べ → E2 → 分かれ道 ─(すぐ返る側)→ T → 枠を降ろす → ret
新しい形: 入口 → 比べ′ → 分かれ道′ ─(すぐ返る側)→ O → ret
                                  └→ 枠を積む → E1 → E2 → (元の続き)

`check` が true なら、どの入口の状態でも
  (1) 新しい分かれ道がすぐ返る側へ行くのは、元の分かれ道がそうする時と、ちょうど同じ
  (2) その時、見えるレジスタ(返値 x0〜x8・x17、呼び先が保つ x19〜x28、x29・x30・sp)の値が同じ
  (3) すぐ返らない時、分かれ道に着いた時のレジスタと枠の中身が同じ(消したのは比べだけなので)
`check` の入力は、early_validate.py が、段の前と後のアセンブリから作る。

模型の約束(ここで証明していないこと):
  * 枠の中の読み書きは、枠の頭からの番号(8 バイトごと)で表す。x29・sp を書く命令が枠を積む・降ろす所のほかに無いことは、check が見る
  * 降ろした後の枠(sp より下)の中身は、だれも見ない
  * (3) の後で、消した比べの旗を読む命令が無いことと、分かれ道の先の命令が変わっていないことは、early_validate.py が列を見て確かめる
-/
import Std.Tactic.BVDecide
namespace Early
abbrev W := BitVec 64

inductive Bin | add | sub | mul | and | or | xor | shl | shr | sar | smull
  deriving DecidableEq, Repr

def Bin.ev : Bin → W → W → W
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b
  | .and, a, b => a &&& b | .or, a, b => a ||| b | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b.toNat % 64) | .shr, a, b => a >>> (b.toNat % 64) | .sar, a, b => a.sshiftRight (b.toNat % 64)
  | .smull, a, b => (a.truncate 32).signExtend 64 * (b.truncate 32).signExtend 64

inductive Opd | r (n : Nat) | i (v : W)
  deriving DecidableEq, Repr

/-- 命令。`hav d n` は、何になるかを問わない計算(d に、任意の値 n 番を置く) -/
inductive I
  | mov (d : Nat) (s : Opd)
  | bin (f : Bin) (d : Nat) (a b : Opd)
  | str (s : Opd) (k : Nat)
  | ldr (d k : Nat)
  | hav (d n : Nat)
  deriving DecidableEq, Repr

structure St where
  r : Nat → W
  m : Nat → W

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x = k then v else f x

def Opd.ev (s : St) : Opd → W | .r n => s.r n | .i v => v

def step (u : Nat → W) (s : St) : I → St
  | .mov d a => { s with r := upd s.r d (a.ev s) }
  | .bin f d a b => { s with r := upd s.r d (f.ev (a.ev s) (b.ev s)) }
  | .str a k => { s with m := upd s.m k (a.ev s) }
  | .ldr d k => { s with r := upd s.r d (s.m k) }
  | .hav d n => { s with r := upd s.r d (u n) }

def exec (u : Nat → W) (is : List I) (s : St) : St := is.foldl (step u) s

/-! ## 記号の値 -/

/-- 入口のレジスタ・入口の枠の中身・字面・任意の値・計算 -/
inductive Val | inp (n : Nat) | slot (k : Nat) | im (v : W) | h (n : Nat) | op (f : Bin) (a b : Val)
  deriving DecidableEq, Repr

def Val.ev (u : Nat → W) (s : St) : Val → W
  | .inp n => s.r n | .slot k => s.m k | .im v => v | .h n => u n
  | .op f a b => f.ev (a.ev u s) (b.ev u s)

/-- 字面どうしは計算し、`(a - v) + v` は a に戻す(枠を積んで降ろした sp) -/
def mk (f : Bin) (a b : Val) : Val :=
  match f, a, b with
  | f, .im x, .im y => .im (f.ev x y)
  | .add, .op .sub c (.im x), .im y => if x = y then c else .op .add (.op .sub c (.im x)) (.im y)
  | f, a, b => .op f a b

theorem mk_ev (u s f a b) : (mk f a b).ev u s = f.ev (a.ev u s) (b.ev u s) := by
  unfold mk
  split
  · rfl
  · rename_i c x y
    split
    · rename_i h; subst h; simp [Val.ev, Bin.ev, BitVec.sub_add_cancel]
    · rfl
  · rfl

structure Sy where
  r : Nat → Val
  m : Nat → Val

def Sy.ev (u : Nat → W) (s : St) (y : Sy) : St := ⟨fun n => (y.r n).ev u s, fun k => (y.m k).ev u s⟩
def Opd.sy (y : Sy) : Opd → Val | .r n => y.r n | .i v => .im v

def sstep (y : Sy) : I → Sy
  | .mov d a => { y with r := upd y.r d (a.sy y) }
  | .bin f d a b => { y with r := upd y.r d (mk f (a.sy y) (b.sy y)) }
  | .str a k => { y with m := upd y.m k (a.sy y) }
  | .ldr d k => { y with r := upd y.r d (y.m k) }
  | .hav d n => { y with r := upd y.r d (.h n) }

def sym (is : List I) (y : Sy) : Sy := is.foldl sstep y
def init : Sy := ⟨.inp, .slot⟩

theorem opd_ev (u s y) (a : Opd) : a.ev (Sy.ev u s y) = (a.sy y).ev u s := by cases a <;> rfl

theorem upd_ev (u s) (f : Nat → Val) (k v) : (fun n => (upd f k v n).ev u s) = upd (fun n => (f n).ev u s) k (v.ev u s) := by
  funext n; unfold upd; split <;> rfl

theorem sstep_ok (u s y i) : step u (Sy.ev u s y) i = Sy.ev u s (sstep y i) := by
  cases i <;> simp only [step, sstep, Sy.ev, upd_ev, mk_ev] <;> first | rfl | (simp only [← opd_ev]; rfl)

theorem sym_ok (u s) (is : List I) (y) : exec u is (Sy.ev u s y) = Sy.ev u s (sym is y) := by
  induction is generalizing y with
  | nil => rfl
  | cons i is ih => simp only [exec, sym, List.foldl_cons] at *; rw [sstep_ok, ih]

/-- 本当の実行は、記号の値で通した結果と合う -/
theorem exec_eq (u s is) : exec u is s = Sy.ev u s (sym is init) := sym_ok u s is init

/-! ## 比べと旗 -/

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq

/-- ARM の AddWithCarry の旗 -/
def awc (x y : W) (c : Bool) : Flags :=
  let w : BitVec 65 := x.zeroExtend 65 + y.zeroExtend 65 + (BitVec.ofBool c).zeroExtend 65
  let r : W := w.truncate 64
  ⟨r.msb, r == 0, w.msb, x.msb == y.msb && r.msb != x.msb⟩

inductive Kind | cmp | cmn
  deriving DecidableEq, Repr

def flags : Kind → W → W → Flags | .cmp, x, y => awc x (~~~y) true | .cmn, x, y => awc x y false

/-- 負の字面との比べは、足し算の比べと同じ旗(命令に書ける 1〜4095 の時。y = 0 と y = -2^63 では違う) -/
theorem cmn_neg (x y : W) (h : y ≠ 0) (h' : y < 4096) : flags .cmp x (-y) = flags .cmn x y := by
  simp only [flags, awc, Flags.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

inductive CC | eq | ne | lt | ge | gt | le | lo | hs | hi | ls
  deriving DecidableEq, Repr

def CC.holds (f : Flags) : CC → Bool
  | .eq => f.z | .ne => !f.z | .lt => f.n != f.v | .ge => !(f.n != f.v)
  | .gt => !(f.z || f.n != f.v) | .le => f.z || f.n != f.v
  | .lo => !f.c | .hs => f.c | .hi => f.c && !f.z | .ls => !(f.c && !f.z)

def CC.not : CC → CC
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .gt => .le | .le => .gt | .lo => .hs | .hs => .lo | .hi => .ls | .ls => .hi

theorem not_holds (f c) : (CC.not c).holds f = !(c.holds f) := by cases c <;> simp [CC.not, CC.holds]

/-! ## 段の検査 -/

/-- 段の前と後から取り出した物。side = true なら、元は「成り立てば」すぐ返る側へ行く -/
structure Cert where
  size : W
  e1 : List I
  kind : Kind
  a : Opd
  b : Opd
  e2 : List I
  cc : CC
  side : Bool
  t : List I
  kind' : Kind
  a' : Opd
  b' : Opd
  cc' : CC
  o : List I

def push (n : W) : List I := [.str (.r 29) 0, .str (.r 30) 1, .bin .sub 31 (.r 31) (.i n), .mov 29 (.r 31)]
def pop (n : W) : List I := [.ldr 29 0, .ldr 30 1, .bin .add 31 (.r 31) (.i n)]
def obs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

def I.dst : I → Option Nat | .mov d _ | .bin _ d _ _ | .ldr d _ | .hav d _ => some d | .str _ _ => none
def free (is : List I) : Bool := is.all fun i => i.dst != some 29 && i.dst != some 30 && i.dst != some 31

def sameCmp (k : Kind) (x y : Val) (k' : Kind) (x' y' : Val) : Bool :=
  x == x' && (k == k' && y == y' || match k, k', y, y' with | .cmp, .cmn, .im v, .im w => v == -w && w != 0 && decide (w < 4096) | _, _, _, _ => false)

theorem sameCmp_ok (u s k x y k' x' y') (h : sameCmp k x y k' x' y' = true) :
    flags k (x.ev u s) (y.ev u s) = flags k' (x'.ev u s) (y'.ev u s) := by
  simp only [sameCmp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, ⟨rfl, rfl⟩ | h⟩ := h
  · rfl
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h⟩, h'⟩ := h; exact cmn_neg _ _ h h'
    · cases h

def check (p : Cert) : Bool :=
  let y := sym (push p.size ++ p.e1) init
  let z := sym (push p.size ++ p.e1 ++ p.e2 ++ p.t ++ pop p.size) init
  let q := sym p.o init
  free p.e1 && free p.e2 && free p.t && free p.o
    && sameCmp p.kind (p.a.sy y) (p.b.sy y) p.kind' (p.a'.sy init) (p.b'.sy init)
    && p.cc' == (if p.side then p.cc else p.cc.not)
    && obs.all fun r => z.r r == q.r r

/-- 元の比べの時の状態 -/
def atCmp (u : Nat → W) (p : Cert) (s : St) : St := exec u (push p.size ++ p.e1) s
/-- 元の分かれ道が、すぐ返る側へ行くか -/
def quick (u : Nat → W) (p : Cert) (s : St) : Bool :=
  let c := atCmp u p s; p.cc.holds (flags p.kind (p.a.ev c) (p.b.ev c)) == p.side
/-- 新しい分かれ道が、すぐ返る側へ行くか -/
def quick' (p : Cert) (s : St) : Bool := p.cc'.holds (flags p.kind' (p.a'.ev s) (p.b'.ev s))

theorem early_ok (p : Cert) (h : check p = true) (u : Nat → W) (s : St) :
    quick' p s = quick u p s ∧
    ∀ r ∈ obs, (exec u (push p.size ++ p.e1 ++ p.e2 ++ p.t ++ pop p.size) s).r r = (exec u p.o s).r r := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hc⟩, hcc⟩, ho⟩ := h
  constructor
  · have f := sameCmp_ok u s _ _ _ _ _ _ hc
    simp only [← opd_ev] at f
    have hi : Sy.ev u s init = s := rfl
    rw [hi] at f
    simp only [quick, quick', atCmp, exec_eq u s (push p.size ++ p.e1), f, hcc]
    cases p.side <;> simp [not_holds]
  · intro r hr
    rw [exec_eq, exec_eq]; simp only [Sy.ev, ho r hr]

/-- すぐ返らない側: 比べを消しただけなので、分かれ道に着いた時の状態は同じ -/
theorem slow_ok (p : Cert) (u s) : exec u p.e2 (atCmp u p s) = exec u (push p.size ++ p.e1 ++ p.e2) s := by
  simp [atCmp, exec, List.foldl_append]

end Early
#print axioms Early.early_ok
#print axioms Early.slow_ok
