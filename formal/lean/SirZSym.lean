import SirZProg
open SirZT SirZF

/-!
# 窓の検査器(記号実行): `winOK`

窓 `W` と `W'`(分岐・`str` の無い一続きの命令列)が、レジスタ `a` を除いて同じ結果を出すことを、
入力の値を変数とした式(`E`)で調べて確かめる。結果の式が (a 以外の) すべてのレジスタ・旗で
文字通り同じで、どの式も `a` の入力を使っていなければ、`a` だけが違う入力に対しても
`a` だけが違う出力になる(`winOK_sound`)。`SirZPeep.lean` の置き換え P1〜P5 は、どれもこの検査を通る。
-/
-- 大きな帰納型 `FI` の `_` つきの match で、等式定理が作れなくなるのを避ける
set_option backward.match.sparseCases false
namespace SirZF

inductive E
  | inp (r : Nat)                       -- 入力のレジスタ
  | memv (k : Nat)                      -- 入力の枠
  | cst (w : W)
  | add (x y : E) | sub (x y : E) | mul (x y : E) | smulh (x y : E) | sdiv (x y : E)
  | msub (x y z : E)                    -- z - x * y
  | sra (x : E) (sh : Nat)
  | lsr (x : E) (sh : Nat)
  | cselS (c : FCond) (k : Nat) (a b : E) (x y : E)   -- 旗の出どころ (k, a, b) での条件つきの選択
  | orc (id : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 aw : E)   -- 呼びの神託の表の読み(引数の式の値で決まる番地)
  deriving DecidableEq

/-- 旗の出どころ: 0 = 入力のまま、1 = `subs`/`cmp`(a b)、2 = `adds`(a b) -/
def fstate (f0 : FSt) (k : Nat) (va vb : W) : FSt :=
  match k with
  | 0 => f0
  | 1 => f0.flagsSub va vb
  | _ => f0.flagsAdd va vb

def eval (f0 : FSt) : E → W
  | .inp r => f0.r r
  | .memv k => f0.m k
  | .cst w => w
  | .add x y => eval f0 x + eval f0 y
  | .sub x y => eval f0 x - eval f0 y
  | .mul x y => eval f0 x * eval f0 y
  | .smulh x y => smulh (eval f0 x) (eval f0 y)
  | .sdiv x y => sdivW (eval f0 x) (eval f0 y)
  | .msub x y z => eval f0 z - eval f0 x * eval f0 y
  | .sra x sh => (eval f0 x).sshiftRight sh
  | .lsr x sh => eval f0 x >>> sh
  | .cselS c k a b x y => if c.holds (fstate f0 k (eval f0 a) (eval f0 b)) then eval f0 x else eval f0 y
  | .orc id a0 a1 a2 a3 a4 a5 a6 a7 aw => f0.m (ORC + encO id (eval f0 a0) (eval f0 a1) (eval f0 a2) (eval f0 a3) (eval f0 a4) (eval f0 a5) (eval f0 a6) (eval f0 a7) (eval f0 aw))

structure SS where
  r : Nat → E
  m : Nat → E
  k : Nat
  a : E
  b : E

def SS.init : SS := { r := E.inp, m := E.memv, k := 0, a := E.cst 0, b := E.cst 0 }
def SS.set (s : SS) (d : Nat) (e : E) : SS := { s with r := fun i => if i = d then e else s.r i }
def SS.fl (s : SS) (k : Nat) (a b : E) : SS := { s with k := k, a := a, b := b }

/-- 呼びの出力のもと(`callmix` の式) -/
def mixE (id : Nat) (s : SS) : E := .orc id (s.r 0) (s.r 1) (s.r 2) (s.r 3) (s.r 4) (s.r 5) (s.r 6) (s.r 7) (s.m WORLD)

def symcall (id : Nat) (s : SS) : SS :=
  { r := fun x => if x < 19 then .add (mixE id s) (.cst (BitVec.ofNat 64 x)) else s.r x,
    m := fun k => if k = WORLD then .add (.mul (mixE id s) (.cst (BitVec.ofNat 64 31))) (.cst 1) else s.m k,
    k := 1, a := .cst 0, b := .cst 0 }

def symstep (i : FI) (s : SS) : SS :=
  match i with
  | .movz d => s.set d (.cst NICHE)
  | .mov d u => s.set d (s.r u)
  | .cmpR u v => s.fl 1 (s.r u) (s.r v)
  | .cmpI u n => s.fl 1 (s.r u) (.cst n)
  | .cmpAsr u v sh => s.fl 1 (s.r u) (.sra (s.r v) sh)
  | .adds d u v => (s.set d (.add (s.r u) (s.r v))).fl 2 (s.r u) (s.r v)
  | .subs d u v => (s.set d (.sub (s.r u) (s.r v))).fl 1 (s.r u) (s.r v)
  | .addsI d u n => (s.set d (.add (s.r u) (.cst n))).fl 2 (s.r u) (.cst n)
  | .subsI d u n => (s.set d (.sub (s.r u) (.cst n))).fl 1 (s.r u) (.cst n)
  | .add d u v => s.set d (.add (s.r u) (s.r v))
  | .sub d u v => s.set d (.sub (s.r u) (s.r v))
  | .addI d u n => s.set d (.add (s.r u) (.cst n))
  | .subI d u n => s.set d (.sub (s.r u) (.cst n))
  | .mul d u v => s.set d (.mul (s.r u) (s.r v))
  | .smulh d u v => s.set d (.smulh (s.r u) (s.r v))
  | .sdiv d u v => s.set d (.sdiv (s.r u) (s.r v))
  | .msub d u v w => s.set d (.msub (s.r u) (s.r v) (s.r w))
  | .csel d u v c => s.set d (.cselS c s.k s.a s.b (s.r u) (s.r v))
  | .movi d n => s.set d (.cst (BitVec.ofInt 64 n))
  | .ldr d k => s.set d (s.m k)
  | .neg d u => s.set d (.sub (.cst 0) (s.r u))
  | .bc _ _ => s
  | .b _ => s
  | .str u k => { s with m := fun i => if i = k then s.r u else s.m i }
  | .shi d a sh left => s.set d (if left then .mul (s.r a) (.cst (BitVec.ofNat 64 (2 ^ sh))) else .lsr (s.r a) sh)
  | .asri d a sh => s.set d (.sra (s.r a) sh)
  | .pldx d p q sh sz => s.set d (.add (.add (.mul (s.m WORLD) (.cst (BitVec.ofNat 64 37))) (.mul (.add (s.r p) (.mul (s.r q) (.cst (BitVec.ofNat 64 (2 ^ sh))))) (.cst (BitVec.ofNat 64 41)))) (.cst (BitVec.ofNat 64 sz)))
  | .pld d p sz => s.set d (.add (.add (.mul (s.m WORLD) (.cst (BitVec.ofNat 64 37))) (.mul (s.r p) (.cst (BitVec.ofNat 64 41)))) (.cst (BitVec.ofNat 64 sz)))
  | .pst v p sz => { s with m := fun k => if k = WORLD then .add (.add (.add (.mul (s.m WORLD) (.cst (BitVec.ofNat 64 43))) (.mul (s.r p) (.cst (BitVec.ofNat 64 47)))) (.mul (s.r v) (.cst (BitVec.ofNat 64 53)))) (.cst (BitVec.ofNat 64 sz)) else s.m k }
  | .ccmp0 _ _ => s
  | .bvsC => s
  | .adrpI => s
  | .strF => s
  | .minG => s
  | .call id => symcall id s

/-- 記号実行の窓に入れてよい命令(`ccmp`・溢れの冷たい道・`_sign_iovf` の書き込みは窓に入れない) -/
def FI.sy : FI → Bool
  | .ccmp0 _ _ => false
  | .bvsC => false
  | .adrpI => false
  | .strF => false
  | .minG => false
  | i => i.nb

theorem sy_nb (i : FI) (h : i.sy = true) : i.nb = true := by cases i <;> simp_all [FI.sy, FI.nb]

theorem fstep_iovf_sy (i : FI) (h : i.sy = true) (f : FSt) : (fstep i f).iovf = f.iovf := by
  cases i <;> simp_all [FI.sy, FI.nb, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]

theorem fexec_iovf_sy (W : List FI) (h : ∀ i ∈ W, i.sy = true) : ∀ f, (fexec W f).iovf = f.iovf := by
  induction W with
  | nil => intro f; rfl
  | cons i l ih =>
    intro f
    simp only [fexec]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), fstep_iovf_sy i (h i (List.mem_cons_self ..))]

def symrun : List FI → SS → SS
  | [], s => s
  | i :: l, s => symrun l (symstep i s)

/-- 記号の状態 `s` が、実際の状態 `f`(入力 `f0` から)を表している -/
def Sound (f0 : FSt) (s : SS) (f : FSt) : Prop :=
  (∀ x, f.r x = eval f0 (s.r x)) ∧ (∀ k, f.m k = eval f0 (s.m k)) ∧
  (∀ c : FCond, c.holds f = c.holds (fstate f0 s.k (eval f0 s.a) (eval f0 s.b)))

theorem sound_init (f0 : FSt) : Sound f0 SS.init f0 := by
  refine ⟨fun x => rfl, fun k => rfl, fun c => rfl⟩


theorem sound_pc {f0 : FSt} {s : SS} {f : FSt} (h : Sound f0 s f) (p : Nat) : Sound f0 s { f with pc := p } := h

theorem sound_set {f0 : FSt} {s : SS} {f : FSt} (h : Sound f0 s f) (d : Nat) (e : E) (v : W) (hv : v = eval f0 e) :
    Sound f0 (s.set d e) (f.set d v) := by
  obtain ⟨hr, hm, hc⟩ := h
  refine ⟨?_, hm, hc⟩
  intro x
  by_cases e' : x = d
  · subst e'; simp [FSt.set, SS.set, hv]
  · simp [FSt.set, SS.set, e', hr x]

theorem sound_fsub {f0 : FSt} {s : SS} {f : FSt} (h : Sound f0 s f) (a b : E) (va vb : W) (ha : va = eval f0 a) (hb : vb = eval f0 b) :
    Sound f0 (s.fl 1 a b) (f.flagsSub va vb) := by
  obtain ⟨hr, hm, hc⟩ := h
  subst ha; subst hb
  refine ⟨hr, hm, ?_⟩
  intro c; simp [SS.fl, fstate, FSt.flagsSub, FCond.holds]
  cases c <;> rfl

theorem sound_fadd {f0 : FSt} {s : SS} {f : FSt} (h : Sound f0 s f) (a b : E) (va vb : W) (ha : va = eval f0 a) (hb : vb = eval f0 b) :
    Sound f0 (s.fl 2 a b) (f.flagsAdd va vb) := by
  obtain ⟨hr, hm, hc⟩ := h
  subst ha; subst hb
  refine ⟨hr, hm, ?_⟩
  intro c; simp [SS.fl, fstate, FSt.flagsAdd, FCond.holds]
  cases c <;> rfl

theorem sound_str {f0 : FSt} {s : SS} {f : FSt} (h : Sound f0 s f) (u k : Nat) (v : W) (hv : v = eval f0 (s.r u)) :
    Sound f0 { s with m := fun i => if i = k then s.r u else s.m i } { f with m := fun i => if i = k then v else f.m i } := by
  obtain ⟨hr, hm, hc⟩ := h
  refine ⟨hr, ?_, hc⟩
  intro k'
  by_cases e : k' = k
  · subst e; simp [hv]
  · simp [e, hm k']

/-- 記号の記憶の、神託の表の番地(`ORC` 以上)は入力のまま -/
def TblOK (s : SS) : Prop := ∀ k, ORC ≤ k → s.m k = E.memv k

theorem sound_call {f0 : FSt} {s : SS} {f : FSt} (h : Sound f0 s f) (hs : TblOK s) (id : Nat) :
    Sound f0 (symcall id s) (fstep (FI.call id) f) := by
  obtain ⟨hr, hm, hc⟩ := h
  have hmx : eval f0 (mixE id s) = callmix id f := by
    have e1 := hm (ORC + encO id (f.r 0) (f.r 1) (f.r 2) (f.r 3) (f.r 4) (f.r 5) (f.r 6) (f.r 7) (f.m WORLD))
    rw [hs _ (by omega)] at e1
    simp only [mixE, callmix, eval, ← hr, ← hm WORLD]
    exact e1.symm
  refine ⟨fun x => ?_, fun k => ?_, fun c => ?_⟩
  · by_cases hl : x < 19
    · simp [fstep, symcall, eval, hmx, hl, FSt.flagsSub]
    · simp [fstep, symcall, eval, hl, hr x, FSt.flagsSub]
  · by_cases hl : k = WORLD
    · simp [fstep, symcall, eval, hmx, hl, FSt.flagsSub]
    · simp [fstep, symcall, eval, hl, hm k, FSt.flagsSub]
  · simp [fstep, symcall, eval, fstate, FSt.flagsSub, FCond.holds]
    try (cases c <;> rfl)

theorem sound_pst {f0 : FSt} {s : SS} {f : FSt} (h : Sound f0 s f) (v p sz : Nat) :
    Sound f0 (symstep (FI.pst v p sz) s) (fstep (FI.pst v p sz) f) := by
  obtain ⟨hr, hm, hc⟩ := h
  refine ⟨hr, fun k => ?_, hc⟩
  by_cases hl : k = WORLD
  · simp [fstep, symstep, eval, hl, hm WORLD, hr p, hr v]
  · simp [fstep, symstep, hl, hm k]

/-- 表の番地は、`nb` の命令(`str` の枠は `ORC` 未満)で書き換わらない -/
theorem symstep_tbl (s : SS) (hs : TblOK s) (i : FI) (hp0 : i.sy = true) : TblOK (symstep i s) := by
  have hp := sy_nb i hp0
  intro k hk
  have hw : k ≠ WORLD := by unfold WORLD; unfold ORC at hk; omega
  cases i <;> simp only [symstep, FI.nb, SS.set, SS.fl, symcall] at hp ⊢ <;> (try simp only [hw, if_false, hs k hk])
  case str u kk =>
    have : k ≠ kk := by simp at hp; omega
    simp [this, hs k hk]
  all_goals first | exact hs k hk | skip

theorem sound_step (f0 : FSt) (s : SS) (f : FSt) (h : Sound f0 s f) (hs : TblOK s) (i : FI) (hp0 : i.sy = true) :
    Sound f0 (symstep i s) (fstep i f) := by
  have hp := sy_nb i hp0
  have hr := h.1
  have hp1 := sound_pc h (f.pc + 1)
  cases i
  case call id => exact sound_call h hs id
  case pst v p sz => exact sound_pst h v p sz
  case shi d a sh left =>
    simp only [symstep, fstep]
    cases left
    · exact sound_set hp1 _ _ _ (by simp [eval, hr a])
    · exact sound_set hp1 _ _ _ (by simp [eval, hr a])
  case asri d a sh =>
    simp only [symstep, fstep]
    exact sound_set hp1 _ _ _ (by simp [eval, hr a])
  case pldx d p q sh sz =>
    simp only [symstep, fstep]
    exact sound_set hp1 _ _ _ (by simp [eval, hr p, hr q, h.2.1 WORLD])
  case pld d p sz =>
    simp only [symstep, fstep]
    exact sound_set hp1 _ _ _ (by simp [eval, hr p, h.2.1 WORLD])
  all_goals simp only [FI.nb] at hp
  all_goals (try (simp [FI.sy] at hp0; done))
  all_goals simp only [symstep, fstep]
  · exact sound_set hp1 _ _ _ rfl
  · exact sound_set hp1 _ _ _ (hr _)
  · exact sound_fsub hp1 _ _ _ _ (hr _) (hr _)
  · exact sound_fsub hp1 _ _ _ _ (hr _) rfl
  · exact sound_fsub hp1 _ _ _ _ (hr _) (by simp [eval, hr])
  · exact sound_fadd (sound_set hp1 _ _ _ (by simp [eval, hr])) _ _ _ _ (hr _) (hr _)
  · exact sound_fsub (sound_set hp1 _ _ _ (by simp [eval, hr])) _ _ _ _ (hr _) (hr _)
  · exact sound_fadd (sound_set hp1 _ _ _ (by simp [eval, hr])) _ _ _ _ (hr _) rfl
  · exact sound_fsub (sound_set hp1 _ _ _ (by simp [eval, hr])) _ _ _ _ (hr _) rfl
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])
  · exact sound_set hp1 _ _ _ (by simp [eval, hr, h.2.2])
  · exact absurd hp (by simp)
  · exact absurd hp (by simp)
  · exact sound_set hp1 _ _ _ rfl
  · exact sound_str hp1 _ _ _ (hr _)
  · exact sound_set hp1 _ _ _ (h.2.1 _)
  · exact sound_set hp1 _ _ _ (by simp [eval, hr])


theorem sound_run (W : List FI) (hp : ∀ i ∈ W, i.sy = true) :
    ∀ (f0 : FSt) (s : SS) (f : FSt), Sound f0 s f → TblOK s → Sound f0 (symrun W s) (fexec W f) := by
  induction W with
  | nil => intro f0 s f h _; exact h
  | cons i l ih =>
    intro f0 s f h hs
    exact ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) f0 _ _ (sound_step f0 s f h hs i (hp i (List.mem_cons_self ..)))
      (symstep_tbl s hs i (hp i (List.mem_cons_self ..)))

/-- 式 `e` が入力のレジスタ `a` を使っていない -/
def noA (a : Nat) : E → Bool
  | .inp r => r != a
  | .memv _ => true
  | .cst _ => true
  | .add x y => noA a x && noA a y
  | .sub x y => noA a x && noA a y
  | .mul x y => noA a x && noA a y
  | .smulh x y => noA a x && noA a y
  | .sdiv x y => noA a x && noA a y
  | .msub x y z => noA a x && noA a y && noA a z
  | .sra x _ => noA a x
  | .lsr x _ => noA a x
  | .cselS _ _ p q x y => noA a p && noA a q && noA a x && noA a y
  | .orc _ a0 a1 a2 a3 a4 a5 a6 a7 aw => noA a a0 && noA a a1 && noA a a2 && noA a a3 && noA a a4 && noA a a5 && noA a a6 && noA a a7 && noA a aw

theorem fstate_holds (a : Nat) (f g : FSt) (h : DEqEx a f g) (k : Nat) (va vb : W) (c : FCond) :
    c.holds (fstate f k va vb) = c.holds (fstate g k va vb) := by
  obtain ⟨_, _, h3, h4, h5, h6⟩ := h
  cases k with
  | zero => simp [fstate, FCond.holds, h3, h4, h5, h6]
  | succ k =>
    cases k with
    | zero => simp [fstate, FCond.holds, FSt.flagsSub]
    | succ k => simp [fstate, FCond.holds, FSt.flagsAdd]

theorem eval_congr (a : Nat) (f g : FSt) (h : DEqEx a f g) : ∀ e : E, noA a e = true → eval f e = eval g e := by
  intro e
  induction e with
  | inp r => intro hn; simp [noA] at hn; simp [eval, h.1 r hn]
  | memv k => intro _; simp [eval, h.2.1]
  | cst w => intro _; rfl
  | add x y ihx ihy => intro hn; simp [noA] at hn; simp [eval, ihx hn.1, ihy hn.2]
  | sub x y ihx ihy => intro hn; simp [noA] at hn; simp [eval, ihx hn.1, ihy hn.2]
  | mul x y ihx ihy => intro hn; simp [noA] at hn; simp [eval, ihx hn.1, ihy hn.2]
  | smulh x y ihx ihy => intro hn; simp [noA] at hn; simp [eval, ihx hn.1, ihy hn.2]
  | sdiv x y ihx ihy => intro hn; simp [noA] at hn; simp [eval, ihx hn.1, ihy hn.2]
  | msub x y z ihx ihy ihz => intro hn; simp [noA] at hn; simp [eval, ihx hn.1.1, ihy hn.1.2, ihz hn.2]
  | sra x sh ihx => intro hn; simp [noA] at hn; simp [eval, ihx hn]
  | lsr x sh ihx => intro hn; simp [noA] at hn; simp [eval, ihx hn]
  | cselS c k p q x y ihp ihq ihx ihy =>
    intro hn; simp [noA] at hn
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
    simp only [eval]
    rw [fstate_holds a f g h k, ihp h1, ihq h2, ihx h3, ihy h4]
  | orc id a0 a1 a2 a3 a4 a5 a6 a7 aw i0 i1 i2 i3 i4 i5 i6 i7 iw =>
    intro hn; simp only [noA, Bool.and_eq_true] at hn
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, nw⟩ := hn
    simp only [eval]
    rw [i0 n0, i1 n1, i2 n2, i3 n3, i4 n4, i5 n5, i6 n6, i7 n7, iw nw, h.2.1]


def FI.dest : FI → List Nat
  | .movz d => [d] | .mov d _ => [d] | .adds d _ _ => [d] | .subs d _ _ => [d]
  | .addsI d _ _ => [d] | .subsI d _ _ => [d] | .add d _ _ => [d] | .sub d _ _ => [d]
  | .addI d _ _ => [d] | .subI d _ _ => [d] | .mul d _ _ => [d] | .smulh d _ _ => [d]
  | .sdiv d _ _ => [d] | .msub d _ _ _ => [d] | .csel d _ _ _ => [d] | .movi d _ => [d]
  | .ldr d _ => [d] | .neg d _ => [d] | .pld d _ _ => [d] | .shi d _ _ _ => [d] | .asri d _ _ => [d] | .pldx d _ _ _ _ => [d]
  | .call _ => List.range 19
  | _ => []

def dests (W : List FI) : List Nat := W.flatMap FI.dest

theorem symstep_frame (i : FI) (s : SS) (x : Nat) (h : x ∉ i.dest) : (symstep i s).r x = s.r x := by
  cases i <;> simp_all [FI.dest, symstep, symcall, SS.set, SS.fl, eq_comm]
  all_goals (try (intro hlt; omega))

theorem symrun_frame (W : List FI) (x : Nat) (h : x ∉ dests W) : ∀ s : SS, (symrun W s).r x = s.r x := by
  induction W with
  | nil => intro s; rfl
  | cons i l ih =>
    intro s
    simp only [dests, List.flatMap_cons, List.mem_append, not_or] at h
    have hl : x ∉ dests l := h.2
    simp only [symrun]
    rw [ih hl, symstep_frame i s x h.1]

def FI.store : FI → Option Nat
  | .str _ k => some k
  | .call _ => some WORLD
  | .pst _ _ _ => some WORLD
  | _ => none

def stores (W : List FI) : List Nat := W.filterMap FI.store

theorem symstep_mframe (i : FI) (s : SS) (k : Nat) (h : k ∉ (i.store).toList) : (symstep i s).m k = s.m k := by
  cases i <;> simp_all [FI.store, symstep, symcall, SS.set, SS.fl, eq_comm]

theorem symrun_mframe (W : List FI) (k : Nat) (h : k ∉ stores W) : ∀ s : SS, (symrun W s).m k = s.m k := by
  induction W with
  | nil => intro s; rfl
  | cons i l ih =>
    intro s
    simp only [stores, List.filterMap_cons] at h
    have hx : k ∉ (i.store).toList := by
      intro hm; apply h; cases hd : i.store with
      | none => simp [hd] at hm
      | some d => simp [hd] at hm ⊢; exact Or.inl hm
    have hl : k ∉ stores l := by
      intro hm; apply h; cases hd : i.store <;> simp [hd]
      · simpa [stores] using hm
      · exact Or.inr (by simpa [stores] using hm)
    simp only [symrun]
    rw [ih hl, symstep_mframe i s k hx]

/-- 事実の第 2 成分 `j`: `j < CB` なら枠 j、そうでなければ定数 `j - CB` -/
def CB : Nat := 4000000000
/-- さらに `j ≥ CB2` なら「レジスタ `j - CB2` の値」(レジスタ = レジスタの事実。avail の置き換えの検証) -/
def CB2 : Nat := CB + 18446744073709551616
/-- さらに `j ≥ CB3` なら二項演算の式: `t = j - CB3` として `op = t / KK`(0:+ 1:− 2:× その他:smulh)、
被演算子 `t / K % K` と `t % K`(どちらも `CB3` 未満の事実の第 2 成分 = 枠・定数・レジスタ) -/
def CB3 : Nat := CB2 + 18446744073709551616
def K : Nat := 36893488151419103232
def KK : Nat := 1361129467978901759048851255583072845824
theorem K_eq : K = CB3 := by unfold K CB3 CB2 CB; rfl
theorem KK_eq : KK = K * K := by unfold KK K; rfl
theorem cb_lt : CB < CB2 := by unfold CB2 CB; omega
theorem cb2_lt : CB2 < CB3 := by unfold CB3; omega
def opEval (op : Nat) (x y : W) : W := match op with | 0 => x + y | 1 => x - y | 2 => x * y | _ => smulh x y
def expCode (op j1 j2 : Nat) : Nat := CB3 + (op * KK + j1 * K + j2)
def expOp (j : Nat) : Nat := (j - CB3) / KK
def expA (j : Nat) : Nat := (j - CB3) / K % K
def expB (j : Nat) : Nat := (j - CB3) % K
theorem expOp_code (op j1 j2 : Nat) (h1 : j1 < K) (h2 : j2 < K) : expOp (expCode op j1 j2) = op := by
  unfold expOp expCode; unfold K KK at *; omega
theorem expA_code (op j1 j2 : Nat) (h1 : j1 < K) (h2 : j2 < K) : expA (expCode op j1 j2) = j1 := by
  unfold expA expCode; unfold K KK at *; omega
theorem expB_code (op j1 j2 : Nat) (h1 : j1 < K) (h2 : j2 < K) : expB (expCode op j1 j2) = j2 := by
  unfold expB expCode; unfold K KK at *; omega
theorem expCode_ge (op j1 j2 : Nat) : CB3 ≤ expCode op j1 j2 := by unfold expCode; omega

/-- 被演算子(`CB3` 未満の事実の第 2 成分)の値 -/
def FSt.fv0 (f : FSt) (j : Nat) : W :=
  if j < CB then f.m j else if j < CB2 then BitVec.ofNat 64 (j - CB) else f.r (j - CB2)
def FSt.fv (f : FSt) (j : Nat) : W :=
  if j < CB3 then f.fv0 j else opEval (expOp j) (f.fv0 (expA j)) (f.fv0 (expB j))

/-- 被演算子 `o` がレジスタ `a` か -/
def opdR (o a : Nat) : Bool := decide (CB2 ≤ o) && decide (o < CB3) && (o - CB2 == a)
/-- 事実の第 2 成分がレジスタ `a` を参照するか -/
def refsReg (j a : Nat) : Bool :=
  (decide (j < CB3) && opdR j a) || (decide (CB3 ≤ j) && (opdR (expA j) a || opdR (expB j) a))

theorem fv_lt (f : FSt) (j : Nat) (h : j < CB3) : f.fv j = f.fv0 j := by simp [FSt.fv, h]
theorem fv_slot (f : FSt) (j : Nat) (h : j < CB) : f.fv j = f.m j := by
  have h3 : j < CB3 := by have := cb_lt; have := cb2_lt; omega
  simp [FSt.fv, FSt.fv0, h, h3]
theorem fv_reg (f : FSt) (z : Nat) (hz : z < 18446744073709551616) : f.fv (CB2 + z) = f.r z := by
  have h1 : ¬ (CB2 + z < CB) := by unfold CB2 CB; omega
  have h2 : ¬ (CB2 + z < CB2) := by omega
  have h3 : CB2 + z < CB3 := by unfold CB3; omega
  simp [FSt.fv, FSt.fv0, h1, h2, h3]
theorem fv_const (f g : FSt) (j : Nat) (h1 : ¬ j < CB) (h2 : j < CB2) : f.fv j = g.fv j := by
  have h3 : j < CB3 := by have := cb2_lt; omega
  simp [FSt.fv, FSt.fv0, h1, h2, h3]
theorem fv_exp (f : FSt) (op j1 j2 : Nat) (h1 : j1 < K) (h2 : j2 < K) :
    f.fv (expCode op j1 j2) = opEval op (f.fv0 j1) (f.fv0 j2) := by
  have h3 : ¬ (expCode op j1 j2 < CB3) := by have := expCode_ge op j1 j2; omega
  simp only [FSt.fv, h3, ite_false, expOp_code _ _ _ h1 h2, expA_code _ _ _ h1 h2, expB_code _ _ _ h1 h2]

/-- 事実の第 1 成分 `x`: `x < SL` ならレジスタ x、そうでなければ枠 `x - SL`(枠 = 定数/レジスタ/枠の事実。avail のデッドストア・定数の枠) -/
def SL : Nat := 1000
def FSt.fl (f : FSt) (x : Nat) : W := if x < SL then f.r x else f.m (x - SL)

theorem fl_reg (f : FSt) (x : Nat) (h : x < SL) : f.fl x = f.r x := by simp [FSt.fl, h]
theorem fl_slot (f : FSt) (k : Nat) : f.fl (SL + k) = f.m k := by
  have : ¬ (SL + k < SL) := by omega
  simp [FSt.fl, this]

/-- 事実の第 2 成分に対応する記号の式 -/
def opE (op : Nat) (x y : E) : E := match op with | 0 => E.add x y | 1 => E.sub x y | 2 => E.mul x y | _ => E.smulh x y
def fvE0 (j : Nat) : E :=
  if j < CB then E.memv j else if j < CB2 then E.cst (BitVec.ofNat 64 (j - CB)) else E.inp (j - CB2)
def fvE (j : Nat) : E :=
  if j < CB3 then fvE0 j else opE (expOp j) (fvE0 (expA j)) (fvE0 (expB j))

theorem eval_opE (f0 : FSt) (op : Nat) (x y : E) : eval f0 (opE op x y) = opEval op (eval f0 x) (eval f0 y) := by
  unfold opE opEval
  match op with
  | 0 => simp [eval]
  | 1 => simp [eval]
  | 2 => simp [eval]
  | n + 3 => simp [eval]

theorem eval_fvE0 (f0 : FSt) (j : Nat) : eval f0 (fvE0 j) = f0.fv0 j := by
  unfold fvE0 FSt.fv0
  by_cases hc : j < CB
  · simp [hc, eval]
  · by_cases hc2 : j < CB2
    · simp [hc, hc2, eval]
    · simp [hc, hc2, eval]

theorem eval_fvE (f0 : FSt) (j : Nat) : eval f0 (fvE j) = f0.fv j := by
  unfold fvE FSt.fv
  by_cases hc : j < CB3
  · simp [hc, eval_fvE0]
  · simp only [hc, ite_false]; rw [eval_opE, eval_fvE0, eval_fvE0]

theorem refsReg_reg (a j : Nat) (h : refsReg j a = false) (x : CB2 ≤ j) (y : j < CB3) : j - CB2 ≠ a := by
  intro e
  have : refsReg j a = true := by simp [refsReg, opdR, x, y, e]
  rw [this] at h; exact absurd h (by simp)

theorem refsReg_exp (a j : Nat) (h : refsReg j a = false) (x : CB3 ≤ j) :
    opdR (expA j) a = false ∧ opdR (expB j) a = false := by
  have hn : decide (j < CB3) = false := by simp; omega
  have hx : decide (CB3 ≤ j) = true := by simpa using x
  simp only [refsReg, hn, hx, Bool.false_and, Bool.false_or, Bool.true_and, Bool.or_eq_false_iff] at h
  exact h

theorem noA_opE (a op : Nat) (x y : E) (hx : noA a x = true) (hy : noA a y = true) : noA a (opE op x y) = true := by
  unfold opE
  split <;> simp [noA, hx, hy]

theorem expA_lt (j : Nat) : expA j < CB3 := by unfold expA; rw [← K_eq]; exact Nat.mod_lt _ (by unfold K; omega)
theorem expB_lt (j : Nat) : expB j < CB3 := by unfold expB; rw [← K_eq]; exact Nat.mod_lt _ (by unfold K; omega)

theorem noA_fvE0 (a o : Nat) (ho : o < CB3) (h : opdR o a = false) : noA a (fvE0 o) = true := by
  unfold fvE0
  by_cases hc : o < CB
  · simp [hc, noA]
  · by_cases hc2 : o < CB2
    · simp [hc, hc2, noA]
    · by_cases hc3 : o < CB3
      · have : o - CB2 ≠ a := by
          intro e
          have : opdR o a = true := by simp [opdR, e, hc3, show CB2 ≤ o by omega]
          rw [this] at h; exact absurd h (by simp)
        simp only [hc, hc2, ite_false, noA]
        simpa using this
      · exact absurd ho hc3

theorem noA_fvE (a j : Nat) (h : refsReg j a = false) : noA a (fvE j) = true := by
  unfold fvE
  by_cases hc : j < CB3
  · simp only [hc, ite_true]
    apply noA_fvE0 _ _ hc
    have : opdR j a = false := by
      simp only [refsReg, hc, decide_true, Bool.true_and] at h
      cases h' : opdR j a with
      | false => rfl
      | true => rw [h'] at h; simp at h
    exact this
  · have h3 := refsReg_exp a j h (by omega)
    simp only [hc, ite_false]
    exact noA_opE _ _ _ _ (noA_fvE0 _ _ (expA_lt j) h3.1) (noA_fvE0 _ _ (expB_lt j) h3.2)

/-- 窓の入口で成り立つ事実 `(x, j)` = 「レジスタ x(`x ≥ SL` なら枠 x − SL)の値 = 枠 j の値(または定数・レジスタ)」を入れた初期の記号の状態 -/
def SS.initF (fs : List (Nat × Nat)) : SS :=
  { SS.init with
    r := fun x => if x < SL then (match fs.find? (fun p => p.1 == x) with | some p => fvE p.2 | none => E.inp x) else E.inp x
    m := fun k => if k < ORC then (match fs.find? (fun p => p.1 == SL + k) with | some p => fvE p.2 | none => E.memv k) else E.memv k }

theorem sound_initF (fs : List (Nat × Nat)) (f0 : FSt) (h : ∀ p ∈ fs, f0.fl p.1 = f0.fv p.2) :
    Sound f0 (SS.initF fs) f0 := by
  refine ⟨fun x => ?_, fun k => ?_, fun c => rfl⟩
  · simp only [SS.initF]
    by_cases hx : x < SL
    · simp only [hx, ite_true]
      cases hf : fs.find? (fun p => p.1 == x) with
      | none => rfl
      | some p =>
        have h1 := List.mem_of_find?_eq_some hf
        have h2 := List.find?_some hf
        simp only [beq_iff_eq] at h2
        have h3 := h p h1
        rw [h2] at h3
        simp only [FSt.fl, hx, ite_true] at h3
        rw [eval_fvE]; exact h3
    · simp only [hx, ite_false, eval]
  · simp only [SS.initF]
    by_cases hkO : k < ORC
    · simp only [hkO, ite_true]
      cases hf : fs.find? (fun p => p.1 == SL + k) with
      | none => rfl
      | some p =>
        have h1 := List.mem_of_find?_eq_some hf
        have h2 := List.find?_some hf
        simp only [beq_iff_eq] at h2
        have h3 := h p h1
        rw [h2] at h3
        have hx : ¬ (SL + k < SL) := by omega
        simp only [FSt.fl, hx, ite_false, Nat.add_sub_cancel_left] at h3
        rw [eval_fvE]; exact h3
    · simp only [hkO, ite_false, eval]

theorem tblOK_initF (fs : List (Nat × Nat)) : TblOK (SS.initF fs) := by
  intro k hk
  simp only [SS.initF]
  have : ¬ k < ORC := by omega
  simp [this]

theorem noA_initF (fs : List (Nat × Nat)) (a x : Nat) (hx : x ≠ a) (hfa : ∀ p ∈ fs, refsReg p.2 a = false) : noA a ((SS.initF fs).r x) = true := by
  simp only [SS.initF]
  by_cases hs : x < SL
  · simp only [hs, ite_true]
    cases hf : fs.find? (fun p => p.1 == x) with
    | none => simp [noA, hx]
    | some p => exact noA_fvE a _ (hfa p (List.mem_of_find?_eq_some hf))
  · simp [hs, noA, hx]

theorem noA_initFm (fs : List (Nat × Nat)) (a k : Nat) (hfa : ∀ p ∈ fs, refsReg p.2 a = false) : noA a ((SS.initF fs).m k) = true := by
  simp only [SS.initF]
  by_cases hkO : k < ORC
  · simp only [hkO, ite_true]
    cases hf : fs.find? (fun p => p.1 == SL + k) with
    | none => simp [noA]
    | some p => exact noA_fvE a _ (hfa p (List.mem_of_find?_eq_some hf))
  · simp [hkO, noA]

/-- 事実つきの窓の検査: `fs` は入口で成り立つ事実(`a` についての事実は入れない) -/
def winOKF (fs : List (Nat × Nat)) (a : Nat) (W W' : List FI) : Bool :=
  let s := symrun W (SS.initF fs)
  let s' := symrun W' (SS.initF fs)
  W.all FI.sy && W'.all FI.sy &&
  (dests W ++ dests W').all (fun x => x == a || (s.r x == s'.r x && noA a (s.r x))) &&
    s.k == s'.k && s.a == s'.a && s.b == s'.b && noA a s.a && noA a s.b &&
    (stores W ++ stores W').all (fun k => s.m k == s'.m k && noA a (s.m k))


theorem holds_fields (f g : FSt) (h : ∀ c : FCond, c.holds f = c.holds g) :
    f.n = g.n ∧ f.z = g.z ∧ f.c = g.c ∧ f.v = g.v := by
  have hn := h .mi; have hz := h .eq; have hc := h .cs; have hv := h .vs
  simp only [FCond.holds] at hn hz hc hv
  exact ⟨hn, hz, hc, hv⟩

theorem fv0_deq (a : Nat) (f g : FSt) (hd : DEqEx a f g) (o : Nat) (ho : o < CB3) (h : opdR o a = false) : g.fv0 o = f.fv0 o := by
  unfold FSt.fv0
  by_cases h1 : o < CB
  · simp [h1, hd.2.1]
  · by_cases h2 : o < CB2
    · simp [h1, h2]
    · simp only [h1, h2, ite_false]
      have : o - CB2 ≠ a := by
        intro e
        have : opdR o a = true := by simp [opdR, e, ho, show CB2 ≤ o by omega]
        rw [this] at h; exact absurd h (by simp)
      exact (hd.1 _ this).symm

/-- 窓の検査器の健全性: 検査を通れば、`a` だけが違う入力に対して `a` だけが違う出力 -/
theorem winOKF_sound (fs : List (Nat × Nat)) (a : Nat) (W W' : List FI) (hW : ∀ i ∈ W, i.nb = true) (hW' : ∀ i ∈ W', i.nb = true)
    (h : winOKF fs a W W' = true) : ∀ f g, (∀ p ∈ fs, p.1 ≠ a ∧ refsReg p.2 a = false ∧ f.fl p.1 = f.fv p.2) → DEqEx a f g → DEqEx a (fexec W f) (fexec W' g) := by
  intro f g hfs hd
  have hfa : ∀ p ∈ fs, refsReg p.2 a = false := fun p hp => (hfs p hp).2.1
  have hgs : ∀ p ∈ fs, g.fl p.1 = g.fv p.2 := fun p hp => by
    have hfa' := hfa p hp
    have e1 : g.fl p.1 = f.fl p.1 := by
      unfold FSt.fl
      by_cases hs : p.1 < SL
      · simp only [hs, ite_true]; exact (hd.1 _ (hfs p hp).1).symm
      · simp only [hs, ite_false]; rw [hd.2.1]
    have : g.fv p.2 = f.fv p.2 := by
      by_cases h3 : p.2 < CB3
      · rw [fv_lt _ _ h3, fv_lt _ _ h3]
        apply fv0_deq a f g hd _ h3
        have hn : decide (CB3 ≤ p.2) = false := by simp; omega
        simp only [refsReg, h3, hn, decide_true, Bool.true_and, Bool.false_and, Bool.or_false] at hfa'
        exact hfa'
      · have h4 := refsReg_exp a p.2 (hfa p hp) (by omega)
        simp only [FSt.fv, h3, ite_false]
        rw [fv0_deq a f g hd _ (expA_lt _) h4.1, fv0_deq a f g hd _ (expB_lt _) h4.2]
    rw [e1, this]; exact (hfs p hp).2.2
  have hsy : W.all FI.sy = true ∧ W'.all FI.sy = true := by
    simp only [winOKF, Bool.and_eq_true] at h; exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩
  have hsW : ∀ i ∈ W, i.sy = true := fun i hi => List.all_eq_true.mp hsy.1 i hi
  have hsW' : ∀ i ∈ W', i.sy = true := fun i hi => List.all_eq_true.mp hsy.2 i hi
  have hf := sound_run W hsW f (SS.initF fs) f (sound_initF fs f (fun p hp => (hfs p hp).2.2)) (tblOK_initF fs)
  have hg := sound_run W' hsW' g (SS.initF fs) g (sound_initF fs g hgs) (tblOK_initF fs)
  generalize hs : symrun W (SS.initF fs) = s at hf
  generalize hs' : symrun W' (SS.initF fs) = s' at hg
  simp only [winOKF, hs, hs', Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hall⟩, hk⟩, ha⟩, hb⟩, hna⟩, hnb⟩, hmm⟩ := h
  have hreg : ∀ x, x ≠ a → s.r x = s'.r x ∧ noA a (s.r x) = true := by
    intro x hx
    by_cases hmem : x ∈ dests W ++ dests W'
    · rcases hall x hmem with h1 | h1
      · exact absurd h1 hx
      · exact ⟨h1.1, h1.2⟩
    · have h1 : x ∉ dests W := fun e => hmem (List.mem_append_left _ e)
      have h2 : x ∉ dests W' := fun e => hmem (List.mem_append_right _ e)
      have e1 := symrun_frame W x h1 (SS.initF fs)
      have e2 := symrun_frame W' x h2 (SS.initF fs)
      rw [hs] at e1; rw [hs'] at e2
      rw [e1, e2]
      exact ⟨rfl, noA_initF fs a x hx hfa⟩
  have hmem : ∀ k, s.m k = s'.m k ∧ noA a (s.m k) = true := by
    intro k
    by_cases hmk : k ∈ stores W ++ stores W'
    · exact hmm k hmk
    · have h1 : k ∉ stores W := fun e => hmk (List.mem_append_left _ e)
      have h2 : k ∉ stores W' := fun e => hmk (List.mem_append_right _ e)
      have e1 := symrun_mframe W k h1 (SS.initF fs)
      have e2 := symrun_mframe W' k h2 (SS.initF fs)
      rw [hs] at e1; rw [hs'] at e2
      rw [e1, e2]
      exact ⟨rfl, noA_initFm fs a k hfa⟩
  have hfl : ∀ c : FCond, c.holds (fexec W f) = c.holds (fexec W' g) := by
    intro c
    rw [hf.2.2 c, hg.2.2 c, hk, ha, hb]
    rw [fstate_holds a f g hd s'.k (eval f s'.a) (eval f s'.b) c]
    rw [eval_congr a f g hd s'.a (by rw [← ha]; exact hna), eval_congr a f g hd s'.b (by rw [← hb]; exact hnb)]
  obtain ⟨hn, hz, hc, hv⟩ := holds_fields _ _ hfl
  refine ⟨?_, ?_, hn, hz, hc, hv, ?_⟩
  rotate_left 2
  · rw [fexec_iovf_sy W hsW, fexec_iovf_sy W' hsW']; exact hd.2.2.2.2.2.2
  · intro x hx
    rw [hf.1 x, hg.1 x, (hreg x hx).1, eval_congr a f g hd _ (by rw [← (hreg x hx).1]; exact (hreg x hx).2)]
  · funext k
    rw [hf.2.1 k, hg.2.1 k, (hmem k).1, eval_congr a f g hd _ (by rw [← (hmem k).1]; exact (hmem k).2)]


def winOK (a : Nat) (W W' : List FI) : Bool := winOKF [] a W W'

theorem winOK_sound (a : Nat) (W W' : List FI) (hW : ∀ i ∈ W, i.nb = true) (hW' : ∀ i ∈ W', i.nb = true)
    (h : winOK a W W' = true) : ∀ f g, DEqEx a f g → DEqEx a (fexec W f) (fexec W' g) :=
  fun f g hd => winOKF_sound [] a W W' hW hW' h f g (fun _ hp => absurd hp (by simp)) hd

/-! ## 検査器の例(`sign_peep.py` の置き換えの形) -/

-- P2: mov x9,#5; sub x0,x1,x9  →  sub x0,x1,#5   (x9 は死んでいる)
example : winOK 9 [FI.movi 9 5, FI.sub 0 1 9] [FI.subI 0 1 (BitVec.ofInt 64 5)] = true := by decide
-- P3: mov x9,x1; add x0,x9,x2  →  add x0,x1,x2
example : winOK 9 [FI.mov 9 1, FI.add 0 9 2] [FI.add 0 1 2] = true := by decide
-- P4: sub x9,x1,x2; mov x0,x9  →  sub x0,x1,x2
example : winOK 9 [FI.sub 9 1 2, FI.mov 0 9] [FI.sub 0 1 2] = true := by decide
-- P5: mov x3,x3 を消す
example : winOK 9 [FI.mov 3 3] [] = true := by decide
-- cmp への即値の畳み込み(旗が同じ)
example : winOK 9 [FI.movi 9 7, FI.cmpR 1 9] [FI.cmpI 1 (BitVec.ofInt 64 7)] = true := by decide
-- 間違った置き換えは通らない(x9 を後で使う・値が違う)
example : winOK 9 [FI.movi 9 5, FI.sub 0 1 9] [FI.subI 0 1 (BitVec.ofInt 64 6)] = false := by decide
example : winOK 9 [FI.mov 9 1, FI.add 0 9 2] [FI.add 0 9 2] = false := by decide

-- 呼び: 呼びが上書きするレジスタ(x9)への事前の書き込みは消せる。呼びが読むレジスタ(x0)は消せない
example : winOK 9 [FI.movi 9 1, FI.call 3] [FI.call 3] = true := by decide
example : winOK 0 [FI.movi 0 1, FI.call 3] [FI.call 3] = false := by decide
-- 呼びの先が違えば通らない
example : winOK 9 [FI.call 3] [FI.call 4] = false := by decide

end SirZF
