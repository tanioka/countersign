import SirZAsm
import SirZHeap

/-!
# L(リスト)を返す再帰の関数 `g` の組み立てコード(`gen_build`)の模型

`g : n ? n < 1 : 7 8 / (g (n - 1))~ 5` のように、深さが Int のカウンタで決まる L の再帰。文字列の `buildCode`(`gen_build_str`)と形が違う:
要る個数は最初に定数でまとめて数え(`mov x9,#k`)、要素は `mov x0,#c` + `blockT`(`ldr x9,[書く位置]; str x0,[x9]; add x9,x9,#8; str x9,[書く位置]`)で書く。
自分への直書きの呼びは `gCall`(文字列の `g` と同じ `intCall`)で、返った個数ぶん位置を進める(`addL`)。
-/

namespace SirZH
open SirZAsm

/-- L の組み立ての項: 定数の要素、自分への直書きの呼び(`cl` は呼びの中身) -/
inductive LIt
  | sc (c : Int)
  | call (cl : Array I3)
  /-- 変数の要素(`ldr x0,[cell]` で読んだ値を書く。底が `7 n` の形) -/
  | var (cell : Nat)

def LIt.wr (sh scur : Nat) : LIt → Array I3
  | .sc c => #[bb (I.movi 0 c)] ++ (blockT sh scur).toArray
  | .call cl => cl ++ #[bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)]
  | .var cell => #[bb (I.ldr 0 cell)] ++ (blockT sh scur).toArray

def lWr (sh scur : Nat) : List LIt → Array I3
  | [] => #[]
  | it :: r => it.wr sh scur ++ lWr sh scur r

/-- 変数 `n`(`gN`)の要素の目印。64 ビットの定数としては現れない値(`BitVec.ofInt 64 varMark = 0`)。
`cb` の中の `varMark` は、コードでは `ldr x0,[gN]` + `blockT`(変数を書く)、内容では `gN` の値になる(`substV`) -/
def varMark : Int := 2 ^ 64

def LIt.ofC (c : Int) : LIt := if c = varMark then LIt.var gN else LIt.sc c

/-- `cb` の目印を値 `v` に置き換えた内容 -/
def substV (cs : List Int) (v : Int) : List Int := cs.map (fun c => if c = varMark then v else c)

theorem substV_length (cs : List Int) (v : Int) : (substV cs v).length = cs.length := by simp [substV]

theorem substV_id (cs : List Int) (v : Int) (h : ∀ c ∈ cs, c ≠ varMark) : substV cs v = cs := by
  induction cs with
  | nil => rfl
  | cons c r ih =>
    simp only [substV, List.map_cons, List.cons.injEq]
    exact ⟨by simp [h c (by simp)], by simpa [substV] using ih (fun d hd => h d (by simp [hd]))⟩

theorem ofInt_varMark : BitVec.ofInt 64 varMark = BitVec.ofInt 64 0 := by decide +kernel

def lHasCall : List LIt → Bool
  | [] => false
  | .call _ :: _ => true
  | _ :: r => lHasCall r

def lCap (cap : Nat) (items : List LIt) : Array I3 :=
  if lHasCall items then #[I3.subR 10 10 9, bb (I.str 10 cap)] else #[]

/-- `gen_build` の全体(要る個数 `k` を定数で置く → 入るか → 入るなら左から書く → `x0` = 先頭・`x1` = 個数、入らなければ `x0 = x1 = 0`) -/
def lBuild (sh tot scur sdest slim cap k : Nat) (items : List LIt) : Array I3 :=
  #[bb (I.movi 9 k), bb (I.str 9 tot)] ++
    (#[bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10,
        I3.bhi ((lWr sh scur items).size + (shiftBlk sh).size + 7 + (lCap cap items).size)] ++
    (lCap cap items ++ (#[bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ (lWr sh scur items ++
    (#[bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh ++
    #[bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)]))))))

/-- 底の枝: 定数 `cb` の並び(`varMark` の要素は変数 `n` を書く) -/
def lBase (sh : Nat) (cb : List Int) : Array I3 :=
  lBuild sh gTot gSc gSd gSl gCap cb.length (cb.map LIt.ofC)

/-- 本体: 自己呼び + 定数 `ct` の並び -/
def lBodyC (sh : Nat) (ct : List Int) (t : Int) : Array I3 :=
  lBuild sh gTot gSc gSd gSl gCap ct.length (LIt.call (gCall t) :: ct.map LIt.sc)

def lBodyAll (sh : Nat) (cb ct : List Int) (t : Int) : Array I3 :=
  brGuard gN (lBase sh cb).size ++ (lBase sh cb ++ (#[bb (I.b ((lBodyC sh ct t).size + 1))] ++ lBodyC sh ct t))

/-- 関数全体(`enter`・前処理・枝の判定・底の枝・本体・`leave`・`ret`) -/
def lFrame (sh : Nat) (cb ct : List Int) (t : Int) : Array I3 := fnFrame gPre (lBodyAll sh cb ct t)


/-! ## `lBuild` の正しさ(呼びを含まない場合 = 底の枝)

定数 `cs` を並べる組み立ては、入る(`個数 ≤ slim`)なら先頭 `sdest` から `2^sh` バイトずつ `cs` を書き、`x0` = 先頭・`x1` = 個数で `b 3` で抜ける。
(入らない側の `bhi` の先は未証明。)分岐 `bhi` は「入る」の仮定で通らない側だけを通る。 -/

theorem runB_append (a b : List I3) (x : HSt) : runB (a ++ b) x = runB b (runB a x) := by
  simp [runB, List.foldl_append]

/-- 書き込みの並び: 位置 `p` から幅 `w` ずつ、定数 `cs` を順に書いた後のバイト領域 -/
def wrAll (w : Nat) (hb : Nat → BitVec 8) (p : Nat) : List Int → (Nat → BitVec 8)
  | [] => hb
  | c :: r => wrAll w (wrb hb p w (BitVec.ofInt 64 c).toNat) (p + w) r

theorem lSc_run (sh scur : Nat) (c : Int) (x : HSt) :
    let y := runB ((LIt.sc c).wr sh scur).toList x
    y.s.pc = x.s.pc + 5 ∧ y.hb = wrb x.hb (x.s.m scur).toNat (2 ^ sh) (BitVec.ofInt 64 c).toNat ∧
    y.s.m = (fun i => if i = scur then x.s.m scur + BitVec.ofNat 64 (2 ^ sh) else x.s.m i) ∧
    y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.lr = x.s.lr ∧ y.c = x.c ∧ y.s.z = x.s.z ∧ y.s.n = x.s.n ∧ y.s.v = x.s.v ∧
    (∀ i, i ≠ 0 → i ≠ 9 → y.s.r i = x.s.r i) := by
  simp [LIt.wr, blockT, runB, bb, step3, step2, step, St.set]
  intro i h0 h9; simp [h0, h9]

theorem lWrSc_run (sh scur : Nat) : ∀ (cs : List Int) (x y : HSt), (x.s.m scur).toNat + cs.length * 2 ^ sh < 2 ^ 64 →
    y = runB (lWr sh scur (cs.map LIt.sc)).toList x →
    y.s.pc = x.s.pc + 5 * cs.length ∧ y.hb = wrAll (2 ^ sh) x.hb (x.s.m scur).toNat cs ∧
    y.s.m = (fun i => if i = scur then x.s.m scur + BitVec.ofNat 64 (cs.length * 2 ^ sh) else x.s.m i) ∧
    y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.lr = x.s.lr ∧ y.c = x.c ∧ y.s.z = x.s.z ∧ y.s.n = x.s.n ∧ y.s.v = x.s.v ∧
    (∀ i, i ≠ 0 → i ≠ 9 → y.s.r i = x.s.r i) := by
  intro cs
  induction cs with
  | nil =>
    intro x y _ hy
    subst hy
    simp [lWr, runB, wrAll]
    funext i; split <;> simp_all
  | cons c r ih =>
    intro x y hq hy
    subst hy
    simp only [List.map_cons, lWr, Array.toList_append, runB_append]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := lSc_run sh scur c x
    generalize hx1 : runB ((LIt.sc c).wr sh scur).toList x = x1 at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hq
    have hs : 2 ^ sh < 2 ^ 64 := by omega
    have hm : (x1.s.m scur).toNat = (x.s.m scur).toNat + 2 ^ sh := by
      rw [a3]; simp only [if_true]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]
    have hq1 : (x1.s.m scur).toNat + r.length * 2 ^ sh < 2 ^ 64 := by
      rw [hm]; omega
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := ih x1 _ hq1 rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b1, a1]; simp only [List.length_cons]; omega
    · rw [b2, a2, hm]; simp [wrAll]
    · rw [b3, a3]; funext i
      by_cases hi : i = scur
      · subst hi; simp only [if_true]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        simp only [List.length_cons]; rw [Nat.succ_mul]; omega
      · simp [hi]
    · rw [b4, a4]
    · rw [b5, a5]
    · rw [b6, a6]
    · rw [b7, a7]
    · rw [b8, a8]
    · rw [b9, a9]
    · rw [b10, a10]
    · rw [b11, a11]
    · intro i h0 h9; rw [b12 i h0 h9, a12 i h0 h9]

theorem sub_of (P : Array I3) (b : Nat) (W pre L post : List I3) (hW : W = pre ++ L ++ post)
    (hP : ∀ k z, W[k]? = some z → P[b + k]? = some z) :
    ∀ k z, L[k]? = some z → P[b + pre.length + k]? = some z := by
  subst hW
  intro k z hk
  have := hP (pre.length + k) z (by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by exact (List.getElem?_eq_some_iff.mp hk).1)]
    exact hk)
  simpa [Nat.add_assoc] using this

theorem lHasCall_sc (cs : List Int) : lHasCall (cs.map LIt.sc) = false := by
  induction cs with
  | nil => rfl
  | cons c r ih => simp [lHasCall, ih]

theorem lWr_pc1 (sh scur : Nat) (cs : List Int) : ∀ i ∈ (lWr sh scur (cs.map LIt.sc)).toList, ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
  induction cs with
  | nil => intro i hi; simp [lWr] at hi
  | cons c r ih =>
    intro i hi y
    simp only [List.map_cons, lWr, Array.toList_append, List.mem_append] at hi
    rcases hi with hi | hi
    · simp [LIt.wr, blockT] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]
    · exact ih i hi y

theorem lHasCall_ofC (cs : List Int) : lHasCall (cs.map LIt.ofC) = false := by
  induction cs with
  | nil => rfl
  | cons c r ih =>
    simp only [List.map_cons, LIt.ofC]
    split <;> simp [lHasCall, ih]

theorem lWr_size_ofC (sh scur : Nat) (cs : List Int) : (lWr sh scur (cs.map LIt.ofC)).size = 5 * cs.length := by
  induction cs with
  | nil => simp [lWr]
  | cons c r ih =>
    simp only [List.map_cons, lWr, Array.size_append, List.length_cons] at ih ⊢
    rw [ih]
    by_cases h : c = varMark <;> simp [LIt.ofC, h, LIt.wr, blockT] <;> omega

theorem lWr_pc1_ofC (sh scur : Nat) (cs : List Int) : ∀ i ∈ (lWr sh scur (cs.map LIt.ofC)).toList, ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
  induction cs with
  | nil => intro i hi; simp [lWr] at hi
  | cons c r ih =>
    intro i hi y
    simp only [List.map_cons, lWr, Array.toList_append, List.mem_append] at hi
    rcases hi with hi | hi
    · by_cases h : c = varMark
      · simp [LIt.ofC, h, LIt.wr, blockT] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]
      · simp [LIt.ofC, h, LIt.wr, blockT] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]
    · exact ih i hi y

theorem lWr_notgt_ofC (sh scur : Nat) (cs : List Int) : ∀ z ∈ (lWr sh scur (cs.map LIt.ofC)).toList, z ≠ bb (I.bc Cond.eq 6) := by
  induction cs with
  | nil => intro z hz; simp [lWr] at hz
  | cons c r ih =>
    intro z hz
    simp only [List.map_cons, lWr, Array.toList_append, List.mem_append] at hz
    rcases hz with hz | hz
    · by_cases h : c = varMark <;> simp [LIt.ofC, h, LIt.wr, blockT] at hz <;>
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [bb]
    · exact ih z hz

/-- 変数入りの書き込み: `x.m gN = v` なら、`varMark` を `v.toInt` に置き換えた定数のときと同じ結果 -/
theorem lWrC_run (sh scur : Nat) (hne : gN ≠ scur) : ∀ (cs : List Int) (x y : HSt) (v : W), x.s.m gN = v →
    (x.s.m scur).toNat + cs.length * 2 ^ sh < 2 ^ 64 →
    y = runB (lWr sh scur (cs.map LIt.ofC)).toList x →
    y.s.pc = x.s.pc + 5 * cs.length ∧ y.hb = wrAll (2 ^ sh) x.hb (x.s.m scur).toNat (substV cs v.toInt) ∧
    y.s.m = (fun i => if i = scur then x.s.m scur + BitVec.ofNat 64 (cs.length * 2 ^ sh) else x.s.m i) ∧
    y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.lr = x.s.lr ∧ y.c = x.c ∧ y.s.z = x.s.z ∧ y.s.n = x.s.n ∧ y.s.v = x.s.v ∧
    (∀ i, i ≠ 0 → i ≠ 9 → y.s.r i = x.s.r i) := by
  intro cs
  induction cs with
  | nil =>
    intro x y v hv hq hy
    subst hy
    simp [lWr, runB, wrAll, substV]
    funext i; split <;> simp_all
  | cons c r ih =>
    intro x y v hv hq hy
    subst hy
    simp only [List.map_cons, lWr, Array.toList_append, runB_append]
    have key : runB ((LIt.ofC c).wr sh scur).toList x = runB ((LIt.sc (if c = varMark then v.toInt else c)).wr sh scur).toList x := by
      by_cases h : c = varMark
      · simp [LIt.ofC, h, LIt.wr, blockT, runB, bb, step3, step2, step, St.set, hv, BitVec.ofInt_toInt]
      · simp [LIt.ofC, h]
    rw [key]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := lSc_run sh scur (if c = varMark then v.toInt else c) x
    generalize hx1 : runB ((LIt.sc (if c = varMark then v.toInt else c)).wr sh scur).toList x = x1 at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    simp only [List.length_cons] at hq
    have e0 : (r.length + 1) * 2 ^ sh = r.length * 2 ^ sh + 2 ^ sh := by rw [Nat.add_mul]; simp
    have hs : 2 ^ sh < 2 ^ 64 := by omega
    have hm : (x1.s.m scur).toNat = (x.s.m scur).toNat + 2 ^ sh := by
      rw [a3]; simp only [ite_true]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]
    have hq1 : (x1.s.m scur).toNat + r.length * 2 ^ sh < 2 ^ 64 := by
      rw [hm]; omega
    have hv1 : x1.s.m gN = v := by rw [a3]; simp [hne, hv]
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := ih x1 _ v hv1 hq1 rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b1, a1]; simp only [List.length_cons]; omega
    · rw [b2, a2, hm]; simp [wrAll, substV]
    · rw [b3, a3]; funext i
      by_cases hi : i = scur
      · subst hi; simp only [ite_true]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        simp only [List.length_cons]; omega
      · simp [hi]
    · rw [b4, a4]
    · rw [b5, a5]
    · rw [b6, a6]
    · rw [b7, a7]
    · rw [b8, a8]
    · rw [b9, a9]
    · rw [b10, a10]
    · rw [b11, a11]
    · intro i h0 h9; rw [b12 i h0 h9, a12 i h0 h9]

theorem shiftBlk_pc1 (sh : Nat) : ∀ i ∈ (shiftBlk sh).toList, ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
  intro i hi y; unfold shiftBlk at hi
  split at hi <;> simp at hi
  subst hi; simp [step3]


theorem lBuildSc_toList (sh tot scur sdest slim cap k : Nat) (cs : List Int) :
    (lBuild sh tot scur sdest slim cap k (cs.map LIt.sc)).toList =
      [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++
      [I3.bhi ((lWr sh scur (cs.map LIt.sc)).size + (shiftBlk sh).size + 7 + 0)] ++
      ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ (lWr sh scur (cs.map LIt.sc)).toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList) ++
      [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] := by
  simp [lBuild, lCap, lHasCall_sc, Array.toList_append]


theorem guarded_ok (P : Array I3) (b : Nat) (L1 M T : List I3) (t : Nat)
    (hP : ∀ j z, (L1 ++ [I3.bhi t] ++ M ++ T)[j]? = some z → P[b + j]? = some z)
    (h1 : ∀ i ∈ L1, ∀ y, (step3 i y).s.pc = y.s.pc + 1) (hM : ∀ i ∈ M, ∀ y, (step3 i y).s.pc = y.s.pc + 1)
    (x : HSt) (hpc : x.s.pc = b) (hc : (runB L1 x).c = false) :
    Steps3 P x (runB M (step3 (I3.bhi t) (runB L1 x))) ∧
      (runB M (step3 (I3.bhi t) (runB L1 x))).s.pc = b + L1.length + 1 + M.length := by
  have hP1 := sub_of P b _ [] L1 ([I3.bhi t] ++ M ++ T) (by simp) hP
  have hPb := sub_of P b _ L1 [I3.bhi t] (M ++ T) (by simp) hP
  have hPM := sub_of P b _ (L1 ++ [I3.bhi t]) M T (by simp) hP
  simp only [List.length_nil, Nat.add_zero] at hP1
  obtain ⟨s1, p1⟩ := seq_ok P L1 b x hP1 h1 hpc
  have hb1 : P[b + L1.length]? = some (I3.bhi t) := by
    have := hPb 0 (I3.bhi t) (by simp); simpa using this
  have hx2 : (step3 (I3.bhi t) (runB L1 x)).s.pc = b + L1.length + 1 := by
    simp [step3, hc, p1]
  simp only [List.length_append, List.length_cons, List.length_nil] at hPM
  obtain ⟨s2, p2⟩ := seq_ok P M (b + L1.length + 1) (step3 (I3.bhi t) (runB L1 x))
    (fun k z hk => by have := hPM k z hk; simpa [Nat.add_assoc] using this) hM hx2
  exact ⟨s1.trans ((go1 _ (b + L1.length) (by rw [p1]) hb1).trans s2), p2⟩


theorem shiftBlk_run (sh : Nat) (x y : HSt) (hy : y = runB (shiftBlk sh).toList x) :
    y.s.pc = x.s.pc + (shiftBlk sh).size ∧ y.s.m = x.s.m ∧ y.hb = x.hb ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧
    y.s.lr = x.s.lr ∧ y.s.z = x.s.z ∧ y.s.n = x.s.n ∧ y.s.v = x.s.v ∧ y.s.r 0 = x.s.r 0 ∧
    (y.s.r 1).toNat = (x.s.r 1).toNat / 2 ^ sh ∧ (∀ i, i ≠ 1 → y.s.r i = x.s.r i) := by
  subst hy
  unfold shiftBlk
  by_cases h0 : sh = 0
  · subst h0; simp [runB]
  · simp only [h0, if_false]
    simp [runB, step3, St.set, BitVec.toNat_ushiftRight]
    constructor
    · exact Nat.shiftRight_eq_div_pow _ _
    · intro i hi h; exact absurd h hi

theorem getElem?_congr (P : Array I3) (i j : Nat) (h : i = j) (v : I3) (hh : P[i]? = some v) : P[j]? = some v := h ▸ hh

theorem bv_cancel (a b : BitVec 64) : a + b - a = b := by bv_omega

set_option maxHeartbeats 2000000 in
theorem lBuildSc_ok (sh tot scur sdest slim cap k : Nat) (cs : List Int) (hk : k = cs.length)
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest ∧ scur ≠ tot)
    (P : Array I3) (b : Nat)
    (hP : ∀ j z, (lBuild sh tot scur sdest slim cap k (cs.map LIt.sc))[j]? = some z → P[b + j]? = some z)
    (x : HSt) (hpc : x.s.pc = b)
    (hle : cs.length ≤ (x.s.m slim).toNat) (hov : (x.s.m sdest).toNat + cs.length * 2 ^ sh < 2 ^ 64) (hsh : sh < 64) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (lBuild sh tot scur sdest slim cap k (cs.map LIt.sc)).size ∧
      y.hb = wrAll (2 ^ sh) x.hb (x.s.m sdest).toNat cs ∧ y.s.r 0 = x.s.m sdest ∧ (y.s.r 1).toNat = cs.length ∧
      y.s.m = (fun i => if i = scur then x.s.m sdest + BitVec.ofNat 64 (cs.length * 2 ^ sh) else if i = tot then BitVec.ofNat 64 cs.length else x.s.m i) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.lr = x.s.lr ∧ y.s.z = x.s.z ∧ y.s.n = x.s.n ∧ y.s.v = x.s.v ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 9 → i ≠ 10 → y.s.r i = x.s.r i) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcell
  have hlen : cs.length < 2 ^ 64 := by
    have : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
    have : cs.length ≤ cs.length * 2 ^ sh := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hTL := lBuildSc_toList sh tot scur sdest slim cap k cs
  have hP' : ∀ j z, (lBuild sh tot scur sdest slim cap k (cs.map LIt.sc)).toList[j]? = some z → P[b + j]? = some z := by
    intro j z hz; apply hP j z; simpa using hz
  have hWrun := lWrSc_run sh scur cs
  have hWpc := lWr_pc1 sh scur cs
  have hSpc := shiftBlk_pc1 sh
  generalize hWr : (lWr sh scur (cs.map LIt.sc)) = Wr at hTL hP' hWrun hWpc
  have hkI : BitVec.toNat (BitVec.ofInt 64 (k : Int)) = k := by
    rw [hk]; simp [BitVec.toNat_ofInt]; exact hlen
  have hL1 : ∀ i ∈ ([bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] : List I3), ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
    intro i hi y; simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]
  have hM : ∀ i ∈ ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList : List I3), ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
    intro i hi y
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · rcases hi with rfl | rfl <;> simp [bb, step3, step2, step]
    · exact hWpc i hi y
    · rcases hi with rfl | rfl | rfl <;> simp [bb, step3, step2, step]
    · exact hSpc i hi y
  have hc : (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).c = false := by
    simp [runB, bb, step3, step2, step, St.set, c1.symm, hkI]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hTL2 : (lBuild sh tot scur sdest slim cap k (cs.map LIt.sc)).toList =
      [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++
      [I3.bhi (Wr.size + (shiftBlk sh).size + 7 + 0)] ++
      ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList) ++
      [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] := hTL
  obtain ⟨g1, g2⟩ := guarded_ok P b _ _ [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] (Wr.size + (shiftBlk sh).size + 7 + 0)
    (by rw [← hTL2]; exact hP') hL1 hM x hpc hc
  have f1 : (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.m = (fun i => if i = tot then BitVec.ofInt 64 (k : Int) else x.s.m i) := by
    funext i; simp [runB, bb, step3, step2, step, St.set]
  have f1' : (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).hb = x.hb ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).h = x.h ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).sp = x.sp ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.stk = x.s.stk ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.lr = x.s.lr ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.z = x.s.z ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.n = x.s.n ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.v = x.s.v ∧
      (∀ i, i ≠ 9 → i ≠ 10 → (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.r i = x.s.r i) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (intro i h9 h10) | skip
    all_goals simp [runB, bb, step3, step2, step, St.set, *]
  generalize hx1 : runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x = x1 at f1 f1' g1 g2 hc
  have hx2 : step3 (I3.bhi (Wr.size + (shiftBlk sh).size + 7 + 0)) x1 = { x1 with s := { x1.s with pc := x1.s.pc + 1 } } := by
    simp [step3, hc]
  rw [hx2] at g1 g2
  simp only [runB_append] at g1 g2
  obtain ⟨f1h, f1hh, f1sp, f1stk, f1lr, f1z, f1n, f1v, f1r⟩ := f1'
  have m1sd : x1.s.m sdest = x.s.m sdest := by rw [f1]; simp [c2.symm]
  generalize hxa : runB [bb (I.ldr 9 sdest), bb (I.str 9 scur)] { x1 with s := { x1.s with pc := x1.s.pc + 1 } } = xa at g1 g2
  have fa : xa.s.m = (fun i => if i = scur then x.s.m sdest else x1.s.m i) ∧ xa.hb = x1.hb ∧ xa.h = x1.h ∧ xa.sp = x1.sp ∧ xa.s.stk = x1.s.stk ∧
      xa.s.lr = x1.s.lr ∧ xa.c = x1.c ∧ xa.s.z = x1.s.z ∧ xa.s.n = x1.s.n ∧ xa.s.v = x1.s.v ∧ xa.s.pc = x1.s.pc + 3 ∧ 
      (∀ i, i ≠ 9 → xa.s.r i = x1.s.r i) := by
    rw [← hxa]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i; simp [runB, bb, step3, step2, step, St.set, m1sd]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro i h9; simp [runB, bb, step3, step2, step, St.set, h9]
  obtain ⟨fam, fahb, fah, fasp, fastk, falr, fac, faz, fan, fav, fapc, far⟩ := fa
  have mas : xa.s.m scur = x.s.m sdest := by rw [fam]; simp
  generalize hxb : runB Wr.toList xa = xb at g1 g2
  obtain ⟨wpc, whb, wm, wh, wsp, wstk, wlr, wc, wz, wn, wv, wr⟩ := hWrun xa xb (by rw [mas]; exact hov) hxb.symm
  have mb_sd : xb.s.m sdest = x.s.m sdest := by
    rw [wm]; simp [c4.symm, fam, m1sd]
  have mb_sc : xb.s.m scur = x.s.m sdest + BitVec.ofNat 64 (cs.length * 2 ^ sh) := by
    rw [wm]; simp [mas]
  generalize hxc : runB [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] xb = xc at g1 g2
  have fc : xc.s.m = xb.s.m ∧ xc.hb = xb.hb ∧ xc.h = xb.h ∧ xc.sp = xb.sp ∧ xc.s.stk = xb.s.stk ∧ xc.s.lr = xb.s.lr ∧ xc.s.z = xb.s.z ∧
      xc.s.n = xb.s.n ∧ xc.s.v = xb.s.v ∧ xc.s.pc = xb.s.pc + 3 ∧ xc.s.r 0 = xb.s.m sdest ∧
      xc.s.r 1 = xb.s.m scur - xb.s.m sdest ∧ (∀ i, i ≠ 0 → i ≠ 1 → xc.s.r i = xb.s.r i) := by
    rw [← hxc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [runB, bb, step3, step2, step, St.set]
    · simp [runB, bb, step3, step2, step, St.set]
    · intro i h0 h1
      simp only [runB, List.foldl_cons, List.foldl_nil, step3, bb, step2, step, St.set]
      simp [h0, h1]
  obtain ⟨fcm, fchb, fch, fcsp, fcstk, fclr, fcz, fcn, fcv, fcpc, fcr0, fcr1, fcr⟩ := fc
  have hr1 : xc.s.r 1 = BitVec.ofNat 64 (cs.length * 2 ^ sh) := by
    rw [fcr1, mb_sc, mb_sd, bv_cancel]
  have hr1n : (BitVec.ofNat 64 (cs.length * 2 ^ sh)).toNat = cs.length * 2 ^ sh := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hov)
  -- 最後の `b 3` と、旗の列
  have hPb3 := sub_of P b _ ([bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++
      [I3.bhi (Wr.size + (shiftBlk sh).size + 7 + 0)] ++ ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList)) [bb (I.b 3)] [bb (I.movi 0 0), bb (I.movi 1 0)]
    (by rw [hTL2]; simp [List.append_assoc]) hP'
  have hsz : (lBuild sh tot scur sdest slim cap k (cs.map LIt.sc)).size = 5 + 1 + ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList).length + 3 := by
    rw [← Array.length_toList, hTL2]; simp only [List.length_append, List.length_cons, List.length_nil]
  have hb3 : P[b + 5 + 1 + ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList).length]? = some (bb (I.b 3)) := by
    have := hPb3 0 (bb (I.b 3)) (by simp)
    exact getElem?_congr _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList]; omega) _ this
  generalize hxd : runB (shiftBlk sh).toList xc = x3 at g1 g2
  obtain ⟨dpc, dm, dhb, dh, dsp, dstk, dlr, dz, dn, dv, dr0, dr1, dr⟩ := shiftBlk_run sh xc x3 hxd.symm
  have hy1 : Steps3 P x3 (step3 (bb (I.b 3)) x3) := by
    refine go1 _ (b + 5 + 1 + ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList).length) ?_ hb3
    rw [g2]; simp only [List.length_cons, List.length_nil]
  have hs : step3 (bb (I.b 3)) x3 = { x3 with s := { x3.s with pc := x3.s.pc + 3 } } := by
    simp [bb, step3, step2, step]
  have hofI : BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 cs.length := by rw [hk]; simp
  have hdiv : cs.length * 2 ^ sh / 2 ^ sh = cs.length := Nat.mul_div_cancel _ (Nat.two_pow_pos sh)
  refine ⟨{ x3 with s := { x3.s with pc := x3.s.pc + 3 } }, by rw [← hs]; exact g1.trans hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only []; rw [g2, hsz]; simp only [List.length_cons, List.length_nil]; omega
  · simp only []; rw [dhb, fchb, whb, fahb, f1h, mas]
  · simp only []; rw [dr0, fcr0, mb_sd]
  · simp only []; rw [dr1, hr1, hr1n, hdiv]
  · simp only []; funext i; rw [dm, fcm, wm, fam, f1]
    by_cases h1 : i = scur
    · subst h1; simp [mas]
    · by_cases h2 : i = tot
      · subst h2; simp [h1, hofI]
      · simp [h1, h2]
  · simp only []; rw [dh, fch, wh, fah, f1hh]
  · simp only []; rw [dsp, fcsp, wsp, fasp, f1sp]
  · simp only []; rw [dstk, fcstk, wstk, fastk, f1stk]
  · simp only []; rw [dlr, fclr, wlr, falr, f1lr]
  · simp only []; rw [dz, fcz, wz, faz, f1z]
  · simp only []; rw [dn, fcn, wn, fan, f1n]
  · simp only []; rw [dv, fcv, wv, fav, f1v]
  · intro i h0 h1 h9 h10
    simp only []; rw [dr i h1, fcr i h0 h1, wr i h0 h9, far i h9, f1r i h9 h10]
theorem lBuildC_toList (sh tot scur sdest slim cap k : Nat) (cs : List Int) :
    (lBuild sh tot scur sdest slim cap k (cs.map LIt.ofC)).toList =
      [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++
      [I3.bhi ((lWr sh scur (cs.map LIt.ofC)).size + (shiftBlk sh).size + 7 + 0)] ++
      ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ (lWr sh scur (cs.map LIt.ofC)).toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList) ++
      [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] := by
  simp [lBuild, lCap, lHasCall_ofC, Array.toList_append]

set_option maxHeartbeats 2000000 in
theorem lBuildC_ok (sh tot scur sdest slim cap k : Nat) (cs : List Int) (hk : k = cs.length) (hv : gN ≠ tot ∧ gN ≠ scur)
    (hcell0 : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest ∧ scur ≠ tot)
    (P : Array I3) (b : Nat)
    (hP : ∀ j z, (lBuild sh tot scur sdest slim cap k (cs.map LIt.ofC))[j]? = some z → P[b + j]? = some z)
    (x : HSt) (hpc : x.s.pc = b)
    (hle : cs.length ≤ (x.s.m slim).toNat) (hov : (x.s.m sdest).toNat + cs.length * 2 ^ sh < 2 ^ 64) (hsh : sh < 64) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (lBuild sh tot scur sdest slim cap k (cs.map LIt.ofC)).size ∧
      y.hb = wrAll (2 ^ sh) x.hb (x.s.m sdest).toNat (substV cs (x.s.m gN).toInt) ∧ y.s.r 0 = x.s.m sdest ∧ (y.s.r 1).toNat = cs.length ∧
      y.s.m = (fun i => if i = scur then x.s.m sdest + BitVec.ofNat 64 (cs.length * 2 ^ sh) else if i = tot then BitVec.ofNat 64 cs.length else x.s.m i) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.lr = x.s.lr ∧ y.s.z = x.s.z ∧ y.s.n = x.s.n ∧ y.s.v = x.s.v ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 9 → i ≠ 10 → y.s.r i = x.s.r i) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hcell0
  have hlen : cs.length < 2 ^ 64 := by
    have : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
    have : cs.length ≤ cs.length * 2 ^ sh := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hTL := lBuildC_toList sh tot scur sdest slim cap k cs
  have hP' : ∀ j z, (lBuild sh tot scur sdest slim cap k (cs.map LIt.ofC)).toList[j]? = some z → P[b + j]? = some z := by
    intro j z hz; apply hP j z; simpa using hz
  have hWrun := lWrC_run sh scur hv.2 cs
  have hWpc := lWr_pc1_ofC sh scur cs
  have hSpc := shiftBlk_pc1 sh
  generalize hWr : (lWr sh scur (cs.map LIt.ofC)) = Wr at hTL hP' hWrun hWpc
  have hkI : BitVec.toNat (BitVec.ofInt 64 (k : Int)) = k := by
    rw [hk]; simp [BitVec.toNat_ofInt]; exact hlen
  have hL1 : ∀ i ∈ ([bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] : List I3), ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
    intro i hi y; simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]
  have hM : ∀ i ∈ ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList : List I3), ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
    intro i hi y
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · rcases hi with rfl | rfl <;> simp [bb, step3, step2, step]
    · exact hWpc i hi y
    · rcases hi with rfl | rfl | rfl <;> simp [bb, step3, step2, step]
    · exact hSpc i hi y
  have hc : (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).c = false := by
    simp [runB, bb, step3, step2, step, St.set, c1.symm, hkI]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hTL2 : (lBuild sh tot scur sdest slim cap k (cs.map LIt.ofC)).toList =
      [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++
      [I3.bhi (Wr.size + (shiftBlk sh).size + 7 + 0)] ++
      ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList) ++
      [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] := hTL
  obtain ⟨g1, g2⟩ := guarded_ok P b _ _ [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] (Wr.size + (shiftBlk sh).size + 7 + 0)
    (by rw [← hTL2]; exact hP') hL1 hM x hpc hc
  have f1 : (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.m = (fun i => if i = tot then BitVec.ofInt 64 (k : Int) else x.s.m i) := by
    funext i; simp [runB, bb, step3, step2, step, St.set]
  have f1' : (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).hb = x.hb ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).h = x.h ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).sp = x.sp ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.stk = x.s.stk ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.lr = x.s.lr ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.z = x.s.z ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.n = x.s.n ∧
      (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.v = x.s.v ∧
      (∀ i, i ≠ 9 → i ≠ 10 → (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.r i = x.s.r i) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (intro i h9 h10) | skip
    all_goals simp [runB, bb, step3, step2, step, St.set, *]
  generalize hx1 : runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x = x1 at f1 f1' g1 g2 hc
  have hx2 : step3 (I3.bhi (Wr.size + (shiftBlk sh).size + 7 + 0)) x1 = { x1 with s := { x1.s with pc := x1.s.pc + 1 } } := by
    simp [step3, hc]
  rw [hx2] at g1 g2
  simp only [runB_append] at g1 g2
  obtain ⟨f1h, f1hh, f1sp, f1stk, f1lr, f1z, f1n, f1v, f1r⟩ := f1'
  have m1sd : x1.s.m sdest = x.s.m sdest := by rw [f1]; simp [c2.symm]
  generalize hxa : runB [bb (I.ldr 9 sdest), bb (I.str 9 scur)] { x1 with s := { x1.s with pc := x1.s.pc + 1 } } = xa at g1 g2
  have fa : xa.s.m = (fun i => if i = scur then x.s.m sdest else x1.s.m i) ∧ xa.hb = x1.hb ∧ xa.h = x1.h ∧ xa.sp = x1.sp ∧ xa.s.stk = x1.s.stk ∧
      xa.s.lr = x1.s.lr ∧ xa.c = x1.c ∧ xa.s.z = x1.s.z ∧ xa.s.n = x1.s.n ∧ xa.s.v = x1.s.v ∧ xa.s.pc = x1.s.pc + 3 ∧ 
      (∀ i, i ≠ 9 → xa.s.r i = x1.s.r i) := by
    rw [← hxa]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i; simp [runB, bb, step3, step2, step, St.set, m1sd]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro i h9; simp [runB, bb, step3, step2, step, St.set, h9]
  obtain ⟨fam, fahb, fah, fasp, fastk, falr, fac, faz, fan, fav, fapc, far⟩ := fa
  have mas : xa.s.m scur = x.s.m sdest := by rw [fam]; simp
  generalize hxb : runB Wr.toList xa = xb at g1 g2
  obtain ⟨wpc, whb, wm, wh, wsp, wstk, wlr, wc, wz, wn, wv, wr⟩ := hWrun xa xb (x.s.m gN) (by rw [fam, f1]; simp [hv.1, hv.2, hv.1.symm, hv.2.symm]) (by rw [mas]; exact hov) hxb.symm
  have mb_sd : xb.s.m sdest = x.s.m sdest := by
    rw [wm]; simp [c4.symm, fam, m1sd]
  have mb_sc : xb.s.m scur = x.s.m sdest + BitVec.ofNat 64 (cs.length * 2 ^ sh) := by
    rw [wm]; simp [mas]
  generalize hxc : runB [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] xb = xc at g1 g2
  have fc : xc.s.m = xb.s.m ∧ xc.hb = xb.hb ∧ xc.h = xb.h ∧ xc.sp = xb.sp ∧ xc.s.stk = xb.s.stk ∧ xc.s.lr = xb.s.lr ∧ xc.s.z = xb.s.z ∧
      xc.s.n = xb.s.n ∧ xc.s.v = xb.s.v ∧ xc.s.pc = xb.s.pc + 3 ∧ xc.s.r 0 = xb.s.m sdest ∧
      xc.s.r 1 = xb.s.m scur - xb.s.m sdest ∧ (∀ i, i ≠ 0 → i ≠ 1 → xc.s.r i = xb.s.r i) := by
    rw [← hxc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [runB, bb, step3, step2, step, St.set]
    · simp [runB, bb, step3, step2, step, St.set]
    · intro i h0 h1
      simp only [runB, List.foldl_cons, List.foldl_nil, step3, bb, step2, step, St.set]
      simp [h0, h1]
  obtain ⟨fcm, fchb, fch, fcsp, fcstk, fclr, fcz, fcn, fcv, fcpc, fcr0, fcr1, fcr⟩ := fc
  have hr1 : xc.s.r 1 = BitVec.ofNat 64 (cs.length * 2 ^ sh) := by
    rw [fcr1, mb_sc, mb_sd, bv_cancel]
  have hr1n : (BitVec.ofNat 64 (cs.length * 2 ^ sh)).toNat = cs.length * 2 ^ sh := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hov)
  -- 最後の `b 3` と、旗の列
  have hPb3 := sub_of P b _ ([bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++
      [I3.bhi (Wr.size + (shiftBlk sh).size + 7 + 0)] ++ ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList)) [bb (I.b 3)] [bb (I.movi 0 0), bb (I.movi 1 0)]
    (by rw [hTL2]; simp [List.append_assoc]) hP'
  have hsz : (lBuild sh tot scur sdest slim cap k (cs.map LIt.ofC)).size = 5 + 1 + ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList).length + 3 := by
    rw [← Array.length_toList, hTL2]; simp only [List.length_append, List.length_cons, List.length_nil]
  have hb3 : P[b + 5 + 1 + ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList).length]? = some (bb (I.b 3)) := by
    have := hPb3 0 (bb (I.b 3)) (by simp)
    exact getElem?_congr _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList]; omega) _ this
  generalize hxd : runB (shiftBlk sh).toList xc = x3 at g1 g2
  obtain ⟨dpc, dm, dhb, dh, dsp, dstk, dlr, dz, dn, dv, dr0, dr1, dr⟩ := shiftBlk_run sh xc x3 hxd.symm
  have hy1 : Steps3 P x3 (step3 (bb (I.b 3)) x3) := by
    refine go1 _ (b + 5 + 1 + ([bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ Wr.toList ++
        [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList).length) ?_ hb3
    rw [g2]; simp only [List.length_cons, List.length_nil]
  have hs : step3 (bb (I.b 3)) x3 = { x3 with s := { x3.s with pc := x3.s.pc + 3 } } := by
    simp [bb, step3, step2, step]
  have hofI : BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 cs.length := by rw [hk]; simp
  have hdiv : cs.length * 2 ^ sh / 2 ^ sh = cs.length := Nat.mul_div_cancel _ (Nat.two_pow_pos sh)
  refine ⟨{ x3 with s := { x3.s with pc := x3.s.pc + 3 } }, by rw [← hs]; exact g1.trans hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only []; rw [g2, hsz]; simp only [List.length_cons, List.length_nil]; omega
  · simp only []; rw [dhb, fchb, whb, fahb, f1h, mas]
  · simp only []; rw [dr0, fcr0, mb_sd]
  · simp only []; rw [dr1, hr1, hr1n, hdiv]
  · simp only []; funext i; rw [dm, fcm, wm, fam, f1]
    by_cases h1 : i = scur
    · subst h1; simp [mas]
    · by_cases h2 : i = tot
      · subst h2; simp [h1, hofI]
      · simp [h1, h2]
  · simp only []; rw [dh, fch, wh, fah, f1hh]
  · simp only []; rw [dsp, fcsp, wsp, fasp, f1sp]
  · simp only []; rw [dstk, fcstk, wstk, fastk, f1stk]
  · simp only []; rw [dlr, fclr, wlr, falr, f1lr]
  · simp only []; rw [dz, fcz, wz, faz, f1z]
  · simp only []; rw [dn, fcn, wn, fan, f1n]
  · simp only []; rw [dv, fcv, wv, fav, f1v]
  · intro i h0 h1 h9 h10
    simp only []; rw [dr i h1, fcr i h0 h1, wr i h0 h9, far i h9, f1r i h9 h10]



/-- 底の枝 `lBase` の契約(`lBuildSc_ok` の `gTot/gSc/gSd/gSl/gCap` への具体化) -/
theorem lBase_ok (sh : Nat) (cb : List Int) (P : Array I3) (b : Nat)
    (hP : ∀ j z, (lBase sh cb)[j]? = some z → P[b + j]? = some z)
    (x : HSt) (hpc : x.s.pc = b)
    (hle : cb.length ≤ (x.s.m gSl).toNat) (hov : (x.s.m gSd).toNat + cb.length * 2 ^ sh < 2 ^ 64) (hsh : sh < 64) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (lBase sh cb).size ∧
      y.hb = wrAll (2 ^ sh) x.hb (x.s.m gSd).toNat (substV cb (x.s.m gN).toInt) ∧ y.s.r 0 = x.s.m gSd ∧ (y.s.r 1).toNat = cb.length ∧
      y.s.m = (fun i => if i = gSc then x.s.m gSd + BitVec.ofNat 64 (cb.length * 2 ^ sh) else if i = gTot then BitVec.ofNat 64 cb.length else x.s.m i) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.lr = x.s.lr ∧ y.s.z = x.s.z ∧ y.s.n = x.s.n ∧ y.s.v = x.s.v ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 9 → i ≠ 10 → y.s.r i = x.s.r i) :=
  lBuildC_ok sh gTot gSc gSd gSl gCap cb.length cb rfl (by decide) (by decide) P b hP x hpc hle hov hsh


/-! ## 自己呼びを含む場合(本体 `lBodyC`)

前置き(`lPre_ok`)→ 上限を呼びへ渡す(`cap` = `slim - 定数の個数`)→ 呼び(`CallOkT`: 置き場 `[sdest, sdest + r·2^sh)` に像を書いて `x1 = r`)→ `scur` を `r` 語進める → 定数を書く(`lWrSc_run`)→ 後始末(`lTail_ok`)。 -/

theorem lPre_ok (P : Array I3) (b tot slim k t : Nat) (hts : tot ≠ slim)
    (hP : ∀ j z, ([bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++ [I3.bhi t] : List I3)[j]? = some z → P[b + j]? = some z)
    (x : HSt) (hpc : x.s.pc = b) (hk : k < 2 ^ 64) (hle : k ≤ (x.s.m slim).toNat) :
    ∃ x2 : HSt, Steps3 P x x2 ∧ x2.s.pc = b + 6 ∧ x2.s.m = (fun i => if i = tot then BitVec.ofInt 64 (k : Int) else x.s.m i) ∧
      x2.hb = x.hb ∧ x2.h = x.h ∧ x2.sp = x.sp ∧ x2.s.stk = x.s.stk ∧ x2.s.lr = x.s.lr ∧ x2.s.z = x.s.z ∧ x2.s.n = x.s.n ∧ x2.s.v = x.s.v ∧
      x2.s.r 9 = BitVec.ofInt 64 (k : Int) ∧ x2.s.r 10 = x.s.m slim ∧ (∀ i, i ≠ 9 → i ≠ 10 → x2.s.r i = x.s.r i) := by
  have hkI : BitVec.toNat (BitVec.ofInt 64 (k : Int)) = k := by
    simp [BitVec.toNat_ofInt]; exact hk
  have h5 := seq_ok P [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] b x
    (fun j z hz => hP j z (by
      have hj := (List.getElem?_eq_some_iff.mp hz).1
      rw [List.getElem?_append_left (by simpa using hj)]; exact hz))
    (by intro i hi y; simp at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]) hpc
  obtain ⟨g1, p1⟩ := h5
  have hc : (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).c = false := by
    simp [runB, bb, step3, step2, step, St.set, hts, hts.symm, hkI]
    rw [Nat.mod_eq_of_lt hk]; exact hle
  have hb1 : P[b + 5]? = some (I3.bhi t) := by
    have := hP 5 (I3.bhi t) (by simp); simpa using this
  refine ⟨step3 (I3.bhi t) (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x),
    g1.trans (go1 _ (b + 5) (by simpa using p1) hb1), ?_⟩
  simp only [List.length_cons, List.length_nil] at p1
  have e : step3 (I3.bhi t) (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x)
      = { runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x with
          s := { (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s with
                 pc := (runB [bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] x).s.pc + 1 } } := by
    simp [step3, hc]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only []; omega
  · funext i; simp [runB, bb, step3, step2, step, St.set]
  all_goals first | rfl | skip
  · simp [runB, bb, step3, step2, step, St.set, hts, hts.symm]
  · simp [runB, bb, step3, step2, step, St.set, hts, hts.symm]
  · intro i h9 h10; simp [runB, bb, step3, step2, step, St.set, h9, h10]

/-- 後始末(`x0` = 先頭・`x1` = 個数 → 右へ詰める → `b 3` で抜ける) -/
theorem lTail_ok (P : Array I3) (b sh sdest scur n : Nat) (hsd : sdest ≠ scur) (hsh : sh < 64)
    (hP : ∀ j z, ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)] : List I3)[j]? = some z → P[b + j]? = some z)
    (z : HSt) (hpc : z.s.pc = b) (D : W) (hmsd : z.s.m sdest = D) (hmsc : z.s.m scur = D + BitVec.ofNat 64 (n * 2 ^ sh))
    (hn : n * 2 ^ sh < 2 ^ 64) :
    ∃ y : HSt, Steps3 P z y ∧ y.s.pc = b + 3 + (shiftBlk sh).size + 3 ∧ y.s.m = z.s.m ∧ y.hb = z.hb ∧ y.h = z.h ∧ y.sp = z.sp ∧
      y.s.stk = z.s.stk ∧ y.s.lr = z.s.lr ∧ y.s.z = z.s.z ∧ y.s.n = z.s.n ∧ y.s.v = z.s.v ∧ y.s.r 0 = D ∧ (y.s.r 1).toNat = n ∧
      (∀ i, i ≠ 0 → i ≠ 1 → y.s.r i = z.s.r i) := by
  have hq := sub_of P b _ [] ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList) [bb (I.b 3)] (by simp) hP
  have hPc : ∀ k z', ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList)[k]? = some z' → P[b + k]? = some z' := by
    simpa using hq
  obtain ⟨g1, p1⟩ := seq_ok P ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList) b z hPc
    (by intro i hi y; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (rfl | rfl | rfl) | hi
        · simp [bb, step3, step2, step]
        · simp [bb, step3, step2, step]
        · simp [step3]
        · exact shiftBlk_pc1 sh i hi y) hpc
  have hb3 : P[b + (3 + (shiftBlk sh).size)]? = some (bb (I.b 3)) := by
    have := hP (3 + (shiftBlk sh).size) (bb (I.b 3)) (by
      rw [List.getElem?_append_right (by simp; omega)]
      rw [show 3 + (shiftBlk sh).size - (([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList : List I3).length) = 0 by simp; omega]
      rfl)
    simpa using this
  simp only [List.length_append, Array.length_toList, List.length_cons, List.length_nil] at p1
  generalize hxc : runB [bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] z = xc at g1 p1
  have hrun : runB ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList) z = runB (shiftBlk sh).toList xc := by
    rw [runB_append, hxc]
  rw [hrun] at g1 p1
  have fc : xc.s.m = z.s.m ∧ xc.hb = z.hb ∧ xc.h = z.h ∧ xc.sp = z.sp ∧ xc.s.stk = z.s.stk ∧ xc.s.lr = z.s.lr ∧ xc.s.z = z.s.z ∧
      xc.s.n = z.s.n ∧ xc.s.v = z.s.v ∧ xc.s.pc = z.s.pc + 3 ∧ xc.s.r 0 = z.s.m sdest ∧
      xc.s.r 1 = z.s.m scur - z.s.m sdest ∧ (∀ i, i ≠ 0 → i ≠ 1 → xc.s.r i = z.s.r i) := by
    rw [← hxc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [runB, bb, step3, step2, step, St.set]
    · simp [runB, bb, step3, step2, step, St.set]
    · intro i h0 h1
      simp only [runB, List.foldl_cons, List.foldl_nil, step3, bb, step2, step, St.set]
      simp [h0, h1]
  obtain ⟨fcm, fchb, fch, fcsp, fcstk, fclr, fcz, fcn, fcv, fcpc, fcr0, fcr1, fcr⟩ := fc
  have hr1 : xc.s.r 1 = BitVec.ofNat 64 (n * 2 ^ sh) := by
    rw [fcr1, hmsc, hmsd, bv_cancel]
  have hr1n : (BitVec.ofNat 64 (n * 2 ^ sh)).toNat = n * 2 ^ sh := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have hdiv : n * 2 ^ sh / 2 ^ sh = n := Nat.mul_div_cancel _ (Nat.two_pow_pos sh)
  generalize hx3 : runB (shiftBlk sh).toList xc = x3 at g1 p1
  obtain ⟨dpc, dm, dhb, dh, dsp, dstk, dlr, dz, dn, dv, dr0, dr1, dr⟩ := shiftBlk_run sh xc x3 hx3.symm
  have hy1 : Steps3 P x3 (step3 (bb (I.b 3)) x3) := by
    refine go1 _ (b + (3 + (shiftBlk sh).size)) ?_ hb3
    rw [p1]
  have hs : step3 (bb (I.b 3)) x3 = { x3 with s := { x3.s with pc := x3.s.pc + 3 } } := by
    simp [bb, step3, step2, step]
  refine ⟨{ x3 with s := { x3.s with pc := x3.s.pc + 3 } }, by rw [← hs]; exact g1.trans hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only []; rw [p1]; omega
  · simp only []; rw [dm, fcm]
  · simp only []; rw [dhb, fchb]
  · simp only []; rw [dh, fch]
  · simp only []; rw [dsp, fcsp]
  · simp only []; rw [dstk, fcstk]
  · simp only []; rw [dlr, fclr]
  · simp only []; rw [dz, fcz]
  · simp only []; rw [dn, fcn]
  · simp only []; rw [dv, fcv]
  · simp only []; rw [dr0, fcr0, hmsd]
  · simp only []; rw [dr1, hr1, hr1n, hdiv]
  · intro i h0 h1; simp only []; rw [dr i h1, fcr i h0 h1]
theorem bv_sub_toNat (a b : BitVec 64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by bv_omega
theorem shl_ofNat (v : BitVec 64) (sh : Nat) : v <<< sh = BitVec.ofNat 64 (v.toNat * 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
theorem add_ofNat_toNat (D : BitVec 64) (n : Nat) (h : D.toNat + n < 2 ^ 64) : (D + BitVec.ofNat 64 n).toNat = D.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem lBuildCall_toList (sh tot scur sdest slim cap k : Nat) (cl : Array I3) (cs : List Int) :
    (lBuild sh tot scur sdest slim cap k (LIt.call cl :: cs.map LIt.sc)).toList =
      ([bb (I.movi 9 k), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++
        [I3.bhi ((lWr sh scur (LIt.call cl :: cs.map LIt.sc)).size + (shiftBlk sh).size + 7 + 2)]) ++
      ([I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ cl.toList ++
          [bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)] ++ (lWr sh scur (cs.map LIt.sc)).toList ++
          ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)]) ++
          [bb (I.movi 0 0), bb (I.movi 1 0)]) := by
  simp [lBuild, lCap, lHasCall, lWr, LIt.wr, Array.toList_append, List.append_assoc]

theorem lWr_size_sc (sh scur : Nat) (cs : List Int) : (lWr sh scur (cs.map LIt.sc)).size = 5 * cs.length := by
  induction cs with
  | nil => simp [lWr]
  | cons c r ih =>
    simp only [List.map_cons, lWr, Array.size_append, List.length_cons, ih]
    simp [LIt.wr, blockT]; omega

set_option maxHeartbeats 4000000 in
theorem lBuildCall_ok (sh tot scur sdest slim cap : Nat) (cl : Array I3) (cs : List Int) (r : Nat) (ob : List (BitVec 8))
    (sr : Nat → Option (BitVec 8)) (S Tmp Fr : Nat → Prop) (M0 : Nat → W) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop)
    (hcall : CallOkT sh scur cap Fr Tmp S M0 Env Pr (BIt.call cl r ob sr)) (hsh : sh < 64)
    (hcell : tot ≠ slim ∧ tot ≠ sdest ∧ scur ≠ slim ∧ scur ≠ sdest ∧ scur ≠ tot ∧ cap ≠ tot ∧ cap ≠ scur ∧ cap ≠ slim ∧ cap ≠ sdest)
    (hSS : ∀ k, S k → k ≠ tot ∧ k ≠ scur ∧ k ≠ cap)
    (hTT : ∀ j, Tmp j → j ≠ tot ∧ j ≠ scur ∧ j ≠ cap ∧ j ≠ sdest ∧ j ≠ slim)
    (P : Array I3) (b : Nat)
    (hP : ∀ j z, (lBuild sh tot scur sdest slim cap cs.length (LIt.call cl :: cs.map LIt.sc))[j]? = some z → P[b + j]? = some z)
    (hEnv : Env P (b + 10))
    (x : HSt) (hpc : x.s.pc = b) (hPr : Pr (x.s.m sdest).toNat) (hsr : ∀ k v, sr k = some v → x.hb k = v)
    (hob : ob.length = r * 2 ^ sh) (hS : ∀ k, S k → x.s.m k = M0 k)
    (hle : r + cs.length ≤ (x.s.m slim).toNat) (hov : (x.s.m sdest).toNat + (r + cs.length) * 2 ^ sh < 2 ^ 64) :
    ∃ (y : HSt) (hb1 : Nat → BitVec 8), Steps3 P x y ∧
      y.s.pc = b + (lBuild sh tot scur sdest slim cap cs.length (LIt.call cl :: cs.map LIt.sc)).size ∧
      (∀ j, j < r * 2 ^ sh → ob[j]? = some (hb1 ((x.s.m sdest).toNat + j))) ∧
      (∀ kk, (∀ j, j < r * 2 ^ sh → kk ≠ (x.s.m sdest).toNat + j) → ¬ Fr kk → hb1 kk = x.hb kk) ∧
      y.hb = wrAll (2 ^ sh) hb1 ((x.s.m sdest).toNat + r * 2 ^ sh) cs ∧ y.s.r 0 = x.s.m sdest ∧ (y.s.r 1).toNat = r + cs.length ∧
      y.s.m scur = x.s.m sdest + BitVec.ofNat 64 ((r + cs.length) * 2 ^ sh) ∧ y.s.m tot = BitVec.ofNat 64 cs.length ∧
      y.s.m cap = x.s.m slim - BitVec.ofNat 64 cs.length ∧
      (∀ j, ¬ Tmp j → j ≠ scur → j ≠ tot → j ≠ cap → y.s.m j = x.s.m j) ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcell
  have hw1 : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
  have hlen : cs.length < 2 ^ 64 := by
    have : (r + cs.length) ≤ (r + cs.length) * 2 ^ sh := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hTL := lBuildCall_toList sh tot scur sdest slim cap cs.length cl cs
  have hP' : ∀ j z, (lBuild sh tot scur sdest slim cap cs.length (LIt.call cl :: cs.map LIt.sc)).toList[j]? = some z → P[b + j]? = some z := by
    intro j z hz; apply hP j z; simpa using hz
  have hWrun := lWrSc_run sh scur cs
  have hWpc := lWr_pc1 sh scur cs
  have hWsz := lWr_size_sc sh scur cs
  have hsz : (lBuild sh tot scur sdest slim cap cs.length (LIt.call cl :: cs.map LIt.sc)).size = 19 + cl.size + 5 * cs.length + (shiftBlk sh).size := by
    rw [← Array.length_toList, hTL]
    simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList, hWsz]; omega
  generalize ht : (lWr sh scur (LIt.call cl :: cs.map LIt.sc)).size + (shiftBlk sh).size + 7 + 2 = t at hTL
  generalize hWr : lWr sh scur (cs.map LIt.sc) = Wr at hTL hWrun hWpc hWsz
  have hPre := sub_of P b _ [] ([bb (I.movi 9 cs.length), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++ [I3.bhi t])
    ([I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ cl.toList ++
          [bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)] ++ Wr.toList ++
          ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)]) ++
          [bb (I.movi 0 0), bb (I.movi 1 0)]) (by rw [hTL]; simp [List.append_assoc]) hP'
  have hA1 := sub_of P b _ ([bb (I.movi 9 cs.length), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++ [I3.bhi t])
    [I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)]
    (cl.toList ++ [bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)] ++ Wr.toList ++
          ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)]) ++
          [bb (I.movi 0 0), bb (I.movi 1 0)]) (by rw [hTL]; simp [List.append_assoc]) hP'
  have hCl := sub_of P b _ ([bb (I.movi 9 cs.length), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++ [I3.bhi t] ++
      [I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)]) cl.toList
    ([bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)] ++ Wr.toList ++
          ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)]) ++
          [bb (I.movi 0 0), bb (I.movi 1 0)]) (by rw [hTL]; simp [List.append_assoc]) hP'
  have hA2 := sub_of P b _ ([bb (I.movi 9 cs.length), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++ [I3.bhi t] ++
      [I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ cl.toList)
    [bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)]
    (Wr.toList ++ ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)]) ++
          [bb (I.movi 0 0), bb (I.movi 1 0)]) (by rw [hTL]; simp [List.append_assoc]) hP'
  have hWp := sub_of P b _ ([bb (I.movi 9 cs.length), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++ [I3.bhi t] ++
      [I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ cl.toList ++
      [bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)]) Wr.toList
    (([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)]) ++
          [bb (I.movi 0 0), bb (I.movi 1 0)]) (by rw [hTL]; simp [List.append_assoc]) hP'
  have hTail := sub_of P b _ ([bb (I.movi 9 cs.length), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++ [I3.bhi t] ++
      [I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)] ++ cl.toList ++
      [bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)] ++ Wr.toList)
    ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)])
    [bb (I.movi 0 0), bb (I.movi 1 0)] (by rw [hTL]; simp [List.append_assoc]) hP'
  -- 位置を数に直す
  have hPre' : ∀ j z, ([bb (I.movi 9 cs.length), bb (I.str 9 tot), bb (I.ldr 9 tot), bb (I.ldr 10 slim), I3.cmpH 9 10] ++ [I3.bhi t] : List I3)[j]? = some z → P[b + j]? = some z := by
    intro j z hz; simpa using hPre j z hz
  have hA1' : ∀ j z, ([I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)] : List I3)[j]? = some z → P[b + 6 + j]? = some z := by
    intro j z hz; exact getElem?_congr P _ _ (by simp only [List.length_append, List.length_cons, List.length_nil] <;> omega) z (hA1 j z hz)
  have hCl' : ∀ j z, cl.toList[j]? = some z → P[b + 10 + j]? = some z := by
    intro j z hz; exact getElem?_congr P _ _ (by simp only [List.length_append, List.length_cons, List.length_nil] <;> omega) z (hCl j z hz)
  have hA2' : ∀ j z, ([bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)] : List I3)[j]? = some z → P[b + (10 + cl.size) + j]? = some z := by
    intro j z hz; exact getElem?_congr P _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList] <;> omega) z (hA2 j z hz)
  have hWp' : ∀ j z, Wr.toList[j]? = some z → P[b + (13 + cl.size) + j]? = some z := by
    intro j z hz; exact getElem?_congr P _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList] <;> omega) z (hWp j z hz)
  have hTail' : ∀ j z, ([bb (I.ldr 0 sdest), bb (I.ldr 1 scur), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)] : List I3)[j]? = some z →
      P[b + (13 + cl.size + 5 * cs.length) + j]? = some z := by
    intro j z hz; exact getElem?_congr P _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList] <;> omega) z (hTail j z hz)
  have hle' : cs.length ≤ (x.s.m slim).toNat := by omega
  obtain ⟨x2, g2, p2, m2, hb2, h2, sp2, stk2, lr2, z2, n2, v2, r9, r10, rr2⟩ :=
    lPre_ok P b tot slim cs.length t c1 hPre' x hpc hlen hle'
  have hA1pc : ∀ i ∈ ([I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)] : List I3), ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
    intro i hi y; simp at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]
  obtain ⟨g3, p3⟩ := seq_ok P _ (b + 6) x2 hA1' hA1pc (by rw [p2])
  generalize hx3 : runB [I3.subR 10 10 9, bb (I.str 10 cap), bb (I.ldr 9 sdest), bb (I.str 9 scur)] x2 = x3 at g3 p3
  have msd2 : x2.s.m sdest = x.s.m sdest := by rw [m2]; simp [c2.symm]
  have fa : x3.s.m = (fun i => if i = scur then x.s.m sdest else if i = cap then x.s.m slim - BitVec.ofInt 64 (cs.length : Int) else x2.s.m i) ∧
      x3.hb = x2.hb ∧ x3.h = x2.h ∧ x3.sp = x2.sp ∧ x3.s.stk = x2.s.stk ∧ x3.s.lr = x2.s.lr := by
    rw [← hx3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i; simp [runB, bb, step3, step2, step, St.set, c9, c9.symm, r9, r10, msd2]
    all_goals rfl
  obtain ⟨fam, fahb, fah, fasp, fastk, falr⟩ := fa
  have hkI : BitVec.toNat (BitVec.ofInt 64 (cs.length : Int)) = cs.length := by
    simp [BitVec.toNat_ofInt]; exact hlen
  have hofI : BitVec.ofInt 64 (cs.length : Int) = BitVec.ofNat 64 cs.length := by simp
  have m3scur : x3.s.m scur = x.s.m sdest := by rw [fam]; simp
  have m3cap : x3.s.m cap = x.s.m slim - BitVec.ofNat 64 cs.length := by rw [fam, ← hofI]; simp [c7]
  have m3tot : x3.s.m tot = BitVec.ofNat 64 cs.length := by rw [fam, m2, ← hofI]; simp [c5.symm, c6.symm]
  have m3o : ∀ i, i ≠ scur → i ≠ cap → i ≠ tot → x3.s.m i = x.s.m i := by
    intro i h1 h2 h3; rw [fam, m2]; simp [h1, h2, h3]
  have m3sd : x3.s.m sdest = x.s.m sdest := m3o sdest c4.symm c9.symm c2.symm
  have m3sl : x3.s.m slim = x.s.m slim := m3o slim c3.symm c8.symm c1.symm
  have hcap3 : (x3.s.m cap).toNat = (x.s.m slim).toNat - cs.length := by
    rw [m3cap, bv_sub_toNat]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]; exact hle'
  have hcl : ∀ k z, cl[k]? = some z → P[b + 10 + k]? = some z := by
    intro k z hk; apply hCl' k z; simpa using hk
  have hS3 : ∀ k, S k → x3.s.m k = M0 k := by
    intro k hk; obtain ⟨a1, a2, a3⟩ := hSS k hk
    rw [m3o k a2 a3 a1]; exact hS k hk
  obtain ⟨x4, g4, p4, r1, hbob, hbfr, hm4, h4, sp4, stk4⟩ := hcall P (b + 10) hEnv hcl x3 (by rw [p3]; simp) (by rw [m3scur]; exact hPr)
    (by rw [fahb, hb2]; exact hsr) (by rw [hcap3]; omega) hob hS3
  have m4 : ∀ j, ¬ Tmp j → x4.s.m j = x3.s.m j := hm4
  have nT : ∀ j, j ≠ tot → j ≠ scur → j ≠ cap → j ≠ sdest → j ≠ slim → ¬ Tmp j ∨ True := fun _ _ _ _ _ _ => Or.inr trivial
  have hnT : ∀ j, j = tot ∨ j = scur ∨ j = cap ∨ j = sdest ∨ j = slim → ¬ Tmp j := by
    intro j hj hT; obtain ⟨a1, a2, a3, a4, a5⟩ := hTT j hT
    rcases hj with h | h | h | h | h
    · exact a1 h
    · exact a2 h
    · exact a3 h
    · exact a4 h
    · exact a5 h
  have m4scur : x4.s.m scur = x.s.m sdest := by rw [m4 scur (hnT _ (Or.inr (Or.inl rfl))), m3scur]
  have m4sd : x4.s.m sdest = x.s.m sdest := by rw [m4 sdest (hnT _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), m3sd]
  have m4tot : x4.s.m tot = BitVec.ofNat 64 cs.length := by rw [m4 tot (hnT _ (Or.inl rfl)), m3tot]
  have m4cap : x4.s.m cap = x.s.m slim - BitVec.ofNat 64 cs.length := by rw [m4 cap (hnT _ (Or.inr (Or.inr (Or.inl rfl)))), m3cap]
  have hA2pc : ∀ i ∈ ([bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)] : List I3), ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
    intro i hi y; simp at hi
    rcases hi with rfl | rfl | rfl <;> simp [bb, step3, step2, step]
  obtain ⟨g5, p5⟩ := seq_ok P _ (b + (10 + cl.size)) x4 hA2' hA2pc (by rw [p4]; omega)
  generalize hx5 : runB [bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)] x4 = x5 at g5 p5
  have hshl : x4.s.r 1 <<< sh = BitVec.ofNat 64 (r * 2 ^ sh) := by rw [shl_ofNat, r1]
  have fb : x5.s.m = (fun i => if i = scur then x.s.m sdest + BitVec.ofNat 64 (r * 2 ^ sh) else x4.s.m i) ∧
      x5.hb = x4.hb ∧ x5.h = x4.h ∧ x5.sp = x4.sp ∧ x5.s.stk = x4.s.stk ∧ x5.s.lr = x4.s.lr ∧ x5.c = x4.c ∧ x5.s.z = x4.s.z ∧ x5.s.n = x4.s.n ∧ x5.s.v = x4.s.v ∧
      x5.s.pc = x4.s.pc + 3 ∧ (∀ i, i ≠ 9 → x5.s.r i = x4.s.r i) := by
    rw [← hx5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i; simp [runB, bb, step3, step2, step, St.set, m4scur, hshl]
    all_goals first | rfl | skip
    intro i h9; simp [runB, bb, step3, step2, step, St.set, h9]
  obtain ⟨fbm, fbhb, fbh, fbsp, fbstk, fblr, fbc, fbz, fbn, fbv, fbpc, fbr⟩ := fb
  have m5scur : x5.s.m scur = x.s.m sdest + BitVec.ofNat 64 (r * 2 ^ sh) := by rw [fbm]; simp
  have m5o : ∀ j, j ≠ scur → x5.s.m j = x4.s.m j := by intro j hj; rw [fbm]; simp [hj]
  have hD : ((x.s.m sdest) + BitVec.ofNat 64 (r * 2 ^ sh)).toNat = (x.s.m sdest).toNat + r * 2 ^ sh :=
    add_ofNat_toNat _ _ (by have : r * 2 ^ sh ≤ (r + cs.length) * 2 ^ sh := Nat.mul_le_mul_right _ (by omega); omega)
  have hq : (x5.s.m scur).toNat + cs.length * 2 ^ sh < 2 ^ 64 := by
    rw [m5scur, hD]
    have : (r + cs.length) * 2 ^ sh = r * 2 ^ sh + cs.length * 2 ^ sh := Nat.add_mul _ _ _
    omega
  obtain ⟨g6, p6⟩ := seq_ok P Wr.toList (b + (13 + cl.size)) x5 hWp' hWpc (by rw [fbpc, p4]; omega)
  generalize hx6 : runB Wr.toList x5 = x6 at g6 p6
  obtain ⟨wpc, whb, wm, wh, wsp, wstk, wlr, wc, wz, wn, wv, wr⟩ := hWrun x5 x6 hq hx6.symm
  have hn : (r + cs.length) * 2 ^ sh < 2 ^ 64 := by omega
  have m6scur : x6.s.m scur = x.s.m sdest + BitVec.ofNat 64 ((r + cs.length) * 2 ^ sh) := by
    rw [wm]; simp only [if_true]; rw [m5scur, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_mul]
  have m6o : ∀ j, j ≠ scur → x6.s.m j = x5.s.m j := by intro j hj; rw [wm]; simp [hj]
  have m6sd : x6.s.m sdest = x.s.m sdest := by rw [m6o sdest c4.symm, m5o sdest c4.symm, m4sd]
  obtain ⟨y, gt, pt, ym, yhb, yh, ysp, ystk, ylr, yz, yn, yv, yr0, yr1, yr⟩ :=
    lTail_ok P (b + (13 + cl.size + 5 * cs.length)) sh sdest scur (r + cs.length) c4.symm hsh hTail' x6 (by rw [wpc, fbpc, p4]; omega) (x.s.m sdest) m6sd m6scur hn
  refine ⟨y, x4.hb, g2.trans (g3.trans (g4.trans (g5.trans (g6.trans gt)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pt, hsz]; omega
  · intro j hj; have := hbob j hj; rw [m3scur] at this; exact this
  · intro kk h1 h2; rw [m3scur] at hbfr; rw [hbfr kk h1 h2, fahb, hb2]
  · rw [yhb, whb, fbhb, m5scur, hD]
  · exact yr0
  · exact yr1
  · rw [ym, m6scur]
  · rw [ym, m6o tot c5.symm, m5o tot c5.symm, m4tot]
  · rw [ym, m6o cap c7, m5o cap c7, m4cap]
  · intro j hT h1 h2 h3; rw [ym, m6o j h1, m5o j h1, m4 j hT, m3o j h1 h3 h2]
  · rw [yh, wh, fbh, h4, fah, h2]
  · rw [ysp, wsp, fbsp, sp4, fasp, sp2]
  · rw [ystk, wstk, fbstk, stk4, fastk, stk2]

/-- 本体 `lBodyC` の契約(`lBuildCall_ok` の `gTot/gSc/gSd/gSl/gCap`・呼び `gCall t` への具体化) -/
theorem lBodyC_ok (sh : Nat) (ct : List Int) (t : Int) (r : Nat) (ob : List (BitVec 8))
    (sr : Nat → Option (BitVec 8)) (S Tmp Fr : Nat → Prop) (M0 : Nat → W) (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop)
    (hcall : CallOkT sh gSc gCap Fr Tmp S M0 Env Pr (BIt.call (gCall t) r ob sr)) (hsh : sh < 64)
    (hSS : ∀ k, S k → k ≠ gTot ∧ k ≠ gSc ∧ k ≠ gCap)
    (hTT : ∀ j, Tmp j → j ≠ gTot ∧ j ≠ gSc ∧ j ≠ gCap ∧ j ≠ gSd ∧ j ≠ gSl)
    (P : Array I3) (b : Nat)
    (hP : ∀ j z, (lBodyC sh ct t)[j]? = some z → P[b + j]? = some z)
    (hEnv : Env P (b + 10))
    (x : HSt) (hpc : x.s.pc = b) (hPr : Pr (x.s.m gSd).toNat) (hsr : ∀ k v, sr k = some v → x.hb k = v)
    (hob : ob.length = r * 2 ^ sh) (hS : ∀ k, S k → x.s.m k = M0 k)
    (hle : r + ct.length ≤ (x.s.m gSl).toNat) (hov : (x.s.m gSd).toNat + (r + ct.length) * 2 ^ sh < 2 ^ 64) :
    ∃ (y : HSt) (hb1 : Nat → BitVec 8), Steps3 P x y ∧ y.s.pc = b + (lBodyC sh ct t).size ∧
      (∀ j, j < r * 2 ^ sh → ob[j]? = some (hb1 ((x.s.m gSd).toNat + j))) ∧
      (∀ kk, (∀ j, j < r * 2 ^ sh → kk ≠ (x.s.m gSd).toNat + j) → ¬ Fr kk → hb1 kk = x.hb kk) ∧
      y.hb = wrAll (2 ^ sh) hb1 ((x.s.m gSd).toNat + r * 2 ^ sh) ct ∧ y.s.r 0 = x.s.m gSd ∧ (y.s.r 1).toNat = r + ct.length ∧
      y.s.m gSc = x.s.m gSd + BitVec.ofNat 64 ((r + ct.length) * 2 ^ sh) ∧ y.s.m gTot = BitVec.ofNat 64 ct.length ∧
      y.s.m gCap = x.s.m gSl - BitVec.ofNat 64 ct.length ∧
      (∀ j, ¬ Tmp j → j ≠ gSc → j ≠ gTot → j ≠ gCap → y.s.m j = x.s.m j) ∧ y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk :=
  lBuildCall_ok sh gTot gSc gSd gSl gCap (gCall t) ct r ob sr S Tmp Fr M0 Env Pr hcall hsh (by decide) hSS hTT P b hP hEnv x hpc hPr hsr hob hS hle hov


/-! ## `g` の深さの帰納法(L の `g : n ? n < 1 : 底 / (g (n - 1))~ 末尾`)

文字列版 `gHB`・`gKC`・`gK_all` の L 版。深さ `v` の像は、底の定数 `cb` と、段ごとの足し分の定数 `ct` を `v` 回:
個数 `lcnt = |cb| + v·|ct|`、バイト列 `lob`。置き場の溢れは `lPr`(`番地 + 個数 × 2^sh < 2^64`)。
`lUniq`: 呼びの命令列(`gCall`)の目印 `bc eq` は、関数の枠の中の本物の呼びの位置にだけある(任意の `cb`・`ct` で)。 -/

def lOff (sh : Nat) (cb : List Int) : Nat := 1 + gPre.size + 4 + (lBase sh cb).size + 1 + 10 + 11
def lT (sh : Nat) (cb : List Int) : Int := -((lOff sh cb : Int) + 3)

/-- 目印の命令(`gCall` の `bc eq`) -/
def tgt : I3 := bb (I.bc Cond.eq 6)

theorem append_uniq (A X B : List I3) (T : I3) (p : Nat) (hA : ∀ z ∈ A, z ≠ T) (hB : ∀ z ∈ B, z ≠ T)
    (hX : ∀ i, X[i]? = some T → i = p) (q : Nat) (h : (A ++ X ++ B)[q]? = some T) :
    q = A.length + p := by
  by_cases h1 : q < A.length
  · exfalso
    rw [List.append_assoc, List.getElem?_append_left h1] at h
    exact hA T (List.mem_of_getElem? h) rfl
  · by_cases h2 : q < A.length + X.length
    · rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)] at h
      have := hX _ h; omega
    · exfalso
      rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at h
      exact hB T (List.mem_of_getElem? h) rfl

theorem gCall_toList (t : Int) : (gCall t).toList = intPre gN gArg ++ [tgt] ++ (gInner t).toList ++ [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)] := by
  simp [gCall, intCall, List.append_assoc, tgt, gInner, callSite, gArgs]

theorem gCall_tgt (t : Int) : ∀ i, (gCall t).toList[i]? = some tgt → i = 10 := by
  intro i h
  have e := gCall_toList t
  rw [e, List.append_assoc, List.append_assoc] at h
  have := append_uniq (intPre gN gArg) [tgt] ((gInner t).toList ++ [bb (I.b 3), bb (I.movi 0 0), bb (I.movi 1 0)]) tgt 0
    (by intro z hz; simp [intPre, tgt, bb] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (by intro z hz; simp [gInner, callSite, gArgs, tgt, bb] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (by intro j hj; simpa using (List.getElem?_eq_some_iff.mp hj).1 |> fun h => by
          have : j < 1 := h
          have : j = 0 := by omega
          exact this) i (by simpa [List.append_assoc] using h)
  simpa [intPre] using this

theorem gCall_ten (t : Int) : (gCall t).toList[10]? = some tgt := by
  rw [gCall_toList]; simp [intPre, tgt]

theorem lWr_notgt (sh scur : Nat) (cs : List Int) : ∀ z ∈ (lWr sh scur (cs.map LIt.sc)).toList, z ≠ tgt := by
  induction cs with
  | nil => intro z hz; simp [lWr] at hz
  | cons c r ih =>
    intro z hz
    simp only [List.map_cons, lWr, Array.toList_append, List.mem_append] at hz
    rcases hz with hz | hz
    · simp [LIt.wr, blockT] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [tgt, bb]
    · exact ih z hz

theorem sb_notgt (sh : Nat) : ∀ z ∈ (shiftBlk sh).toList, z ≠ tgt := by
  intro z hz; unfold shiftBlk at hz
  split at hz <;> simp at hz
  subst hz; simp [tgt, bb]

theorem lBase_notgt (sh : Nat) (cb : List Int) : ∀ z ∈ (lBase sh cb).toList, z ≠ tgt := by
  intro z hz hzt
  subst hzt
  rw [lBase, lBuildC_toList] at hz
  simp [List.mem_append, tgt, bb] at hz
  rcases hz with hz | hz
  · exact lWr_notgt_ofC sh gSc cb _ (by simpa [tgt, bb] using hz) rfl
  · exact sb_notgt sh _ (by simpa [tgt, bb] using hz) rfl

theorem lFrame_split (sh : Nat) (cb ct : List Int) (t : Int) :
    ∃ A B : List I3, (lFrame sh cb ct t).toList = A ++ (gCall t).toList ++ B ∧ A.length = 19 + (lBase sh cb).size ∧
      (∀ z ∈ A, z ≠ tgt) ∧ (∀ z ∈ B, z ≠ tgt) := by
  have hTL := lBuildCall_toList sh gTot gSc gSd gSl gCap ct.length (gCall t) ct
  refine ⟨[I3.base I2.enter] ++ gPre.toList ++ (brGuard gN (lBase sh cb).size).toList ++ (lBase sh cb).toList ++
      [bb (I.b ((lBodyC sh ct t).size + 1))] ++
      ([bb (I.movi 9 ct.length), bb (I.str 9 gTot), bb (I.ldr 9 gTot), bb (I.ldr 10 gSl), I3.cmpH 9 10] ++
        [I3.bhi ((lWr sh gSc (LIt.call (gCall t) :: ct.map LIt.sc)).size + (shiftBlk sh).size + 7 + 2)]) ++
      [I3.subR 10 10 9, bb (I.str 10 gCap), bb (I.ldr 9 gSd), bb (I.str 9 gSc)],
    ([bb (I.ldr 9 gSc), I3.addL 9 9 1 sh, bb (I.str 9 gSc)] ++ (lWr sh gSc (ct.map LIt.sc)).toList ++
          ([bb (I.ldr 0 gSd), bb (I.ldr 1 gSc), I3.subR 1 1 0] ++ (shiftBlk sh).toList ++ [bb (I.b 3)]) ++
          [bb (I.movi 0 0), bb (I.movi 1 0)]) ++ [I3.base I2.leave, I3.base I2.ret], ?_, ?_, ?_, ?_⟩
  · have hb : (lBodyC sh ct t).toList = _ := hTL
    simp only [lFrame, fnFrame, lBodyAll, Array.toList_append, hb]
    simp [List.append_assoc]
  · simp [brGuard, gPre]; omega
  · intro z hz hzt
    subst hzt
    simp [List.mem_append, tgt, bb, brGuard, gPre] at hz
    exact lBase_notgt sh cb _ (by simpa [tgt, bb] using hz) rfl
  · intro z hz hzt
    subst hzt
    simp [List.mem_append, tgt, bb] at hz
    rcases hz with hz | hz
    · exact lWr_notgt sh gSc ct _ (by simpa [tgt, bb] using hz) rfl
    · exact sb_notgt sh _ (by simpa [tgt, bb] using hz) rfl

theorem lFrame_last (sh : Nat) (cb ct : List Int) (t : Int) :
    (lFrame sh cb ct t)[(lFrame sh cb ct t).size - 1]? = some (I3.base I2.ret) := by
  have hf : (lFrame sh cb ct t).toList = ([I3.base I2.enter] ++ gPre.toList ++ (lBodyAll sh cb ct t).toList) ++ [I3.base I2.leave, I3.base I2.ret] := by
    simp [lFrame, fnFrame, List.append_assoc]
  have hs : (lFrame sh cb ct t).size = ([I3.base I2.enter] ++ gPre.toList ++ (lBodyAll sh cb ct t).toList).length + 2 := by
    rw [← Array.length_toList, hf]; simp; omega
  rw [hs, ← Array.getElem?_toList, hf, List.getElem?_append_right (by omega)]
  simp

theorem lUniq (sh : Nat) (cb ct : List Int) : ∀ j, j < (lFrame sh cb ct (lT sh cb)).size →
    (∀ k, k < 18 → j + k < (lFrame sh cb ct (lT sh cb)).size → (lFrame sh cb ct (lT sh cb))[j + k]? = (gCall (lT sh cb))[k]?) →
    4 ≤ j → j = 19 + (lBase sh cb).size := by
  intro j hj hk _
  obtain ⟨A, B, hF, hA, hAn, hBn⟩ := lFrame_split sh cb ct (lT sh cb)
  have hlt : j + 10 < (lFrame sh cb ct (lT sh cb)).size := by
    rcases Nat.lt_or_ge (j + 10) (lFrame sh cb ct (lT sh cb)).size with hlt | hc
    · exact hlt
    exfalso
    have h1 := hk ((lFrame sh cb ct (lT sh cb)).size - 1 - j) (by omega) (by omega)
    have e : j + ((lFrame sh cb ct (lT sh cb)).size - 1 - j) = (lFrame sh cb ct (lT sh cb)).size - 1 := by omega
    rw [e, lFrame_last] at h1
    have h2 : (gCall (lT sh cb))[(lFrame sh cb ct (lT sh cb)).size - 1 - j]? = some (I3.base I2.ret) := h1.symm
    rw [← Array.getElem?_toList, gCall_toList] at h2
    have h3 := List.mem_of_getElem? h2
    simp [intPre, tgt, bb, gInner, callSite, gArgs] at h3
  have h10 := hk 10 (by omega) hlt
  rw [← Array.getElem?_toList, hF] at h10
  have h10' : (A ++ (gCall (lT sh cb)).toList ++ B)[j + 10]? = some tgt := by
    rw [h10, ← Array.getElem?_toList]; exact gCall_ten _
  have := append_uniq A (gCall (lT sh cb)).toList B tgt 10 hAn hBn (gCall_tgt _) _ h10'
  omega

/-- 定数 `cs` を幅 `w` ずつ書いたときのバイト列 -/
def lbytes (w : Nat) (cs : List Int) : List (BitVec 8) :=
  (cs.map (fun c => (List.range w).map (fun j => BitVec.ofNat 8 ((BitVec.ofInt 64 c).toNat / 256 ^ j)))).flatten

theorem lbytes_length (w : Nat) (cs : List Int) : (lbytes w cs).length = cs.length * w := by
  induction cs with
  | nil => simp [lbytes]
  | cons c r ih =>
    simp only [lbytes, List.map_cons, List.flatten_cons, List.length_append, List.length_map, List.length_range, List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem wrAll_lt (w : Nat) : ∀ (cs : List Int) (hb : Nat → BitVec 8) (p k : Nat), k < p → wrAll w hb p cs k = hb k := by
  intro cs
  induction cs with
  | nil => intro hb p k _; rfl
  | cons c r ih =>
    intro hb p k hk
    simp only [wrAll]
    rw [ih _ _ _ (by omega)]
    simp [wrb]; intro h; omega

theorem wrAll_ge (w : Nat) : ∀ (cs : List Int) (hb : Nat → BitVec 8) (p k : Nat), p + cs.length * w ≤ k → wrAll w hb p cs k = hb k := by
  intro cs
  induction cs with
  | nil => intro hb p k _; rfl
  | cons c r ih =>
    intro hb p k hk
    simp only [wrAll]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hk
    rw [ih _ _ _ (by omega)]
    simp [wrb]; intro h; omega

theorem wrAll_at (w : Nat) : ∀ (cs : List Int) (hb : Nat → BitVec 8) (p j : Nat), j < cs.length * w →
    (lbytes w cs)[j]? = some (wrAll w hb p cs (p + j)) := by
  intro cs
  induction cs with
  | nil => intro hb p j hj; simp at hj
  | cons c r ih =>
    intro hb p j hj
    simp only [wrAll, lbytes, List.map_cons, List.flatten_cons]
    by_cases hjw : j < w
    · rw [List.getElem?_append_left (by simpa using hjw), wrAll_lt w _ _ _ _ (by omega)]
      simp [wrb, hjw]
    · rw [List.getElem?_append_right (by simpa using (by omega : w ≤ j))]
      simp only [List.length_map, List.length_range]
      have := ih (wrb hb p w (BitVec.ofInt 64 c).toNat) (p + w) (j - w)
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hj; omega)
      rw [show p + j = p + w + (j - w) by omega]
      exact this

def lcnt (cb ct : List Int) : Nat → Nat
  | 0 => cb.length
  | v + 1 => lcnt cb ct v + ct.length

def lob (sh : Nat) (cb ct : List Int) : Nat → List (BitVec 8)
  | 0 => lbytes (2 ^ sh) cb
  | v + 1 => lob sh cb ct v ++ lbytes (2 ^ sh) ct

theorem lob_len (sh : Nat) (cb ct : List Int) : ∀ v, (lob sh cb ct v).length = lcnt cb ct v * 2 ^ sh
  | 0 => by simp [lob, lcnt, lbytes_length]
  | v + 1 => by
      simp only [lob, lcnt, List.length_append, lob_len sh cb ct v, lbytes_length, Nat.add_mul]

theorem lbytes_substV0 (w : Nat) (cb : List Int) : lbytes w (substV cb 0) = lbytes w cb := by
  induction cb with
  | nil => rfl
  | cons c r ih =>
    simp only [substV, List.map_cons] at ih ⊢
    simp only [lbytes, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]
    by_cases h : c = varMark
    · simp [h, ofInt_varMark]
    · simp [h]

theorem lob_substV0 (sh : Nat) (cb ct : List Int) : lob sh (substV cb (0#64).toInt) ct 0 = lob sh cb ct 0 := by
  simp [lob, lbytes_substV0]

/-- 深さ `v` までの全部の像が入る番地の条件(桁溢れしない) -/
def lPr (sh : Nat) (cb ct : List Int) (v d : Nat) : Prop := d + lcnt cb ct v * 2 ^ sh < 2 ^ 64

@[reducible] def lFr (sh : Nat) (cb ct : List Int) : Array I3 := lFrame sh cb ct (lT sh cb)
@[reducible] def lBA (sh : Nat) (cb ct : List Int) : Array I3 := lBodyAll sh cb ct (lT sh cb)

theorem lFr_eq (sh : Nat) (cb ct : List Int) : lFr sh cb ct = fnFrame gPre (lBA sh cb ct) := rfl

def lEnvW (sh : Nat) (cb ct : List Int) (g : Nat) : Array I3 → Nat → Prop := fun P b =>
  (∀ k z, (fnFrame gPre (lBA sh cb ct))[k]? = some z → P[g + k]? = some z) ∧
  ((∀ k z, (gCall (lT sh cb))[k]? = some z → P[b + k]? = some z) → (Int.ofNat (b + 11 + gArgs.size + 2) + lT sh cb).toNat = g)
def lEnvF (sh : Nat) (cb ct : List Int) (g : Nat) : Array I3 → Nat → Prop := FnEnv gArgs gPre (lBA sh cb ct) gSc gCap (lT sh cb) g

theorem lBA_size (sh : Nat) (cb ct : List Int) : (lBA sh cb ct).size = (lBase sh cb).size + (lBodyC sh ct (lT sh cb)).size + 5 := by
  simp [lBA, lBodyAll, brGuard, Array.size_append]; omega
theorem lFrame_size (sh : Nat) (cb ct : List Int) : (fnFrame gPre (lBA sh cb ct)).size = (lBase sh cb).size + (lBodyC sh ct (lT sh cb)).size + 11 := by
  simp [fnFrame, lBA, lBodyAll, brGuard, gPre, Array.size_append]; omega
theorem gCall_size' (t : Int) : (gCall t).size = 18 := by
  simp [gCall, intCall_size, gInner, callSite, gArgs]

theorem match_abs (F C : Array I3) (P : Array I3) (g b' : Nat)
    (hF1 : ∀ k z, F[k]? = some z → P[g + k]? = some z) (hP : ∀ k z, C[k]? = some z → P[b' + k]? = some z)
    (hgb : g ≤ b') (hC : C.size = 18) : ∀ k, k < 18 → b' - g + k < F.size → F[b' - g + k]? = C[k]? := by
  intro k hk hjk
  have h1 : C[k]? = some (C[k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  have h2 : F[b' - g + k]? = some (F[b' - g + k]'hjk) := Array.getElem?_eq_getElem hjk
  have h3 := hP k _ h1
  have h4 := hF1 (b' - g + k) _ h2
  have h5 : g + (b' - g + k) = b' + k := by omega
  rw [h5, h3] at h4
  rw [h1, h2]
  have := Option.some.inj h4
  rw [this]

theorem lEnv_on (sh : Nat) (cb ct : List Int) (g : Nat) (P : Array I3)
    (hF1 : ∀ k z, (fnFrame gPre (lBA sh cb ct))[k]? = some z → P[g + k]? = some z) :
    EnvOn (lEnvW sh cb ct g) P (g + 1 + gPre.size) (g + 1 + gPre.size + (lBA sh cb ct).size) := by
  intro b' hlo hhi
  refine ⟨hF1, fun hP => ?_⟩
  have hsz := lFrame_size sh cb ct
  have hps : gPre.size = 3 := by decide
  have hcs := gCall_size' (lT sh cb)
  have hbs := lBA_size sh cb ct
  have hm := match_abs _ _ P g b' hF1 hP (by omega) hcs
  have hu := lUniq sh cb ct (b' - g) (by show b' - g < (fnFrame gPre (lBA sh cb ct)).size; rw [hsz]; omega) hm (by omega)
  have hb' : b' = g + 19 + (lBase sh cb).size := by omega
  rw [hb']
  have e1 : gArgs.size = 1 := by decide
  simp only [lT, lOff, e1, hps, Int.ofNat_eq_coe]
  omega

theorem lBodyC_size (sh : Nat) (ct : List Int) (t : Int) : (lBodyC sh ct t).size = 37 + 5 * ct.length + (shiftBlk sh).size := by
  have hTL := lBuildCall_toList sh gTot gSc gSd gSl gCap ct.length (gCall t) ct
  have h18 := gCall_size' t
  have hW := lWr_size_sc sh gSc ct
  show (lBuild sh gTot gSc gSd gSl gCap ct.length (LIt.call (gCall t) :: ct.map LIt.sc)).size = _
  rw [← Array.length_toList, hTL]
  simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList, hW, h18]
  omega

def lHB (sh : Nat) (cb ct : List Int) (g v : Nat) : Prop :=
  ∀ (P : Array I3), EnvOn (lEnvW sh cb ct g) P (g + 1 + gPre.size) (g + 1 + gPre.size + (lBA sh cb ct).size) →
    (∀ k z, (lBA sh cb ct)[k]? = some z → P[g + 1 + gPre.size + k]? = some z) →
    ∀ x2 : HSt, x2.s.pc = g + 1 + gPre.size → (lPr sh cb ct v (x2.s.m gSd).toNat ∧ x2.s.m gN = BitVec.ofNat 64 v) →
      (∀ k v', (fun _ => (none : Option (BitVec 8))) k = some v' → x2.hb k = v') →
      lcnt cb ct v ≤ (x2.s.m gSl).toNat → (lob sh cb ct v).length = lcnt cb ct v * 2 ^ sh →
      ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + gPre.size + (lBA sh cb ct).size ∧ (y.s.r 1).toNat = lcnt cb ct v ∧
        (∀ j, j < lcnt cb ct v * 2 ^ sh → (lob sh cb ct v)[j]? = some (y.hb ((x2.s.m gSd).toNat + j))) ∧
        (∀ k, (∀ j, j < lcnt cb ct v * 2 ^ sh → k ≠ (x2.s.m gSd).toNat + j) → ¬ (fun _ => False) k → y.hb k = x2.hb k) ∧
        y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk

theorem lBodyBase (sh : Nat) (cb ct : List Int) (g : Nat) (hsh : sh < 64) (V : W) (hV : V.toInt < 1) :
    ∀ (P : Array I3), (∀ k z, (lBA sh cb ct)[k]? = some z → P[g + 1 + gPre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + gPre.size → (lPr sh cb ct 0 (x2.s.m gSd).toNat ∧ x2.s.m gN = V) →
        lcnt cb ct 0 ≤ (x2.s.m gSl).toNat →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + gPre.size + (lBA sh cb ct).size ∧ (y.s.r 1).toNat = lcnt cb ct 0 ∧
          (∀ j, j < lcnt cb ct 0 * 2 ^ sh → (lob sh (substV cb V.toInt) ct 0)[j]? = some (y.hb ((x2.s.m gSd).toNat + j))) ∧
          (∀ k, (∀ j, j < lcnt cb ct 0 * 2 ^ sh → k ≠ (x2.s.m gSd).toNat + j) → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk := by
  intro P hP x2 hpc ⟨hpr, hV2⟩ hle
  have hall : ∀ k z, (brGuard gN (lBase sh cb).size ++ (lBase sh cb ++ (#[bb (I.b ((lBodyC sh ct (lT sh cb)).size + 1))] ++ lBodyC sh ct (lT sh cb))))[k]? = some z → P[g + 1 + gPre.size + k]? = some z := hP
  obtain ⟨hG, hrest⟩ := hP_split hall
  obtain ⟨hB, hrest2⟩ := hP_split hrest
  obtain ⟨hJ, hC⟩ := hP_split hrest2
  have hgs : (brGuard gN (lBase sh cb).size).size = 4 := by simp [brGuard]
  obtain ⟨x4, g4, p4, m4, h4, hb4, sp4, k4, -⟩ := guard_ok P (g + 1 + gPre.size) gN (lBase sh cb).size x2 hG hpc
  have hlt : ¬ (1 ≤ (x2.s.m gN).toInt) := by rw [hV2]; omega
  rw [if_neg hlt] at p4
  have hlcnt : lcnt cb ct 0 = cb.length := rfl
  have hov : (x4.s.m gSd).toNat + cb.length * 2 ^ sh < 2 ^ 64 := by rw [m4]; simpa [lPr, hlcnt] using hpr
  obtain ⟨y, gy, py, yhb, yr0, yr1, ym, yh, ysp, ystk, -⟩ := lBase_ok sh cb P (g + 1 + gPre.size + 4)
    (fun k z hk => by have := hB k z hk; simpa [hgs, Nat.add_assoc] using this) x4 (by rw [p4])
    (by rw [m4]; simpa [hlcnt] using hle) hov hsh
  obtain ⟨z, hz⟩ : ∃ z, z = step3 (bb (I.b ((lBodyC sh ct (lT sh cb)).size + 1))) y := ⟨_, rfl⟩
  have hjp : P[g + 1 + gPre.size + 4 + (lBase sh cb).size]? = some (bb (I.b ((lBodyC sh ct (lT sh cb)).size + 1))) := by
    have := hJ 0 (bb (I.b ((lBodyC sh ct (lT sh cb)).size + 1))) (by simp)
    simpa [hgs, Nat.add_assoc] using this
  have gz : Steps3 P y z := by rw [hz]; exact go1 _ _ py (by simpa using hjp)
  have ez : z = { y with s := { y.s with pc := y.s.pc + ((lBodyC sh ct (lT sh cb)).size + 1) } } := by rw [hz]; simp [bb, step3, step2, step]
  have hbs := lBA_size sh cb ct
  have hsd : (x4.s.m gSd) = x2.s.m gSd := by rw [m4]
  have hxn : x4.s.m gN = V := by rw [m4]; exact hV2
  refine ⟨z, (g4.trans gy).trans gz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ez]; simp [py, hbs]; omega
  · rw [ez]; simpa [hlcnt] using yr1
  · intro j hj
    rw [ez]; simp only
    rw [yhb, hsd, hb4, hxn]
    simpa [lob] using wrAll_at (2 ^ sh) (substV cb V.toInt) x2.hb (x2.s.m gSd).toNat j (by simpa [hlcnt, substV_length] using hj)
  · intro k hk
    rw [ez]; simp only
    rw [yhb, hsd, hb4, hxn]
    rcases Nat.lt_or_ge k (x2.s.m gSd).toNat with h1 | h1
    · exact wrAll_lt _ _ _ _ _ h1
    · rcases Nat.lt_or_ge k ((x2.s.m gSd).toNat + cb.length * 2 ^ sh) with h2 | h2
      · exfalso
        exact hk (k - (x2.s.m gSd).toNat) (by simp only [hlcnt]; omega) (by omega)
      · exact wrAll_ge _ _ _ _ _ (by rw [substV_length]; omega)
  · rw [ez]; simp only; rw [yh, h4]
  · rw [ez]; simp only; rw [ysp, sp4]
  · rw [ez]; simp only; rw [ystk, k4]

def lKC (sh : Nat) (cb ct : List Int) (g v : Nat) : Prop :=
  CallOkT sh gSc gCap (fun _ => False) (fun _ => False) (fun k => k = gN ∨ k = gArg) (gM0 v) (lEnvF sh cb ct g) (lPr sh cb ct v)
    (BIt.call (gInner (lT sh cb)) (lcnt cb ct v) (lob sh cb ct v) (fun _ => none))

theorem lKC_of_HB (sh : Nat) (cb ct : List Int) (g v : Nat) (hv : v + 1 < 2 ^ 62) (hB : lHB sh cb ct g v) : lKC sh cb ct g v := by
  unfold lKC
  refine callFnQ_ok sh gSc gCap (fun _ => False) (lPr sh cb ct v) (fun _ => False) (fun k => k = gN ∨ k = gArg) (gM0 v) (by simp) (by simp) (lEnvW sh cb ct g)
    (fun v0 _ => v0 = BitVec.ofNat 64 v) gArgs gPre (lBA sh cb ct) (lT sh cb) g (lcnt cb ct v) (lob sh cb ct v) (fun _ => none) gSd gSl
    (fun x2 => lPr sh cb ct v (x2.s.m gSd).toNat ∧ x2.s.m gN = BitVec.ofNat 64 v) ?hargs ?hpre ?hEI ?hbody
  case hargs =>
    intro P b hP x hpc hS
    have p0 : P[b]? = some (bb (I.ldr 0 gArg)) := by simpa [gArgs] using hP 0 (bb (I.ldr 0 gArg)) (by simp [gArgs])
    have ha := hS gArg (Or.inr rfl)
    have ha' : x.s.m gArg = BitVec.ofNat 64 v := by rw [ha]; simp [gM0, intArg_ofNat v hv]
    refine ⟨step3 (bb (I.ldr 0 gArg)) x, Steps3.go' _ b hpc p0 (Steps3.refl _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [bb, step3, step2, step, hpc, gArgs, St.set, ha']
  case hpre =>
    exact preMem1_ok gN gSd gSl (BitVec.ofNat 64 v) (by decide) (by decide) (by decide) (lPr sh cb ct v) (lcnt cb ct v) _
      (fun x2 hP _ hm => ⟨hP, hm⟩) g
  case hEI => intro P b hF; exact lEnv_on sh cb ct g P hF.1
  case hbody => exact hB

theorem lCallOk (sh : Nat) (cb ct : List Int) (g w : Nat) (hw : w + 1 < 2 ^ 62) (hK : lKC sh cb ct g w) :
    CallOkT sh gSc gCap (fun _ => False) (fun j => j = gArg) (fun k => k = gN) (fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0) (lEnvW sh cb ct g) (lPr sh cb ct w)
      (BIt.call (gCall (lT sh cb)) (lcnt cb ct w) (lob sh cb ct w) (fun _ => none)) := by
  refine intCall_ok sh gSc gCap (fun _ => False) (fun j => j = gArg) (fun k => k = gN) (fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0)
    (lEnvW sh cb ct g) (lEnvF sh cb ct g) (lPr sh cb ct w) gN gArg rfl (by decide) (by decide) rfl (by decide) (by decide) (gInner (lT sh cb)) _ _ _ ?hEnv ?hskip ?hcont
  case hEnv =>
    intro P b hW hP
    refine ⟨hW.1, fun _ => hW.2 hP⟩
  case hskip =>
    intro h
    exfalso
    have e : intArg (BitVec.ofNat 64 (w + 1)) = BitVec.ofNat 64 w := intArg_ofNat w hw
    have h' : intArg (BitVec.ofNat 64 (w + 1)) = NICHE := by simpa using h
    rw [e] at h'
    have h2 := congrArg BitVec.toNat h'
    simp [NICHE, BitVec.toNat_ofNat] at h2
    omega
  case hcont =>
    intro _
    have hM : (fun k => if k = gArg then intArg ((fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0) gN) else (fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0) k) = gM0 w := by
      funext k; simp [gM0]
    rw [hM]
    exact CallOkT_tmp sh gSc gCap _ _ _ _ _ _ _ (fun j hj => hj.elim) _ hK

set_option maxHeartbeats 1000000 in
theorem lHB_succ (sh : Nat) (cb ct : List Int) (g w : Nat) (hsh : sh < 64) (hw : w + 1 + 1 < 2 ^ 62) (hK : lKC sh cb ct g w) :
    lHB sh cb ct g (w + 1) := by
  intro P hE hP x2 hpc ⟨hpr, hN⟩ hsr hle hob
  have hall : ∀ k z, (brGuard gN (lBase sh cb).size ++ (lBase sh cb ++ (#[bb (I.b ((lBodyC sh ct (lT sh cb)).size + 1))] ++ lBodyC sh ct (lT sh cb))))[k]? = some z → P[g + 1 + gPre.size + k]? = some z := hP
  obtain ⟨hG, hrest⟩ := hP_split hall
  obtain ⟨hB, hrest2⟩ := hP_split hrest
  obtain ⟨hJ, hC⟩ := hP_split hrest2
  have hgs : (brGuard gN (lBase sh cb).size).size = 4 := by simp [brGuard]
  obtain ⟨x4, g4, p4, m4, h4, hb4, sp4, k4, -⟩ := guard_ok P (g + 1 + gPre.size) gN (lBase sh cb).size x2 hG hpc
  have hV : 1 ≤ (BitVec.ofNat 64 (w + 1)).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
  have hge : 1 ≤ (x2.s.m gN).toInt := by rw [hN]; exact hV
  rw [if_pos hge] at p4
  have hx4 : x4.s.m gN = BitVec.ofNat 64 (w + 1) := by rw [m4]; exact hN
  have hbs := lBA_size sh cb ct
  have hcs := lBodyC_size sh ct (lT sh cb)
  have hps : gPre.size = 3 := by decide
  have hEnvAt : lEnvW sh cb ct g P (g + 1 + gPre.size + 5 + (lBase sh cb).size + 10) :=
    hE _ (by omega) (by omega)
  have hlcnt : lcnt cb ct (w + 1) = lcnt cb ct w + ct.length := rfl
  have hpr' : (x2.s.m gSd).toNat + (lcnt cb ct w + ct.length) * 2 ^ sh < 2 ^ 64 := by simpa [lPr, hlcnt] using hpr
  have hpr0 : lPr sh cb ct w (x4.s.m gSd).toNat := by
    rw [m4]; unfold lPr
    have : lcnt cb ct w * 2 ^ sh ≤ (lcnt cb ct w + ct.length) * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨y, hb1, gy, py, ob1, fr1, yhb, yr0, yr1, ym1, ym2, ym3, ym4, yh, ysp, ystk⟩ :=
    lBodyC_ok sh ct (lT sh cb) (lcnt cb ct w) (lob sh cb ct w) (fun _ => none) (fun k => k = gN) (fun j => j = gArg) (fun _ => False)
      (fun k => if k = gN then BitVec.ofNat 64 (w + 1) else 0) (lEnvW sh cb ct g) (lPr sh cb ct w)
      (lCallOk sh cb ct g w (by omega) hK) hsh (by intro k hk; subst hk; decide) (by intro j hj; subst hj; decide)
      P (g + 1 + gPre.size + 5 + (lBase sh cb).size)
      (fun k z hk => by
        have := hC k z hk
        simp only [hgs, Array.size_singleton] at this
        have e : g + 1 + gPre.size + 4 + (lBase sh cb).size + 1 + k = g + 1 + gPre.size + 5 + (lBase sh cb).size + k := by omega
        rw [← e]; exact this)
      hEnvAt x4 p4 hpr0 (fun k v h => by simp at h) (lob_len sh cb ct w)
      (by intro k hk; subst hk; simp [hx4])
      (by rw [m4]; omega) (by rw [m4]; exact hpr')
  have hsd : x4.s.m gSd = x2.s.m gSd := by rw [m4]
  have hlw := lob_len sh cb ct w
  refine ⟨y, g4.trans gy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [py, hbs, hcs]; omega
  · rw [yr1, hlcnt]
  · intro j hj
    rw [hsd] at ob1 fr1 yhb
    simp only [lob]
    rcases Nat.lt_or_ge j (lcnt cb ct w * 2 ^ sh) with h1 | h1
    · rw [List.getElem?_append_left (by omega), ob1 j h1, yhb, wrAll_lt _ _ _ _ _ (by omega)]
    · rw [List.getElem?_append_right (by omega), hlw, yhb]
      have := wrAll_at (2 ^ sh) ct hb1 ((x2.s.m gSd).toNat + lcnt cb ct w * 2 ^ sh) (j - lcnt cb ct w * 2 ^ sh)
        (by rw [hlcnt, Nat.add_mul] at hj; omega)
      rw [show (x2.s.m gSd).toNat + lcnt cb ct w * 2 ^ sh + (j - lcnt cb ct w * 2 ^ sh) = (x2.s.m gSd).toNat + j by omega] at this
      exact this
  · intro k hk hnk
    rw [hsd] at fr1 yhb
    rw [yhb]
    rcases Nat.lt_or_ge k (x2.s.m gSd).toNat with h1 | h1
    · rw [wrAll_lt _ _ _ _ _ (by omega), fr1 k (fun j hj => hk j (by rw [hlcnt, Nat.add_mul]; omega)) id, hb4]
    · rcases Nat.lt_or_ge k ((x2.s.m gSd).toNat + lcnt cb ct w * 2 ^ sh) with h2 | h2
      · exfalso; exact hk (k - (x2.s.m gSd).toNat) (by rw [hlcnt, Nat.add_mul]; omega) (by omega) |> fun _ => by
          have := hk (k - (x2.s.m gSd).toNat) (by rw [hlcnt, Nat.add_mul]; omega); omega
      · rcases Nat.lt_or_ge k ((x2.s.m gSd).toNat + lcnt cb ct w * 2 ^ sh + ct.length * 2 ^ sh) with h3 | h3
        · exfalso; have := hk (k - (x2.s.m gSd).toNat) (by rw [hlcnt, Nat.add_mul]; omega); omega
        · rw [wrAll_ge _ _ _ _ _ (by omega), fr1 k (fun j hj => hk j (by rw [hlcnt, Nat.add_mul]; omega)) id, hb4]
  · rw [yh, h4]
  · rw [ysp, sp4]
  · rw [ystk, k4]

theorem lHB_zero (sh : Nat) (cb ct : List Int) (g : Nat) (hsh : sh < 64) : lHB sh cb ct g 0 := by
  intro P hE hP x2 hpc hg hsr hle hob
  obtain ⟨y, gy, py, r1, ob1, fr1, h1, sp1, k1⟩ := lBodyBase sh cb ct g hsh (BitVec.ofNat 64 0) (by decide) P hP x2 hpc hg hle
  exact ⟨y, gy, py, r1, fun j hj => by simpa [lob, lbytes_substV0] using ob1 j hj, fun k hk _ => fr1 k hk, h1, sp1, k1⟩

/-- 再帰する L の関数 `g`(深さ `v` = 引数の値)の本体の契約と、自分への呼びの契約は、任意の深さで成り立つ -/
theorem lK_all (sh : Nat) (cb ct : List Int) (g : Nat) (hsh : sh < 64) : ∀ v, v + 1 < 2 ^ 62 → lHB sh cb ct g v ∧ lKC sh cb ct g v := by
  intro v
  induction v with
  | zero => intro hv; exact ⟨lHB_zero sh cb ct g hsh, lKC_of_HB sh cb ct g 0 hv (lHB_zero sh cb ct g hsh)⟩
  | succ w ih =>
    intro hv
    have hK := (ih (by omega)).2
    have hB := lHB_succ sh cb ct g w hsh hv hK
    exact ⟨hB, lKC_of_HB sh cb ct g (w + 1) hv hB⟩

#print axioms lK_all


/-! ### L 再帰の呼び出し側 `h : n ? ||g n||` と全体の合流(`hFinal` の L 版)

`hCodeG` の上界定数 `movi 11 2` を `c = |cb| + 1` に一般化した `lCode c sh t` を使い、
`lK_all`(深さ帰納)から `lg_call_ok`・`lCaller_ok`・`lFinal` を出す。
前提は `|ct| = 1`(上界 `n + c` が個数 `|cb| + n` を覆う)、`c ≤ 2^20`、`n < 2^20`。 -/



theorem ofIntc (c : Nat) (hc : c ≤ 2 ^ 20) : (BitVec.ofInt 64 (c:Int) : W).toNat = c := by
  have : BitVec.ofInt 64 (c:Int) = BitVec.ofNat 64 c := by simp
  rw [this, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

def lL1 (c : Nat) : List I3 := [I3.base I2.enter, bb (I.str 0 hN), bb (I.ldr 0 hN), bb (I.str 0 hA), bb (I.ldr 0 hA), bb (I.movi 11 (c:Int)), bb (I.movi 16 0), bb (I.ldr 9 hA)]
def lHead (c sh : Nat) : List I3 := (lL1 c) ++ (hMidG ++ stkPreL sh)

theorem lL1_lin (c : Nat) : ∀ i ∈ (lL1 c), ∀ y, (step3 i y).s.pc = y.s.pc + 1 := by
  intro i hi y
  simp [lL1] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bb, step3, step2, step]

theorem lPrefix_ok (c sh : Nat) (hc : c ≤ 2 ^ 20) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (v : Nat) (hv : v < 2 ^ 20) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (lHead c sh)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) (hr0 : x.s.r 0 = BitVec.ofNat 64 v) :
    ∃ x4 : HSt, Steps3 P x x4 ∧ x4.s.pc = b + 22 ∧ x4.s.r 0 = BitVec.ofNat 64 v ∧ x4.s.r 8 = x.sp - stkBytes sh (BitVec.ofNat 64 (v + c)) ∧
      x4.s.r 15 = BitVec.ofNat 64 (v + c) ∧ x4.sp = x.sp - stkBytes sh (BitVec.ofNat 64 (v + c)) ∧ x4.hb = x.hb ∧ x4.h = x.h ∧
      x4.s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧ x4.s.r 29 = x.s.r 29 := by
  obtain ⟨hP1, hP2⟩ := hPL_split hP
  obtain ⟨hP3, hP4⟩ := hPL_split hP2
  have hl1 : (lL1 c).length = 8 := by simp [lL1]
  have hm : hMidG.length = 8 := by decide
  obtain ⟨g1, p1⟩ := seq_ok P (lL1 c) b x hP1 (lL1_lin c) hpc
  rw [hl1] at p1
  have f1 : (runB (lL1 c) x).s.r 0 = BitVec.ofNat 64 v ∧ (runB (lL1 c) x).s.r 9 = BitVec.ofNat 64 v ∧ (runB (lL1 c) x).s.r 11 = BitVec.ofInt 64 (c:Int) ∧
      (runB (lL1 c) x).h = x.h ∧ (runB (lL1 c) x).hb = x.hb ∧ (runB (lL1 c) x).sp = x.sp ∧ (runB (lL1 c) x).s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧
      (runB (lL1 c) x).s.r 8 = x.s.r 8 ∧ (runB (lL1 c) x).s.r 15 = x.s.r 15 ∧ (runB (lL1 c) x).s.r 29 = x.s.r 29 ∧ (runB (lL1 c) x).s.lr = x.s.lr ∧
      (runB (lL1 c) x).c = x.c := by
    simp [runB, lL1, bb, step3, step2, step, St.set, hr0, hN, hA]
  obtain ⟨hr0', hr9', hr11', hh1, hb1, hs1, hk1, hr8', hr15', hr29', hlr1, hc1⟩ := f1
  obtain ⟨y0, hy0⟩ : ∃ y, y = runB (lL1 c) x := ⟨_, rfl⟩
  rw [← hy0] at g1 p1 hr0' hr9' hr11' hh1 hb1 hs1 hk1 hr8' hr15' hr29' hlr1 hc1
  have at_ : ∀ k (i : I3), hMidG[k]? = some i → P[b + 8 + k]? = some i := fun k i hk => by
    have := hP3 k i hk; rw [hl1] at this; exact this
  have q0 := at_ 0 (bb (I.cmpI 9 0)) (by simp [hMidG])
  have q1 := at_ 1 (bb (I.bc Cond.ge 2)) (by simp [hMidG])
  have q3 := at_ 3 (bb (I.mov 16 9)) (by simp [hMidG])
  have q4 := at_ 4 (I3.addsC 11 11 9) (by simp [hMidG])
  have q5 := at_ 5 (I3.bhs 11) (by simp [hMidG])
  have q6 := at_ 6 (I3.lsrI 9 11 40) (by simp [hMidG])
  have q7 := at_ 7 (I3.cbnzF 9 9) (by simp [hMidG])
  obtain ⟨x5, hx5⟩ : ∃ y, y = step3 (bb (I.cmpI 9 0)) y0 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ y, y = step3 (bb (I.bc Cond.ge 2)) x5 := ⟨_, rfl⟩
  obtain ⟨x7, hx7⟩ : ∃ y, y = step3 (bb (I.mov 16 9)) x6 := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ y, y = step3 (I3.addsC 11 11 9) x7 := ⟨_, rfl⟩
  obtain ⟨x9, hx9⟩ : ∃ y, y = step3 (I3.bhs 11) x8 := ⟨_, rfl⟩
  obtain ⟨x10, hx10⟩ : ∃ y, y = step3 (I3.lsrI 9 11 40) x9 := ⟨_, rfl⟩
  obtain ⟨x11, hx11⟩ : ∃ y, y = step3 (I3.cbnzF 9 9) x10 := ⟨_, rfl⟩
  have e5 : x5.s = ({ y0.s with pc := y0.s.pc + 1 } : St).flagsSub (y0.s.r 9) (immW 0) := by rw [hx5]; rfl
  have hhold : Cond.ge.holds x5.s = true := by
    rw [e5, hold_ge, hr9']
    have h0 : (immW 0).toInt = 0 := by simp [immW]
    have h1 : (BitVec.ofNat 64 v).toInt = (v : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
    rw [h0, h1]; simp
  have p5 : x5.s.pc = b + 9 := by rw [hx5]; simp [bb, step3, step2, step, p1]
  have p6 : x6.s.pc = b + 11 := by
    rw [hx6]; simp only [bb, step3, step2, step, p5]
    have : Cond.ge.holds x5.s = true := hhold
    simp [this]
  have f5 : x5.s.r = y0.s.r ∧ x5.h = y0.h ∧ x5.hb = y0.hb ∧ x5.sp = y0.sp ∧ x5.s.stk = y0.s.stk ∧ x5.s.lr = y0.s.lr ∧ x5.c = y0.c := by
    rw [hx5]; simp [bb, step3, step2, step, St.flagsSub]
  have f6 : x6.s.r = x5.s.r ∧ x6.h = x5.h ∧ x6.hb = x5.hb ∧ x6.sp = x5.sp ∧ x6.s.stk = x5.s.stk ∧ x6.s.lr = x5.s.lr ∧ x6.c = x5.c := by
    rw [hx6]; simp only [bb, step3, step2, step, hhold]; simp
  have g5 : Steps3 P y0 x5 := by rw [hx5]; exact go1 _ _ (by omega) (by simpa using q0)
  have g6 : Steps3 P x5 x6 := by rw [hx6]; exact go1 _ _ p5 (by simpa [Nat.add_assoc] using q1)
  have r9' : x6.s.r 9 = BitVec.ofNat 64 v := by rw [f6.1, f5.1, hr9']
  have r11' : x6.s.r 11 = BitVec.ofInt 64 (c:Int) := by rw [f6.1, f5.1, hr11']
  have p7 : x7.s.pc = b + 12 := by rw [hx7]; simp [bb, step3, step2, step, p6]
  have g7 : Steps3 P x6 x7 := by rw [hx7]; exact go1 _ _ p6 (by simpa [Nat.add_assoc] using q3)
  have f7 : x7.s.r 9 = x6.s.r 9 ∧ x7.s.r 11 = x6.s.r 11 ∧ x7.h = x6.h ∧ x7.hb = x6.hb ∧ x7.sp = x6.sp ∧ x7.s.stk = x6.s.stk ∧ x7.s.lr = x6.s.lr ∧ x7.c = x6.c ∧
      (∀ j, j ≠ 16 → x7.s.r j = x6.s.r j) := by
    rw [hx7]; simp [bb, step3, step2, step, St.set]; intro j hj; simp [hj]
  have hvv : v + c < 2 ^ 64 := by omega
  have hsum : (BitVec.ofNat 64 v + BitVec.ofInt 64 (c:Int) : W) = BitVec.ofNat 64 (v + c) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ofIntc c hc, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  have hsum2 : (BitVec.ofNat 64 c + BitVec.ofNat 64 v : W) = BitVec.ofNat 64 (v + c) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : v + c < 2 ^ 64)]
    omega
  have hnc : ¬ (2 ^ 64 ≤ (BitVec.ofNat 64 v : W).toNat + (BitVec.ofInt 64 (c:Int) : W).toNat) := by
    rw [ofIntc c hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]; omega
  have p8 : x8.s.pc = b + 13 := by rw [hx8]; simp [step3, p7]
  have g8 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (by simpa [Nat.add_assoc] using q4)
  have c8 : x8.c = false := by
    rw [hx8]; simp only [step3]
    rw [f7.2.1, r11', f7.1, r9']
    have hm : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (by omega)
    simp [hm]; omega
  have r8_11 : x8.s.r 11 = BitVec.ofNat 64 (v + c) := by
    rw [hx8]; simp [step3, St.set, f7.2.1, r11', f7.1, r9', hsum, hsum2]
  have f8 : x8.s.r 9 = BitVec.ofNat 64 v ∧ x8.h = x7.h ∧ x8.hb = x7.hb ∧ x8.sp = x7.sp ∧ x8.s.stk = x7.s.stk ∧ x8.s.lr = x7.s.lr ∧
      (∀ j, j ≠ 11 → x8.s.r j = x7.s.r j) := by
    rw [hx8]; simp [step3, St.set, f7.1, r9']; intro j hj; simp [hj]
  have p9 : x9.s.pc = b + 14 := by rw [hx9]; simp [step3, c8, p8]
  have g9 : Steps3 P x8 x9 := by rw [hx9]; exact go1 _ _ p8 (by simpa [Nat.add_assoc] using q5)
  have f9 : x9.s = { x8.s with pc := x8.s.pc + 1 } ∧ x9.h = x8.h ∧ x9.hb = x8.hb ∧ x9.sp = x8.sp ∧ x9.c = x8.c := by
    rw [hx9]; simp [step3, c8]
  have sh40 : (BitVec.ofNat 64 (v + c) >>> 40 : W) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hvv]; omega
  have p10 : x10.s.pc = b + 15 := by rw [hx10]; simp [step3, f9.1, p8]
  have g10 : Steps3 P x9 x10 := by rw [hx10]; exact go1 _ _ p9 (by simpa [Nat.add_assoc] using q6)
  have r10_9 : x10.s.r 9 = 0 := by
    rw [hx10]; simp [step3, St.set, f9.1, r8_11, sh40]
  have p11 : x11.s.pc = b + 16 := by rw [hx11]; simp [step3, r10_9, p10]
  have g11 : Steps3 P x10 x11 := by rw [hx11]; exact go1 _ _ p10 (by simpa [Nat.add_assoc] using q7)
  have f10 : x10.s.r 11 = x9.s.r 11 ∧ (∀ j, j ≠ 9 → x10.s.r j = x9.s.r j) ∧ x10.h = x9.h ∧ x10.hb = x9.hb ∧ x10.sp = x9.sp ∧ x10.s.stk = x9.s.stk := by
    rw [hx10]; simp [step3, St.set]; intro j hj; simp [hj]
  have f11 : x11.s.r = x10.s.r ∧ x11.h = x10.h ∧ x11.hb = x10.hb ∧ x11.sp = x10.sp ∧ x11.s.stk = x10.s.stk := by
    rw [hx11]; simp [step3, r10_9]
  have r11fin : x11.s.r 11 = BitVec.ofNat 64 (v + c) := by rw [f11.1, f10.1, f9.1]; simpa using r8_11
  have rj : ∀ j, j ≠ 9 → j ≠ 11 → j ≠ 16 → x11.s.r j = y0.s.r j := fun j h9 h11 h16 => by
    rw [f11.1, f10.2.1 j h9, f9.1]; simp only []
    rw [f8.2.2.2.2.2.2 j h11, f7.2.2.2.2.2.2.2.2 j h16, f6.1, f5.1]
  have e11 : x11.sp = x.sp ∧ x11.h = x.h ∧ x11.hb = x.hb ∧ x11.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [f11.2.2.2.1, f10.2.2.2.2.1, f9.2.2.2.1, f8.2.2.2.1, f7.2.2.2.2.1, f6.2.2.2.1, f5.2.2.2.1, hs1]
    · rw [f11.2.1, f10.2.2.1, f9.2.1, f8.2.1, f7.2.2.1, f6.2.1, f5.2.1, hh1]
    · rw [f11.2.2.1, f10.2.2.2.1, f9.2.2.1, f8.2.2.1, f7.2.2.2.1, f6.2.2.1, f5.2.2.1, hb1]
    · rw [f11.2.2.2.2, f10.2.2.2.2.2, f9.1, f8.2.2.2.2.1, f7.2.2.2.2.2.1, f6.2.2.2.2.1, f5.2.2.2.2.1, hk1]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := stkPre_ok sh hsh P (b + 16) x11 (fun k z hk => by
    have := hP4 k z hk; rw [hl1, hm] at this; simpa [Nat.add_assoc] using this) p11
  refine ⟨runB (stkPreL sh) x11, g1.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans (g10.trans (g11.trans a1))))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2]
  · rw [a7 0 (by decide) (by decide) (by decide), rj 0 (by decide) (by decide) (by decide), hr0']
  · rw [a4, r11fin, e11.1]
  · rw [a5, r11fin]
  · rw [a3, r11fin, e11.1]
  · rw [a10, e11.2.2.1]
  · rw [a9, e11.2.1]
  · rw [a11, e11.2.2.2]
  · rw [a7 29 (by decide) (by decide) (by decide), rj 29 (by decide) (by decide) (by decide), hr29']





theorem lg_call_ok (sh : Nat) (cb ct : List Int) (g v : Nat) (hsh : sh < 64) (hv : v + 1 < 2 ^ 62) (hB : lHB sh cb ct g v)
    (t : Int) (P : Array I3) (pcb : Nat)
    (hG : ∀ k z, (fnFrame gPre (lBA sh cb ct))[k]? = some z → P[g + k]? = some z)
    (hbl : P[pcb]? = some (I3.base (I2.bl t))) (hg : (Int.ofNat pcb + t).toNat = g)
    (x : HSt) (hpc : x.s.pc = pcb) (hr0 : x.s.r 0 = BitVec.ofNat 64 v)
    (hPr : lPr sh cb ct v (x.s.r 8).toNat)
    (hlim : (lcnt cb ct v) ≤ (x.s.r 15).toNat) :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = pcb + 1 ∧ (z.s.r 1).toNat = (lcnt cb ct v) ∧ z.s.m = x.s.m ∧
      z.h = x.h ∧ z.sp = x.sp ∧ z.s.stk = x.s.stk := by
  obtain ⟨hE, hG2⟩ := hP_split hG
  obtain ⟨hPre, hG3⟩ := hP_split hG2
  obtain ⟨hBody, hG4⟩ := hP_split hG3
  obtain ⟨x4, hx4⟩ : ∃ v, v = step3 (I3.base (I2.bl t)) x := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ v, v = step3 (I3.base I2.enter) x4 := ⟨_, rfl⟩
  have p4 : x4.s.pc = g := by rw [← hg]; simp [hx4, step3, step2, hpc]
  have p5 : x5.s.pc = g + 1 := by simp [hx5, step3, step2, p4]
  have g4 : Steps3 P x x4 := by rw [hx4]; exact go1 _ _ hpc hbl
  have g45 : Steps3 P x4 x5 := by rw [hx5]; exact go1 _ _ p4 (at_pc (hE 0 _ (by simp)) (by omega))
  have f4 : x4.s.m = x.s.m ∧ x4.h = x.h ∧ x4.hb = x.hb ∧ x4.sp = x.sp ∧ x4.s.stk = x.s.stk ∧ x4.s.r 8 = x.s.r 8 ∧
      x4.s.r 15 = x.s.r 15 ∧ x4.s.r 0 = x.s.r 0 ∧ x4.s.lr = pcb + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx4, step3, step2, hpc]
  have f5 : x5.s.m = (fun _ => 0) ∧ x5.h = x.h ∧ x5.hb = x.hb ∧ x5.sp = x.sp ∧ x5.s.stk = (x.s.m, pcb + 1) :: x.s.stk ∧
      x5.s.r 8 = x.s.r 8 ∧ x5.s.r 15 = x.s.r 15 ∧ x5.s.r 0 = x.s.r 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx5, step3, step2, f4]
  obtain ⟨x6, g56, p6, d6, s6, hb6, h6, sp6, k6, good⟩ :=
    preMem1_ok gN gSd gSl (BitVec.ofNat 64 v) (by decide) (by decide) (by decide) (lPr sh cb ct v) (lcnt cb ct v)
      (fun x2 => lPr sh cb ct v (x2.s.m gSd).toNat ∧ x2.s.m gN = BitVec.ofNat 64 v)
      (fun x2 hP _ hm => ⟨hP, hm⟩) g P (fun k z hk => at_pc (hPre k z hk) (by simp <;> omega)) x5 p5 f5.1
      (by rw [f5.2.2.2.2.2.2.2]; exact hr0)
      (by rw [f5.2.2.2.2.2.1]; exact hPr) (by rw [f5.2.2.2.2.2.2.1]; exact hlim)
  have hsr' : ∀ k v', (fun _ => (none : Option (BitVec 8))) k = some v' → x6.hb k = v' := fun k v' hv' => by simp at hv'
  have hr' : (lcnt cb ct v) ≤ (x6.s.m gSl).toNat := by rw [s6, f5.2.2.2.2.2.2.1]; exact hlim
  obtain ⟨y, gy, py, r1, -, -, h7, sp7, k7⟩ := hB P (lEnv_on sh cb ct g P hG)
    (fun k z hk => at_pc (hBody k z hk) (by simp <;> omega)) x6 p6 good hsr' hr' (lob_len sh cb ct v)
  obtain ⟨x7, hx7⟩ : ∃ v, v = step3 (I3.base I2.leave) y := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = step3 (I3.base I2.ret) x7 := ⟨_, rfl⟩
  have hk7 : y.s.stk = (x.s.m, pcb + 1) :: x.s.stk := by rw [k7, k6, f5.2.2.2.2.1]
  have p7 : x7.s.pc = g + 1 + gPre.size + (lBA sh cb ct).size + 1 := by simp [hx7, step3, step2, hk7, py]
  have f7 : x7.s.lr = pcb + 1 ∧ x7.s.m = x.s.m ∧ x7.s.stk = x.s.stk ∧ x7.h = y.h ∧ x7.sp = y.sp ∧
      x7.s.r = y.s.r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx7, step3, step2, hk7]
  have gz : Steps3 P y x8 := by
    have a1 : Steps3 P y x7 := by rw [hx7]; exact go1 _ _ py (at_pc (hG4 0 _ (by simp)) (by simp <;> omega))
    have a2 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (at_pc (hG4 1 _ (by simp)) (by simp <;> omega))
    exact a1.trans a2
  refine ⟨x8, g4.trans (g45.trans (g56.trans (gy.trans gz))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx8, step3, step2, f7.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2, r1]
  · simp [hx8, step3, step2, f7.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.1, h7, h6, f5.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.1, sp7, sp6, f5.2.2.2.1]
  · simp [hx8, step3, step2, f7.2.2.1]



theorem lcnt_eq (cb ct : List Int) : ∀ v, lcnt cb ct v = cb.length + v * ct.length
  | 0 => by simp [lcnt]
  | v + 1 => by simp only [lcnt, lcnt_eq cb ct v, Nat.add_mul, Nat.one_mul]; omega

def lCode (c sh : Nat) (t : Int) : Array I3 := (lHead c sh).toArray ++ (#[I3.base (I2.bl t)] ++ (stkSkipL.toArray ++ hTail.toArray))

theorem lHead_len (c sh : Nat) : (lHead c sh).length = 22 := by simp [lHead, lL1, hMidG, stkPreL]

theorem lCaller_ok (sh : Nat) (cb ct : List Int) (c g v : Nat) (hc : c ≤ 2 ^ 20) (hcc : c = cb.length + 1) (hct : ct.length = 1) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hv : v < 2 ^ 20) (t : Int) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (lCode c sh t)[k]? = some z → P[b + k]? = some z)
    (ht : (Int.ofNat (b + 22) + t).toNat = g)
    (hG : ∀ k z, (fnFrame gPre (lBA sh cb ct))[k]? = some z → P[g + k]? = some z)
    (hpc : x.s.pc = b) (hr0 : x.s.r 0 = BitVec.ofNat 64 v)
    (hroom : (stkBytes sh (BitVec.ofNat 64 (v + c))).toNat + 2 ^ sh ≤ x.sp.toNat) (hsp : x.sp.toNat ≤ 2 ^ 60) :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = x.s.lr ∧ z.s.r 0 = BitVec.ofNat 64 (lcnt cb ct v) ∧ z.sp = z.s.r 29 ∧
      z.s.stk = x.s.stk ∧ z.s.m = x.s.m := by
  obtain ⟨hPh, hPr⟩ := hP_split hP
  obtain ⟨hPb, hPst⟩ := hP_split hPr
  obtain ⟨hPs, hPt⟩ := hP_split hPst
  have hhs : (lHead c sh).toArray.size = 22 := by simp [lHead_len c sh]
  have hPh' : ∀ k z, (lHead c sh)[k]? = some z → P[b + k]? = some z := fun k z hk => hPh k z (by simpa using hk)
  have hbl : P[b + 22]? = some (I3.base (I2.bl t)) := by
    have := hPb 0 (I3.base (I2.bl t)) (by simp); rw [hhs] at this; simpa using this
  obtain ⟨x4, g4, p4, r04, r84, r154, sp4, hb4, h4, k4, r294⟩ := lPrefix_ok c sh hc hsh v hv P b x hPh' hpc hr0
  have hB := (lK_all sh cb ct g (by omega) v (by omega)).1
  have hbyt0 : (stkBytes sh (BitVec.ofNat 64 (v + c))).toNat < 2 ^ 64 := (stkBytes sh (BitVec.ofNat 64 (v + c))).isLt
  have hd : (x.sp - stkBytes sh (BitVec.ofNat 64 (v + c))).toNat = x.sp.toNat - (stkBytes sh (BitVec.ofNat 64 (v + c))).toNat := by
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (Nat.le_add_right _ _) hroom))
  have hlc : lcnt cb ct v + 1 = v + c := by rw [lcnt_eq, hct]; omega
  have hw8 : 2 ^ sh ≤ 8 := by rcases hsh with rfl | rfl | rfl <;> decide
  have hm8 : lcnt cb ct v * 2 ^ sh ≤ 2 ^ 21 * 8 := Nat.mul_le_mul (by omega) hw8
  have h60 : (2:Nat) ^ 60 + 2 ^ 21 * 8 < 2 ^ 64 := by decide
  have hPr4 : lPr sh cb ct v (x4.s.r 8).toNat := by
    rw [r84, hd]
    unfold lPr
    omega
  obtain ⟨zc, gzc, pzc, r1z0, mzc, hzc, spzc, kzc⟩ := lg_call_ok sh cb ct g v (by rcases hsh with rfl | rfl | rfl <;> decide) (by omega) hB t P (b + 22) hG hbl ht x4 p4 r04 hPr4
    (by rw [r154]; simp [BitVec.toNat_ofNat]; omega)
  have sk_at : P[b + 23]? = some (bb (I.b 3)) := by
    have := hPs 0 (bb (I.b 3)) (by simp [stkSkipL]); rw [hhs] at this; simpa using this
  obtain ⟨z, hzd⟩ : ∃ z, z = step3 (bb (I.b 3)) zc := ⟨_, rfl⟩
  have gz : Steps3 P x4 z := gzc.trans (by rw [hzd]; exact go1 _ _ pzc sk_at)
  have pz : z.s.pc = b + 26 := by simp [hzd, bb, step3, step2, step, pzc]
  have zs : z.s = { zc.s with pc := zc.s.pc + 3 } := by rw [hzd]; simp [bb, step3, step2, step]
  have r1z : (z.s.r 1).toNat = lcnt cb ct v := by rw [zs]; exact r1z0
  have mz : z.s.m = x4.s.m := by rw [zs]; exact mzc
  have hz : z.h = x4.h := by rw [hzd]; simp [bb, step3, step2, step, hzc]
  have spz : z.sp = x4.sp := by rw [hzd]; simp [bb, step3, step2, step, spzc]
  have kz : z.s.stk = x4.s.stk := by rw [zs]; exact kzc
  have hTl : ∀ k z', hTail[k]? = some z' → P[b + 22 + 1 + 3 + k]? = some z' := fun k z' hk => by
    have := hPt k z' (by simpa using hk); rw [hhs] at this
    simpa [Nat.add_assoc, stkSkipL] using this
  have t0 : P[b + 26]? = some (bb (I.mov 9 0)) := by simpa using hTl 0 _ (by simp [hTail])
  have t1 : P[b + 27]? = some (bb (I.mov 0 1)) := by simpa using hTl 1 _ (by simp [hTail])
  have t2 : P[b + 28]? = some (I3.spMov 29) := by simpa using hTl 2 _ (by simp [hTail])
  have t3 : P[b + 29]? = some (I3.base I2.leave) := by simpa using hTl 3 _ (by simp [hTail])
  have t4 : P[b + 30]? = some (I3.base I2.ret) := by simpa using hTl 4 _ (by simp [hTail])
  obtain ⟨z1, hz1⟩ : ∃ y, y = step3 (bb (I.mov 9 0)) z := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ y, y = step3 (bb (I.mov 0 1)) z1 := ⟨_, rfl⟩
  obtain ⟨z3, hz3⟩ : ∃ y, y = step3 (I3.spMov 29) z2 := ⟨_, rfl⟩
  obtain ⟨z4, hz4⟩ : ∃ y, y = step3 (I3.base I2.leave) z3 := ⟨_, rfl⟩
  obtain ⟨z5, hz5⟩ : ∃ y, y = step3 (I3.base I2.ret) z4 := ⟨_, rfl⟩
  have pz1 : z1.s.pc = b + 27 := by simp [hz1, bb, step3, step2, step, pz]
  have pz2 : z2.s.pc = b + 28 := by simp [hz2, bb, step3, step2, step, pz1]
  have pz3 : z3.s.pc = b + 29 := by simp [hz3, step3, pz2]
  have kz' : z.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by rw [kz, k4]
  have kz2 : z2.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hz2, hz1, bb, step3, step2, step, kz']
  have kz3 : z3.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hz3, hz2, hz1, bb, step3, step2, step, kz']
  have pz4 : z4.s.pc = b + 30 := by simp [hz4, step3, step2, kz3, pz3]
  have lz4 : z4.s.lr = x.s.lr := by simp [hz4, step3, step2, kz3]
  have s0 : Steps3 P z z1 := by rw [hz1]; exact go1 _ _ pz t0
  have s1 : Steps3 P z1 z2 := by rw [hz2]; exact go1 _ _ pz1 t1
  have s2 : Steps3 P z2 z3 := by rw [hz3]; exact go1 _ _ pz2 t2
  have s3 : Steps3 P z3 z4 := by rw [hz4]; exact go1 _ _ pz3 t3
  have s4 : Steps3 P z4 z5 := by rw [hz5]; exact go1 _ _ pz4 t4
  have r1' : z2.s.r 0 = z.s.r 1 := by simp [hz2, hz1, bb, step3, step2, step, St.set]
  have m4 : z4.s.m = x.s.m := by simp [hz4, step3, step2, kz3]
  refine ⟨z5, g4.trans (gz.trans (s0.trans (s1.trans (s2.trans (s3.trans s4))))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hz5, step3, step2, lz4]
  · have : z4.s.r 0 = z.s.r 1 := by
      have e3 : z3.s.r 0 = z.s.r 1 := by simp [hz3, step3, r1']
      simp [hz4, step3, step2, kz3, e3]
    simp only [hz5, step3, step2, this]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, r1z]
    omega
  · simp [hz5, step3, step2, hz4, hz3, kz2]
  · simp [hz5, step3, step2, hz4, kz3]
  · simp [hz5, step3, step2, m4]







theorem lCode_size (c sh : Nat) (t : Int) : (lCode c sh t).size = 31 := by
  simp [lCode, lHead, lL1, hMidG, stkPreL, stkSkipL, hTail]

def lP0 (c sh : Nat) (cb ct : List Int) : Array I3 := lCode c sh 9 ++ fnFrame gPre (lBA sh cb ct)

theorem lFinal (sh : Nat) (cb ct : List Int) (c n : Nat) (hc : c ≤ 2 ^ 20) (hcc : c = cb.length + 1) (hct : ct.length = 1) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hn : n < 2 ^ 20) :
    ∃ z : HSt, Steps3 (lP0 c sh cb ct) (hx0 n) z ∧ z.s.pc = 0 ∧ z.s.r 0 = BitVec.ofNat 64 (lcnt cb ct n) ∧ z.sp = z.s.r 29 := by
  have hs : (lCode c sh 9).size = 31 := lCode_size c sh 9
  have hsp : (hx0 n).sp.toNat = 2 ^ 40 := by
    simp [hx0, BitVec.toNat_ofNat]
  have hw : (2:Nat) ^ sh ≤ 8 := by rcases hsh with rfl | rfl | rfl <;> decide
  have hb := stkBytes_le (BitVec.ofNat 64 (n + c)) sh (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have : (n + c) * 2 ^ sh ≤ (2 ^ 20 + 2 ^ 20) * 8 := Nat.mul_le_mul (by omega) hw
    have : (2:Nat) ^ 21 * 8 + 15 < 2 ^ 64 := by decide
    omega)
  obtain ⟨z, g, p, r, s, -⟩ := lCaller_ok sh cb ct c 31 n hc hcc hct hsh hn 9 (lP0 c sh cb ct) 0 (hx0 n)
    (fun k z hk => by
      have hl : k < 31 := by obtain ⟨h, _⟩ := Array.getElem?_eq_some_iff.mp hk; omega
      simp only [lP0, Nat.zero_add]; rw [Array.getElem?_append_left (by omega)]; exact hk)
    (by simp)
    (fun k z hk => by
      simp only [lP0]; rw [Array.getElem?_append_right (by omega), hs]; simpa using hk)
    rfl (by simp [hx0])
    (by
      rw [hsp]
      have : (n + c) * 2 ^ sh ≤ (2 ^ 20 + 2 ^ 20) * 8 := Nat.mul_le_mul (by omega) hw
      have : (2:Nat) ^ 21 * 8 + 15 + 4 < 2 ^ 40 := by decide
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
      omega)
    (by rw [hsp]; decide)
  exact ⟨z, g, by simpa [hx0] using p, r, s⟩


#print axioms lPrefix_ok
#print axioms lg_call_ok
#print axioms lCaller_ok
#print axioms lFinal


/-! ### `|ct| = k ≥ 2` の呼び元(上界が `n * k + c`)

`g : n ? n < 1 : 底 / (g (n - 1))~ 末尾`(末尾が `k` 語)の `h` の上界は `c + n * k`(`c = |cb| + k`)。
`k = 1` のときの `lCode` と違い、積を取る 4 命令(`mov x10,#k; umulh x12,x9,x10; cbnz x12,…; mul x9,x9,x10`)が入る。
積は `n < 2^20`・`k ≤ 2^15` で溢れない。 -/


def tl4 : List I3 := [I3.addsC 11 11 9, I3.bhs 11, I3.lsrI 9 11 40, I3.cbnzF 9 9]

theorem lTailK_ok (c sh w : Nat) (hc : c ≤ 2 ^ 20) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hw : w + c < 2 ^ 40) (P : Array I3) (b : Nat) (y : HSt)
    (hP : ∀ k z, (tl4 ++ stkPreL sh)[k]? = some z → P[b + k]? = some z)
    (hpc : y.s.pc = b) (hr9 : y.s.r 9 = BitVec.ofNat 64 w) (hr11 : y.s.r 11 = BitVec.ofInt 64 (c:Int)) :
    ∃ x4 : HSt, Steps3 P y x4 ∧ x4.s.pc = b + 10 ∧ x4.s.r 0 = y.s.r 0 ∧ x4.s.r 8 = y.sp - stkBytes sh (BitVec.ofNat 64 (w + c)) ∧
      x4.s.r 15 = BitVec.ofNat 64 (w + c) ∧ x4.sp = y.sp - stkBytes sh (BitVec.ofNat 64 (w + c)) ∧ x4.hb = y.hb ∧ x4.h = y.h ∧
      x4.s.stk = y.s.stk ∧ x4.s.r 29 = y.s.r 29 := by
  obtain ⟨hP3, hP4⟩ := hPL_split hP
  have hm : tl4.length = 4 := rfl
  have q4 := hP3 0 (I3.addsC 11 11 9) (by simp [tl4])
  have q5 := hP3 1 (I3.bhs 11) (by simp [tl4])
  have q6 := hP3 2 (I3.lsrI 9 11 40) (by simp [tl4])
  have q7 := hP3 3 (I3.cbnzF 9 9) (by simp [tl4])
  obtain ⟨x8, hx8⟩ : ∃ y', y' = step3 (I3.addsC 11 11 9) y := ⟨_, rfl⟩
  obtain ⟨x9, hx9⟩ : ∃ y', y' = step3 (I3.bhs 11) x8 := ⟨_, rfl⟩
  obtain ⟨x10, hx10⟩ : ∃ y', y' = step3 (I3.lsrI 9 11 40) x9 := ⟨_, rfl⟩
  obtain ⟨x11, hx11⟩ : ∃ y', y' = step3 (I3.cbnzF 9 9) x10 := ⟨_, rfl⟩
  have hvv : w + c < 2 ^ 64 := by omega
  have hsum : (BitVec.ofNat 64 w + BitVec.ofInt 64 (c:Int) : W) = BitVec.ofNat 64 (w + c) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ofIntc c hc, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)]
  have hsum2 : (BitVec.ofNat 64 c + BitVec.ofNat 64 w : W) = BitVec.ofNat 64 (w + c) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : w + c < 2 ^ 64)]
    omega
  have p8 : x8.s.pc = b + 1 := by rw [hx8]; simp [step3, hpc]
  have g8 : Steps3 P y x8 := by rw [hx8]; exact go1 _ _ hpc (by simpa using q4)
  have c8 : x8.c = false := by
    rw [hx8]; simp only [step3]
    rw [hr11, hr9]
    have hm : w % 2 ^ 64 = w := Nat.mod_eq_of_lt (by omega)
    simp [hm]; omega
  have r8_11 : x8.s.r 11 = BitVec.ofNat 64 (w + c) := by
    rw [hx8]; simp [step3, St.set, hr11, hr9, hsum2]
  have f8 : x8.s.r 9 = BitVec.ofNat 64 w ∧ x8.h = y.h ∧ x8.hb = y.hb ∧ x8.sp = y.sp ∧ x8.s.stk = y.s.stk ∧ x8.s.lr = y.s.lr ∧
      (∀ j, j ≠ 11 → x8.s.r j = y.s.r j) := by
    rw [hx8]; simp [step3, St.set, hr9]; intro j hj; simp [hj]
  have p9 : x9.s.pc = b + 2 := by rw [hx9]; simp [step3, c8, p8]
  have g9 : Steps3 P x8 x9 := by rw [hx9]; exact go1 _ _ p8 (by simpa using q5)
  have f9 : x9.s = { x8.s with pc := x8.s.pc + 1 } ∧ x9.h = x8.h ∧ x9.hb = x8.hb ∧ x9.sp = x8.sp ∧ x9.c = x8.c := by
    rw [hx9]; simp [step3, c8]
  have sh40 : (BitVec.ofNat 64 (w + c) >>> 40 : W) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hvv]; omega
  have p10 : x10.s.pc = b + 3 := by rw [hx10]; simp [step3, f9.1, p8]
  have g10 : Steps3 P x9 x10 := by rw [hx10]; exact go1 _ _ p9 (by simpa using q6)
  have r10_9 : x10.s.r 9 = 0 := by
    rw [hx10]; simp [step3, St.set, f9.1, r8_11, sh40]
  have p11 : x11.s.pc = b + 4 := by rw [hx11]; simp [step3, r10_9, p10]
  have g11 : Steps3 P x10 x11 := by rw [hx11]; exact go1 _ _ p10 (by simpa using q7)
  have f10 : x10.s.r 11 = x9.s.r 11 ∧ (∀ j, j ≠ 9 → x10.s.r j = x9.s.r j) ∧ x10.h = x9.h ∧ x10.hb = x9.hb ∧ x10.sp = x9.sp ∧ x10.s.stk = x9.s.stk := by
    rw [hx10]; simp [step3, St.set]; intro j hj; simp [hj]
  have f11 : x11.s.r = x10.s.r ∧ x11.h = x10.h ∧ x11.hb = x10.hb ∧ x11.sp = x10.sp ∧ x11.s.stk = x10.s.stk := by
    rw [hx11]; simp [step3, r10_9]
  have r11fin : x11.s.r 11 = BitVec.ofNat 64 (w + c) := by rw [f11.1, f10.1, f9.1]; simpa using r8_11
  have rj : ∀ j, j ≠ 9 → j ≠ 11 → x11.s.r j = y.s.r j := fun j h9 h11 => by
    rw [f11.1, f10.2.1 j h9, f9.1]; simp only []
    rw [f8.2.2.2.2.2.2 j h11]
  have e11 : x11.sp = y.sp ∧ x11.h = y.h ∧ x11.hb = y.hb ∧ x11.s.stk = y.s.stk := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [f11.2.2.2.1, f10.2.2.2.2.1, f9.2.2.2.1, f8.2.2.2.1]
    · rw [f11.2.1, f10.2.2.1, f9.2.1, f8.2.1]
    · rw [f11.2.2.1, f10.2.2.2.1, f9.2.2.1, f8.2.2.1]
    · rw [f11.2.2.2.2, f10.2.2.2.2.2, f9.1, f8.2.2.2.2.1]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := stkPre_ok sh hsh P (b + 4) x11 (fun k z hk => by
    have := hP4 k z hk; rw [hm] at this; simpa [Nat.add_assoc] using this) p11
  refine ⟨runB (stkPreL sh) x11, g8.trans (g9.trans (g10.trans (g11.trans a1))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a2]
  · rw [a7 0 (by decide) (by decide) (by decide), rj 0 (by decide) (by decide)]
  · rw [a4, r11fin, e11.1]
  · rw [a5, r11fin]
  · rw [a3, r11fin, e11.1]
  · rw [a10, e11.2.2.1]
  · rw [a9, e11.2.1]
  · rw [a11, e11.2.2.2]
  · rw [a7 29 (by decide) (by decide) (by decide), rj 29 (by decide) (by decide)]


def lMid0 : List I3 := [bb (I.cmpI 9 0), bb (I.bc Cond.ge 2), bb (I.movi 9 0), bb (I.mov 16 9)]
def blkK (k : Nat) : List I3 := [bb (I.movi 10 (k:Int)), I3.umulh 12 9 10, I3.cbnzF 12 14, bb (I.mul 9 9 10)]
def lHeadK (c k sh : Nat) : List I3 := lL1 c ++ (lMid0 ++ (blkK k ++ (tl4 ++ stkPreL sh)))

theorem kblk_steps (k : Nat) (hk : k ≤ 2 ^ 20) (P : Array I3) (b : Nat) (y : HSt)
    (h1 : (y.s.r 9).toNat * k < 2 ^ 64)
    (hP : ∀ i z, (blkK k)[i]? = some z → P[b + i]? = some z) (hpc : y.s.pc = b) :
    Steps3 P y (runB (blkK k) y) ∧ (runB (blkK k) y).s.pc = b + 4 ∧
    (runB (blkK k) y).s.r 9 = BitVec.ofNat 64 ((y.s.r 9).toNat * k) ∧
    (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 12 → (runB (blkK k) y).s.r j = y.s.r j) ∧
    (runB (blkK k) y).s.m = y.s.m ∧ (runB (blkK k) y).sp = y.sp ∧ (runB (blkK k) y).h = y.h ∧
    (runB (blkK k) y).hb = y.hb ∧ (runB (blkK k) y).s.lr = y.s.lr ∧ (runB (blkK k) y).s.stk = y.s.stk := by
  have hko : (BitVec.ofInt 64 (k:Int) : W).toNat = k := ofIntc k hk
  have hu2 : BitVec.ofNat 64 ((y.s.r 9).toNat * k / 18446744073709551616) = (0 : W) := by
    have := umulh_zero (y.s.r 9) (BitVec.ofInt 64 (k:Int)) (by rw [hko]; exact h1); rw [hko] at this; simpa using this
  have hkm : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
  have hm2 : (y.s.r 9).toNat * k % 18446744073709551616 = (y.s.r 9).toNat * k := Nat.mod_eq_of_lt h1
  have hmulw : y.s.r 9 * BitVec.ofNat 64 k = BitVec.ofNat 64 ((y.s.r 9).toNat * k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hkm, hm2]
  have hd := seqD_ok P (blkK k) b y (by
    intro i hi
    have : i < 4 := by simpa [blkK] using hi
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp [runB, blkK, bb, step3, step2, step, St.set, hu2, hm2, hpc, hko, hkm, hmulw]) hP hpc
  refine ⟨hd.1, by simpa [blkK] using hd.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [runB, blkK, bb, step3, step2, step, St.set, hu2, hm2, hko, hkm, hmulw]
  · intro j h9 h10 h12; simp [runB, blkK, bb, step3, step2, step, St.set, hu2, hm2, hko, hkm, hmulw, h9, h10, h12]
  all_goals simp [runB, blkK, bb, step3, step2, step, St.set, hu2, hm2, hko, hkm, hmulw]

theorem lPrefixK_ok (c k sh : Nat) (hc : c ≤ 2 ^ 20) (hk : k ≤ 2 ^ 15) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (v : Nat) (hv : v < 2 ^ 20) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ i z, (lHeadK c k sh)[i]? = some z → P[b + i]? = some z) (hpc : x.s.pc = b) (hr0 : x.s.r 0 = BitVec.ofNat 64 v) :
    ∃ x4 : HSt, Steps3 P x x4 ∧ x4.s.pc = b + 26 ∧ x4.s.r 0 = BitVec.ofNat 64 v ∧ x4.s.r 8 = x.sp - stkBytes sh (BitVec.ofNat 64 (v * k + c)) ∧
      x4.s.r 15 = BitVec.ofNat 64 (v * k + c) ∧ x4.sp = x.sp - stkBytes sh (BitVec.ofNat 64 (v * k + c)) ∧ x4.hb = x.hb ∧ x4.h = x.h ∧
      x4.s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧ x4.s.r 29 = x.s.r 29 := by
  obtain ⟨hP1, hP2⟩ := hPL_split hP
  obtain ⟨hP3, hP4⟩ := hPL_split hP2
  have hl1 : (lL1 c).length = 8 := by simp [lL1]
  have hm : lMid0.length = 4 := rfl
  obtain ⟨hP5, hP6⟩ := hPL_split hP4
  have hbk4 : (blkK k).length = 4 := rfl
  obtain ⟨g1, p1⟩ := seq_ok P (lL1 c) b x hP1 (lL1_lin c) hpc
  rw [hl1] at p1
  have f1 : (runB (lL1 c) x).s.r 0 = BitVec.ofNat 64 v ∧ (runB (lL1 c) x).s.r 9 = BitVec.ofNat 64 v ∧ (runB (lL1 c) x).s.r 11 = BitVec.ofInt 64 (c:Int) ∧
      (runB (lL1 c) x).h = x.h ∧ (runB (lL1 c) x).hb = x.hb ∧ (runB (lL1 c) x).sp = x.sp ∧ (runB (lL1 c) x).s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧
      (runB (lL1 c) x).s.r 8 = x.s.r 8 ∧ (runB (lL1 c) x).s.r 15 = x.s.r 15 ∧ (runB (lL1 c) x).s.r 29 = x.s.r 29 ∧ (runB (lL1 c) x).s.lr = x.s.lr ∧
      (runB (lL1 c) x).c = x.c := by
    simp [runB, lL1, bb, step3, step2, step, St.set, hr0, hN, hA]
  obtain ⟨hr0', hr9', hr11', hh1, hb1, hs1, hk1, hr8', hr15', hr29', hlr1, hc1⟩ := f1
  obtain ⟨y0, hy0⟩ : ∃ y, y = runB (lL1 c) x := ⟨_, rfl⟩
  rw [← hy0] at g1 p1 hr0' hr9' hr11' hh1 hb1 hs1 hk1 hr8' hr15' hr29' hlr1 hc1
  have at_ : ∀ k (i : I3), lMid0[k]? = some i → P[b + 8 + k]? = some i := fun k i hk => by
    have := hP3 k i hk; rw [hl1] at this; exact this
  have q0 := at_ 0 (bb (I.cmpI 9 0)) (by simp [lMid0])
  have q1 := at_ 1 (bb (I.bc Cond.ge 2)) (by simp [lMid0])
  have q3 := at_ 3 (bb (I.mov 16 9)) (by simp [lMid0])
  obtain ⟨x5, hx5⟩ : ∃ y, y = step3 (bb (I.cmpI 9 0)) y0 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ y, y = step3 (bb (I.bc Cond.ge 2)) x5 := ⟨_, rfl⟩
  obtain ⟨x7, hx7⟩ : ∃ y, y = step3 (bb (I.mov 16 9)) x6 := ⟨_, rfl⟩
  have e5 : x5.s = ({ y0.s with pc := y0.s.pc + 1 } : St).flagsSub (y0.s.r 9) (immW 0) := by rw [hx5]; rfl
  have hhold : Cond.ge.holds x5.s = true := by
    rw [e5, hold_ge, hr9']
    have h0 : (immW 0).toInt = 0 := by simp [immW]
    have h1 : (BitVec.ofNat 64 v).toInt = (v : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
    rw [h0, h1]; simp
  have p5 : x5.s.pc = b + 9 := by rw [hx5]; simp [bb, step3, step2, step, p1]
  have p6 : x6.s.pc = b + 11 := by
    rw [hx6]; simp only [bb, step3, step2, step, p5]
    have : Cond.ge.holds x5.s = true := hhold
    simp [this]
  have f5 : x5.s.r = y0.s.r ∧ x5.h = y0.h ∧ x5.hb = y0.hb ∧ x5.sp = y0.sp ∧ x5.s.stk = y0.s.stk ∧ x5.s.lr = y0.s.lr ∧ x5.c = y0.c := by
    rw [hx5]; simp [bb, step3, step2, step, St.flagsSub]
  have f6 : x6.s.r = x5.s.r ∧ x6.h = x5.h ∧ x6.hb = x5.hb ∧ x6.sp = x5.sp ∧ x6.s.stk = x5.s.stk ∧ x6.s.lr = x5.s.lr ∧ x6.c = x5.c := by
    rw [hx6]; simp only [bb, step3, step2, step, hhold]; simp
  have g5 : Steps3 P y0 x5 := by rw [hx5]; exact go1 _ _ (by omega) (by simpa using q0)
  have g6 : Steps3 P x5 x6 := by rw [hx6]; exact go1 _ _ p5 (by simpa [Nat.add_assoc] using q1)
  have r9' : x6.s.r 9 = BitVec.ofNat 64 v := by rw [f6.1, f5.1, hr9']
  have r11' : x6.s.r 11 = BitVec.ofInt 64 (c:Int) := by rw [f6.1, f5.1, hr11']
  have p7 : x7.s.pc = b + 12 := by rw [hx7]; simp [bb, step3, step2, step, p6]
  have g7 : Steps3 P x6 x7 := by rw [hx7]; exact go1 _ _ p6 (by simpa [Nat.add_assoc] using q3)
  have f7 : x7.s.r 9 = x6.s.r 9 ∧ x7.s.r 11 = x6.s.r 11 ∧ x7.h = x6.h ∧ x7.hb = x6.hb ∧ x7.sp = x6.sp ∧ x7.s.stk = x6.s.stk ∧ x7.s.lr = x6.s.lr ∧ x7.c = x6.c ∧
      (∀ j, j ≠ 16 → x7.s.r j = x6.s.r j) := by
    rw [hx7]; simp [bb, step3, step2, step, St.set]; intro j hj; simp [hj]
  have hpr : y0.s.r 9 = BitVec.ofNat 64 v := hr9'
  have hv2 : (BitVec.ofNat 64 v : W).toNat = v := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hvk : v * k < 2 ^ 40 := by
    have : v * k ≤ 2 ^ 20 * 2 ^ 15 := Nat.mul_le_mul (by omega) hk
    have h35 : (2:Nat) ^ 20 * 2 ^ 15 < 2 ^ 40 := by decide
    omega
  have hmul1 : (x7.s.r 9).toNat * k < 2 ^ 64 := by
    rw [f7.1, r9', hv2]
    have h40 : (2:Nat) ^ 40 < 2 ^ 64 := by decide
    omega
  obtain ⟨gk, pk, rk9, rkj, rkm, rksp, rkh, rkhb, rklr, rkstk⟩ := kblk_steps k (by omega) P (b + 12) x7 hmul1
    (fun k' z hk' => by have := hP5 k' z hk'; rw [hl1, hm] at this; simpa [Nat.add_assoc] using this) p7
  obtain ⟨xd, hxd⟩ : ∃ y', y' = runB (blkK k) x7 := ⟨_, rfl⟩
  rw [← hxd] at gk pk rk9 rkj rkm rksp rkh rkhb rklr rkstk
  have rk9' : xd.s.r 9 = BitVec.ofNat 64 (v * k) := by
    rw [rk9, f7.1, r9', hv2]
  have rk11 : xd.s.r 11 = BitVec.ofInt 64 (c:Int) := by
    rw [rkj 11 (by decide) (by decide) (by decide), f7.2.1, r11']
  obtain ⟨x4, gT, pT, T0, T8, T15, Tsp, Thb, Th, Tstk, T29⟩ := lTailK_ok c sh (v * k) hc hsh (by
      have : c ≤ 2 ^ 20 := hc
      have h21 : (2:Nat) ^ 20 < 2 ^ 40 := by decide
      have h2 : v * k + c < 2 ^ 40 := by
        have h35 : (2:Nat) ^ 20 * 2 ^ 15 + 2 ^ 20 < 2 ^ 40 := by decide
        have : v * k ≤ 2 ^ 20 * 2 ^ 15 := Nat.mul_le_mul (by omega) hk
        omega
      exact h2) P (b + 16) xd
    (fun k' z hk' => by have := hP6 k' z hk'; rw [hl1, hm, hbk4] at this; simpa [Nat.add_assoc] using this) (by rw [pk]) rk9' rk11
  have csp : xd.sp = x.sp := by rw [rksp, f7.2.2.2.2.1, f6.2.2.2.1, f5.2.2.2.1, hs1]
  have ch : xd.h = x.h := by rw [rkh, f7.2.2.1, f6.2.1, f5.2.1, hh1]
  have chb : xd.hb = x.hb := by rw [rkhb, f7.2.2.2.1, f6.2.2.1, f5.2.2.1, hb1]
  have cstk : xd.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by rw [rkstk, f7.2.2.2.2.2.1, f6.2.2.2.2.1, f5.2.2.2.2.1, hk1]
  have c0 : xd.s.r 0 = BitVec.ofNat 64 v := by
    rw [rkj 0 (by decide) (by decide) (by decide), f7.2.2.2.2.2.2.2.2 0 (by decide), f6.1, f5.1, hr0']
  have c29 : xd.s.r 29 = x.s.r 29 := by
    rw [rkj 29 (by decide) (by decide) (by decide), f7.2.2.2.2.2.2.2.2 29 (by decide), f6.1, f5.1, hr29']
  refine ⟨x4, g1.trans (g5.trans (g6.trans (g7.trans (gk.trans gT)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pT]
  · rw [T0, c0]
  · rw [T8, csp]
  · rw [T15]
  · rw [Tsp, csp]
  · rw [Thb, chb]
  · rw [Th, ch]
  · rw [Tstk, cstk]
  · rw [T29, c29]


def lCodeK (c k sh : Nat) (t : Int) : Array I3 := (lHeadK c k sh).toArray ++ (#[I3.base (I2.bl t)] ++ (stkSkipL.toArray ++ hTail.toArray))

theorem lHeadK_len (c k sh : Nat) : (lHeadK c k sh).length = 26 := by simp [lHeadK, lL1, lMid0, blkK, tl4, stkPreL]

theorem lCallerK_ok (sh : Nat) (cb ct : List Int) (c k g v : Nat) (hc : c ≤ 2 ^ 20) (hk : k ≤ 2 ^ 15) (hcc : c = cb.length + ct.length) (hct : ct.length = k) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hv : v < 2 ^ 20) (t : Int) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ i z, (lCodeK c k sh t)[i]? = some z → P[b + i]? = some z)
    (ht : (Int.ofNat (b + 26) + t).toNat = g)
    (hG : ∀ i z, (fnFrame gPre (lBA sh cb ct))[i]? = some z → P[g + i]? = some z)
    (hpc : x.s.pc = b) (hr0 : x.s.r 0 = BitVec.ofNat 64 v)
    (hroom : (stkBytes sh (BitVec.ofNat 64 (v * k + c))).toNat + 2 ^ sh ≤ x.sp.toNat) (hsp : x.sp.toNat ≤ 2 ^ 60) :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = x.s.lr ∧ z.s.r 0 = BitVec.ofNat 64 (lcnt cb ct v) ∧ z.sp = z.s.r 29 ∧
      z.s.stk = x.s.stk ∧ z.s.m = x.s.m := by
  obtain ⟨hPh, hPr⟩ := hP_split hP
  obtain ⟨hPb, hPst⟩ := hP_split hPr
  obtain ⟨hPs, hPt⟩ := hP_split hPst
  have hhs : (lHeadK c k sh).toArray.size = 26 := by simp [lHeadK_len c k sh]
  have hPh' : ∀ i z, (lHeadK c k sh)[i]? = some z → P[b + i]? = some z := fun i z hi => hPh i z (by simpa using hi)
  have hbl : P[b + 26]? = some (I3.base (I2.bl t)) := by
    have := hPb 0 (I3.base (I2.bl t)) (by simp); rw [hhs] at this; simpa using this
  obtain ⟨x4, g4, p4, r04, r84, r154, sp4, hb4, h4, k4, r294⟩ := lPrefixK_ok c k sh hc hk hsh v hv P b x hPh' hpc hr0
  have hB := (lK_all sh cb ct g (by omega) v (by omega)).1
  have hbyt0 : (stkBytes sh (BitVec.ofNat 64 (v * k + c))).toNat < 2 ^ 64 := (stkBytes sh (BitVec.ofNat 64 (v * k + c))).isLt
  have hd : (x.sp - stkBytes sh (BitVec.ofNat 64 (v * k + c))).toNat = x.sp.toNat - (stkBytes sh (BitVec.ofNat 64 (v * k + c))).toNat := by
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (Nat.le_add_right _ _) hroom))
  have hvk : v * k ≤ 2 ^ 20 * 2 ^ 15 := Nat.mul_le_mul (by omega) hk
  have h35 : (2:Nat) ^ 20 * 2 ^ 15 + 2 ^ 20 < 2 ^ 40 := by decide
  have hlc : lcnt cb ct v + ct.length = v * k + c := by rw [lcnt_eq, hct]; omega
  have hlt : lcnt cb ct v < 2 ^ 40 := by omega
  have hvkc : v * k + c < 2 ^ 40 := by omega
  have hw8 : 2 ^ sh ≤ 8 := by rcases hsh with rfl | rfl | rfl <;> decide
  have hm8 : lcnt cb ct v * 2 ^ sh ≤ 2 ^ 40 * 8 := Nat.mul_le_mul (by omega) hw8
  have h60 : (2:Nat) ^ 60 + 2 ^ 40 * 8 < 2 ^ 64 := by decide
  have hPr4 : lPr sh cb ct v (x4.s.r 8).toNat := by
    rw [r84, hd]
    unfold lPr
    omega
  obtain ⟨zc, gzc, pzc, r1z0, mzc, hzc, spzc, kzc⟩ := lg_call_ok sh cb ct g v (by rcases hsh with rfl | rfl | rfl <;> decide) (by omega) hB t P (b + 26) hG hbl ht x4 p4 r04 hPr4
    (by rw [r154]; simp [BitVec.toNat_ofNat]; omega)
  have sk_at : P[b + 27]? = some (bb (I.b 3)) := by
    have := hPs 0 (bb (I.b 3)) (by simp [stkSkipL]); rw [hhs] at this; simpa using this
  obtain ⟨z, hzd⟩ : ∃ z, z = step3 (bb (I.b 3)) zc := ⟨_, rfl⟩
  have gz : Steps3 P x4 z := gzc.trans (by rw [hzd]; exact go1 _ _ pzc sk_at)
  have pz : z.s.pc = b + 30 := by simp [hzd, bb, step3, step2, step, pzc]
  have zs : z.s = { zc.s with pc := zc.s.pc + 3 } := by rw [hzd]; simp [bb, step3, step2, step]
  have r1z : (z.s.r 1).toNat = lcnt cb ct v := by rw [zs]; exact r1z0
  have mz : z.s.m = x4.s.m := by rw [zs]; exact mzc
  have hz : z.h = x4.h := by rw [hzd]; simp [bb, step3, step2, step, hzc]
  have spz : z.sp = x4.sp := by rw [hzd]; simp [bb, step3, step2, step, spzc]
  have kz : z.s.stk = x4.s.stk := by rw [zs]; exact kzc
  have hTl : ∀ k z', hTail[k]? = some z' → P[b + 26 + 1 + 3 + k]? = some z' := fun k z' hk => by
    have := hPt k z' (by simpa using hk); rw [hhs] at this
    simpa [Nat.add_assoc, stkSkipL] using this
  have t0 : P[b + 30]? = some (bb (I.mov 9 0)) := by simpa using hTl 0 _ (by simp [hTail])
  have t1 : P[b + 31]? = some (bb (I.mov 0 1)) := by simpa using hTl 1 _ (by simp [hTail])
  have t2 : P[b + 32]? = some (I3.spMov 29) := by simpa using hTl 2 _ (by simp [hTail])
  have t3 : P[b + 33]? = some (I3.base I2.leave) := by simpa using hTl 3 _ (by simp [hTail])
  have t4 : P[b + 34]? = some (I3.base I2.ret) := by simpa using hTl 4 _ (by simp [hTail])
  obtain ⟨z1, hz1⟩ : ∃ y, y = step3 (bb (I.mov 9 0)) z := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ y, y = step3 (bb (I.mov 0 1)) z1 := ⟨_, rfl⟩
  obtain ⟨z3, hz3⟩ : ∃ y, y = step3 (I3.spMov 29) z2 := ⟨_, rfl⟩
  obtain ⟨z4, hz4⟩ : ∃ y, y = step3 (I3.base I2.leave) z3 := ⟨_, rfl⟩
  obtain ⟨z5, hz5⟩ : ∃ y, y = step3 (I3.base I2.ret) z4 := ⟨_, rfl⟩
  have pz1 : z1.s.pc = b + 31 := by simp [hz1, bb, step3, step2, step, pz]
  have pz2 : z2.s.pc = b + 32 := by simp [hz2, bb, step3, step2, step, pz1]
  have pz3 : z3.s.pc = b + 33 := by simp [hz3, step3, pz2]
  have kz' : z.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by rw [kz, k4]
  have kz2 : z2.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hz2, hz1, bb, step3, step2, step, kz']
  have kz3 : z3.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hz3, hz2, hz1, bb, step3, step2, step, kz']
  have pz4 : z4.s.pc = b + 34 := by simp [hz4, step3, step2, kz3, pz3]
  have lz4 : z4.s.lr = x.s.lr := by simp [hz4, step3, step2, kz3]
  have s0 : Steps3 P z z1 := by rw [hz1]; exact go1 _ _ pz t0
  have s1 : Steps3 P z1 z2 := by rw [hz2]; exact go1 _ _ pz1 t1
  have s2 : Steps3 P z2 z3 := by rw [hz3]; exact go1 _ _ pz2 t2
  have s3 : Steps3 P z3 z4 := by rw [hz4]; exact go1 _ _ pz3 t3
  have s4 : Steps3 P z4 z5 := by rw [hz5]; exact go1 _ _ pz4 t4
  have r1' : z2.s.r 0 = z.s.r 1 := by simp [hz2, hz1, bb, step3, step2, step, St.set]
  have m4 : z4.s.m = x.s.m := by simp [hz4, step3, step2, kz3]
  refine ⟨z5, g4.trans (gz.trans (s0.trans (s1.trans (s2.trans (s3.trans s4))))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hz5, step3, step2, lz4]
  · have : z4.s.r 0 = z.s.r 1 := by
      have e3 : z3.s.r 0 = z.s.r 1 := by simp [hz3, step3, r1']
      simp [hz4, step3, step2, kz3, e3]
    simp only [hz5, step3, step2, this]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, r1z]
    omega
  · simp [hz5, step3, step2, hz4, hz3, kz2]
  · simp [hz5, step3, step2, hz4, kz3]
  · simp [hz5, step3, step2, m4]






theorem lCodeK_size (c k sh : Nat) (t : Int) : (lCodeK c k sh t).size = 35 := by
  simp [lCodeK, lHeadK, lL1, lMid0, blkK, tl4, stkPreL, stkSkipL, hTail]

def lP0K (c k sh : Nat) (cb ct : List Int) : Array I3 := lCodeK c k sh 9 ++ fnFrame gPre (lBA sh cb ct)

theorem lFinalK (sh : Nat) (cb ct : List Int) (c k n : Nat) (hc : c ≤ 2 ^ 20) (hk : k ≤ 2 ^ 15) (hcc : c = cb.length + ct.length) (hct : ct.length = k) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hn : n < 2 ^ 20) :
    ∃ z : HSt, Steps3 (lP0K c k sh cb ct) (hx0 n) z ∧ z.s.pc = 0 ∧ z.s.r 0 = BitVec.ofNat 64 (lcnt cb ct n) ∧ z.sp = z.s.r 29 := by
  have hs : (lCodeK c k sh 9).size = 35 := lCodeK_size c k sh 9
  have hsp : (hx0 n).sp.toNat = 2 ^ 40 := by
    simp [hx0, BitVec.toNat_ofNat]
  have hw : (2:Nat) ^ sh ≤ 8 := by rcases hsh with rfl | rfl | rfl <;> decide
  have hnk0 : n * k ≤ 2 ^ 20 * 2 ^ 15 := Nat.mul_le_mul (by omega) hk
  have hnk : n * k + c ≤ 2 ^ 20 * 2 ^ 15 + 2 ^ 20 := by omega
  have hbig : (n * k + c) * 2 ^ sh ≤ (2 ^ 20 * 2 ^ 15 + 2 ^ 20) * 8 := Nat.mul_le_mul hnk hw
  have hcst : (2 ^ 20 * 2 ^ 15 + 2 ^ 20) * 8 + 15 + 8 < 2 ^ 40 := by decide
  have h64 : (2:Nat) ^ 40 < 2 ^ 64 := by decide
  have hb := stkBytes_le (BitVec.ofNat 64 (n * k + c)) sh (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  obtain ⟨z, g, p, r, s, -⟩ := lCallerK_ok sh cb ct c k 35 n hc hk hcc hct hsh hn 9 (lP0K c k sh cb ct) 0 (hx0 n)
    (fun i z hi => by
      have hl : i < 35 := by obtain ⟨h, _⟩ := Array.getElem?_eq_some_iff.mp hi; exact hs ▸ h
      simp only [lP0K, Nat.zero_add]; rw [Array.getElem?_append_left (by omega)]; exact hi)
    (by simp)
    (fun i z hi => by
      simp only [lP0K]; rw [Array.getElem?_append_right (by omega), hs]; simpa using hi)
    rfl (by simp [hx0])
    (by
      rw [hsp]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
      omega)
    (by rw [hsp]; decide)
  exact ⟨z, g, by simpa [hx0] using p, r, s⟩


#print axioms lPrefixK_ok
#print axioms lCallerK_ok
#print axioms lFinalK


/-! ### 実 asm の並び(`g`・`h`・`main` の順)全体の合流

`lProgFinal`: 実 asm の関数の並び(`g` → `h` → `_.main`)を `lProg` として並べ、`main` から走らせると `x0 = |cb| + n·|ct|` で戻り元へ戻る。
`bl` の距離は並びの実測(`h → g` は `-(|g| + 26)`、`main → h` は `-37`)。`test_sirzbuild_lean.py` の `lprogL*` 行が、実 asm 全体が `lProg` と一致することを見る。 -/

/-- 実 asm の並び(`g`・`h`・`main` の順)の `main`: `stp; mov x29,sp` ・ `mov x0,#n` ・ `bl h`(`h` は 37 命令前)・ `ldp` ・ `ret` -/
def lMainC (n : Nat) : Array I3 := #[I3.base I2.enter, bb (I.movi 0 (n:Int)), I3.base (I2.bl (-37)), I3.base I2.leave, I3.base I2.ret]

/-- プログラム全体: `g`(`lFr`)・`h`(`lCodeK`、`bl g` は `g` へ `|g| + 26` 戻る)・`main` -/
def lProg (c k sh : Nat) (cb ct : List Int) (n : Nat) : Array I3 :=
  lFr sh cb ct ++ (lCodeK c k sh (-(((lFr sh cb ct).size : Int) + 26)) ++ lMainC n)

theorem lProgFinal (sh : Nat) (cb ct : List Int) (c k n : Nat) (hc : c ≤ 2 ^ 20) (hk : k ≤ 2 ^ 15)
    (hcc : c = cb.length + ct.length) (hct : ct.length = k) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hn : n < 2 ^ 20)
    (y : HSt) (hpc : y.s.pc = (lFr sh cb ct).size + 35) (hsp : y.sp = BitVec.ofNat 64 (2 ^ 40)) :
    ∃ z : HSt, Steps3 (lProg c k sh cb ct n) y z ∧ z.s.pc = y.s.lr ∧ z.s.r 0 = BitVec.ofNat 64 (lcnt cb ct n) := by
  have hs : (lCodeK c k sh (-(((lFr sh cb ct).size : Int) + 26))).size = 35 := lCodeK_size c k sh _
  have hm5 : (lMainC n).size = 5 := rfl
  have hPm : ∀ j z, (lMainC n)[j]? = some z → (lProg c k sh cb ct n)[(lFr sh cb ct).size + 35 + j]? = some z := fun j z h => by
    simp only [lProg]
    rw [Array.getElem?_append_right (by omega)]
    rw [show (lFr sh cb ct).size + 35 + j - (lFr sh cb ct).size = 35 + j by omega]
    rw [Array.getElem?_append_right (by omega), hs]
    simpa using h
  have hPc : ∀ i z, (lCodeK c k sh (-(((lFr sh cb ct).size : Int) + 26)))[i]? = some z → (lProg c k sh cb ct n)[(lFr sh cb ct).size + i]? = some z := fun i z h => by
    simp only [lProg]
    rw [Array.getElem?_append_right (by omega)]
    rw [show (lFr sh cb ct).size + i - (lFr sh cb ct).size = i by omega]
    have hl : i < 35 := by obtain ⟨h', _⟩ := Array.getElem?_eq_some_iff.mp h; exact hs ▸ h'
    rw [Array.getElem?_append_left (by omega)]; exact h
  have hPg : ∀ i z, (fnFrame gPre (lBA sh cb ct))[i]? = some z → (lProg c k sh cb ct n)[0 + i]? = some z := fun i z h => by
    simp only [lProg, Nat.zero_add]
    rw [Array.getElem?_append_left (by obtain ⟨h', _⟩ := Array.getElem?_eq_some_iff.mp h; exact h')]
    exact h
  have e0 := hPm 0 (I3.base I2.enter) (by simp [lMainC])
  have e1 := hPm 1 (bb (I.movi 0 (n:Int))) (by simp [lMainC])
  have e2 := hPm 2 (I3.base (I2.bl (-37))) (by simp [lMainC])
  have e3 := hPm 3 (I3.base I2.leave) (by simp [lMainC])
  have e4 := hPm 4 (I3.base I2.ret) (by simp [lMainC])
  obtain ⟨y1, hy1⟩ : ∃ w, w = step3 (I3.base I2.enter) y := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ w, w = step3 (bb (I.movi 0 (n:Int))) y1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ w, w = step3 (I3.base (I2.bl (-37))) y2 := ⟨_, rfl⟩
  have p1 : y1.s.pc = (lFr sh cb ct).size + 36 := by simp [hy1, step3, step2, hpc]
  have p2 : y2.s.pc = (lFr sh cb ct).size + 37 := by simp [hy2, bb, step3, step2, step, p1]
  have px : x.s.pc = (lFr sh cb ct).size := by simp [hx, step3, step2, p2]; omega
  have g1 : Steps3 (lProg c k sh cb ct n) y y1 := by rw [hy1]; exact go1 _ _ hpc (by simpa using e0)
  have g2 : Steps3 (lProg c k sh cb ct n) y1 y2 := by rw [hy2]; exact go1 _ _ p1 (by simpa [Nat.add_assoc] using e1)
  have g3 : Steps3 (lProg c k sh cb ct n) y2 x := by rw [hx]; exact go1 _ _ p2 (by simpa [Nat.add_assoc] using e2)
  have xr0 : x.s.r 0 = BitVec.ofNat 64 n := by simp [hx, hy2, bb, step3, step2, step, St.set]
  have xsp : x.sp = y.sp := by simp [hx, hy2, hy1, bb, step3, step2, step]
  have xlr : x.s.lr = (lFr sh cb ct).size + 38 := by simp [hx, step3, step2, p2]
  have xstk : x.s.stk = (y.s.m, y.s.lr) :: y.s.stk := by simp [hx, hy2, hy1, bb, step3, step2, step]
  have xm : x.s.m = fun _ => 0 := by simp [hx, hy2, hy1, bb, step3, step2, step]
  -- 上界の算術(`lFinalK` と同じ)
  have hw : (2:Nat) ^ sh ≤ 8 := by rcases hsh with rfl | rfl | rfl <;> decide
  have hnk0 : n * k ≤ 2 ^ 20 * 2 ^ 15 := Nat.mul_le_mul (by omega) hk
  have hnk : n * k + c ≤ 2 ^ 20 * 2 ^ 15 + 2 ^ 20 := by omega
  have hbig : (n * k + c) * 2 ^ sh ≤ (2 ^ 20 * 2 ^ 15 + 2 ^ 20) * 8 := Nat.mul_le_mul hnk hw
  have hcst : (2 ^ 20 * 2 ^ 15 + 2 ^ 20) * 8 + 15 + 8 < 2 ^ 40 := by decide
  have h64 : (2:Nat) ^ 40 < 2 ^ 64 := by decide
  have hsp40 : x.sp.toNat = 2 ^ 40 := by rw [xsp, hsp]; simp [BitVec.toNat_ofNat]
  have hb := stkBytes_le (BitVec.ofNat 64 (n * k + c)) sh (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  obtain ⟨z, gz, pz, rz, spz, stz, mz⟩ := lCallerK_ok sh cb ct c k 0 n hc hk hcc hct hsh hn (-(((lFr sh cb ct).size : Int) + 26))
    (lProg c k sh cb ct n) (lFr sh cb ct).size x
    hPc (by show (((((lFr sh cb ct).size + 26 : Nat) : Int)) + -(((lFr sh cb ct).size : Int) + 26)).toNat = 0; omega) hPg px xr0
    (by
      rw [hsp40]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
      omega)
    (by rw [hsp40]; decide)
  have q3 : z.s.pc = (lFr sh cb ct).size + 38 := by rw [pz, xlr]
  have h3 := hPm 3 (I3.base I2.leave) (by simp [lMainC])
  obtain ⟨z1, hz1⟩ : ∃ w, w = step3 (I3.base I2.leave) z := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ w, w = step3 (I3.base I2.ret) z1 := ⟨_, rfl⟩
  have stz' : z.s.stk = (y.s.m, y.s.lr) :: y.s.stk := by rw [stz, xstk]
  have r1 : z1.s.pc = (lFr sh cb ct).size + 39 := by simp [hz1, step3, step2, stz', q3]
  have l1 : z1.s.lr = y.s.lr := by simp [hz1, step3, step2, stz']
  have k1 : z1.s.r = z.s.r := by simp [hz1, step3, step2, stz']
  have s1 : Steps3 (lProg c k sh cb ct n) z z1 := by rw [hz1]; exact go1 _ _ q3 (by simpa [Nat.add_assoc] using e3)
  have s2 : Steps3 (lProg c k sh cb ct n) z1 z2 := by rw [hz2]; exact go1 _ _ r1 (by simpa [Nat.add_assoc] using e4)
  refine ⟨z2, g1.trans (g2.trans (g3.trans (gz.trans (s1.trans s2)))), ?_, ?_⟩
  · simp [hz2, step3, step2, l1]
  · simp [hz2, step3, step2, k1, rz]


#print axioms lProgFinal


/-- `|ct| = 1` の形の `main`(`h` は 33 命令前)・ `ldp` ・ `ret` -/
def lMainC1 (n : Nat) : Array I3 := #[I3.base I2.enter, bb (I.movi 0 (n:Int)), I3.base (I2.bl (-33)), I3.base I2.leave, I3.base I2.ret]

/-- プログラム全体: `g`(`lFr`)・`h`(`lCodeK`、`bl g` は `g` へ `|g| + 22` 戻る)・`main` -/
def lProg1 (c sh : Nat) (cb ct : List Int) (n : Nat) : Array I3 :=
  lFr sh cb ct ++ (lCode c sh (-(((lFr sh cb ct).size : Int) + 22)) ++ lMainC1 n)

theorem lProgFinal1 (sh : Nat) (cb ct : List Int) (c n : Nat) (hc : c ≤ 2 ^ 20)
    (hcc : c = cb.length + 1) (hct : ct.length = 1) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3) (hn : n < 2 ^ 20)
    (y : HSt) (hpc : y.s.pc = (lFr sh cb ct).size + 31) (hsp : y.sp = BitVec.ofNat 64 (2 ^ 40)) :
    ∃ z : HSt, Steps3 (lProg1 c sh cb ct n) y z ∧ z.s.pc = y.s.lr ∧ z.s.r 0 = BitVec.ofNat 64 (lcnt cb ct n) := by
  have hs : (lCode c sh (-(((lFr sh cb ct).size : Int) + 22))).size = 31 := lCode_size c sh _
  have hm5 : (lMainC1 n).size = 5 := rfl
  have hPm : ∀ j z, (lMainC1 n)[j]? = some z → (lProg1 c sh cb ct n)[(lFr sh cb ct).size + 31 + j]? = some z := fun j z h => by
    simp only [lProg1]
    rw [Array.getElem?_append_right (by omega)]
    rw [show (lFr sh cb ct).size + 31 + j - (lFr sh cb ct).size = 31 + j by omega]
    rw [Array.getElem?_append_right (by omega), hs]
    simpa using h
  have hPc : ∀ i z, (lCode c sh (-(((lFr sh cb ct).size : Int) + 22)))[i]? = some z → (lProg1 c sh cb ct n)[(lFr sh cb ct).size + i]? = some z := fun i z h => by
    simp only [lProg1]
    rw [Array.getElem?_append_right (by omega)]
    rw [show (lFr sh cb ct).size + i - (lFr sh cb ct).size = i by omega]
    have hl : i < 31 := by obtain ⟨h', _⟩ := Array.getElem?_eq_some_iff.mp h; exact hs ▸ h'
    rw [Array.getElem?_append_left (by omega)]; exact h
  have hPg : ∀ i z, (fnFrame gPre (lBA sh cb ct))[i]? = some z → (lProg1 c sh cb ct n)[0 + i]? = some z := fun i z h => by
    simp only [lProg1, Nat.zero_add]
    rw [Array.getElem?_append_left (by obtain ⟨h', _⟩ := Array.getElem?_eq_some_iff.mp h; exact h')]
    exact h
  have e0 := hPm 0 (I3.base I2.enter) (by simp [lMainC1])
  have e1 := hPm 1 (bb (I.movi 0 (n:Int))) (by simp [lMainC1])
  have e2 := hPm 2 (I3.base (I2.bl (-33))) (by simp [lMainC1])
  have e3 := hPm 3 (I3.base I2.leave) (by simp [lMainC1])
  have e4 := hPm 4 (I3.base I2.ret) (by simp [lMainC1])
  obtain ⟨y1, hy1⟩ : ∃ w, w = step3 (I3.base I2.enter) y := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ w, w = step3 (bb (I.movi 0 (n:Int))) y1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ w, w = step3 (I3.base (I2.bl (-33))) y2 := ⟨_, rfl⟩
  have p1 : y1.s.pc = (lFr sh cb ct).size + 32 := by simp [hy1, step3, step2, hpc]
  have p2 : y2.s.pc = (lFr sh cb ct).size + 33 := by simp [hy2, bb, step3, step2, step, p1]
  have px : x.s.pc = (lFr sh cb ct).size := by simp [hx, step3, step2, p2]; omega
  have g1 : Steps3 (lProg1 c sh cb ct n) y y1 := by rw [hy1]; exact go1 _ _ hpc (by simpa using e0)
  have g2 : Steps3 (lProg1 c sh cb ct n) y1 y2 := by rw [hy2]; exact go1 _ _ p1 (by simpa [Nat.add_assoc] using e1)
  have g3 : Steps3 (lProg1 c sh cb ct n) y2 x := by rw [hx]; exact go1 _ _ p2 (by simpa [Nat.add_assoc] using e2)
  have xr0 : x.s.r 0 = BitVec.ofNat 64 n := by simp [hx, hy2, bb, step3, step2, step, St.set]
  have xsp : x.sp = y.sp := by simp [hx, hy2, hy1, bb, step3, step2, step]
  have xlr : x.s.lr = (lFr sh cb ct).size + 34 := by simp [hx, step3, step2, p2]
  have xstk : x.s.stk = (y.s.m, y.s.lr) :: y.s.stk := by simp [hx, hy2, hy1, bb, step3, step2, step]
  have xm : x.s.m = fun _ => 0 := by simp [hx, hy2, hy1, bb, step3, step2, step]
  -- 上界の算術(`lFinalK` と同じ)
  have hw : (2:Nat) ^ sh ≤ 8 := by rcases hsh with rfl | rfl | rfl <;> decide
  have hnk : n + c ≤ 2 ^ 20 + 2 ^ 20 := by omega
  have hbig : (n + c) * 2 ^ sh ≤ (2 ^ 20 + 2 ^ 20) * 8 := Nat.mul_le_mul hnk hw
  have hcst : (2 ^ 20 + 2 ^ 20) * 8 + 15 + 8 < 2 ^ 40 := by decide
  have h64 : (2:Nat) ^ 40 < 2 ^ 64 := by decide
  have hsp40 : x.sp.toNat = 2 ^ 40 := by rw [xsp, hsp]; simp [BitVec.toNat_ofNat]
  have hb := stkBytes_le (BitVec.ofNat 64 (n + c)) sh (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega)
  obtain ⟨z, gz, pz, rz, spz, stz, mz⟩ := lCaller_ok sh cb ct c 0 n hc hcc hct hsh hn (-(((lFr sh cb ct).size : Int) + 22))
    (lProg1 c sh cb ct n) (lFr sh cb ct).size x
    hPc (by show (((((lFr sh cb ct).size + 22 : Nat) : Int)) + -(((lFr sh cb ct).size : Int) + 22)).toNat = 0; omega) hPg px xr0
    (by
      rw [hsp40]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
      omega)
    (by rw [hsp40]; decide)
  have q3 : z.s.pc = (lFr sh cb ct).size + 34 := by rw [pz, xlr]
  have h3 := hPm 3 (I3.base I2.leave) (by simp [lMainC1])
  obtain ⟨z1, hz1⟩ : ∃ w, w = step3 (I3.base I2.leave) z := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ w, w = step3 (I3.base I2.ret) z1 := ⟨_, rfl⟩
  have stz' : z.s.stk = (y.s.m, y.s.lr) :: y.s.stk := by rw [stz, xstk]
  have r1 : z1.s.pc = (lFr sh cb ct).size + 35 := by simp [hz1, step3, step2, stz', q3]
  have l1 : z1.s.lr = y.s.lr := by simp [hz1, step3, step2, stz']
  have k1 : z1.s.r = z.s.r := by simp [hz1, step3, step2, stz']
  have s1 : Steps3 (lProg1 c sh cb ct n) z z1 := by rw [hz1]; exact go1 _ _ q3 (by simpa [Nat.add_assoc] using e3)
  have s2 : Steps3 (lProg1 c sh cb ct n) z1 z2 := by rw [hz2]; exact go1 _ _ r1 (by simpa [Nat.add_assoc] using e4)
  refine ⟨z2, g1.trans (g2.trans (g3.trans (gz.trans (s1.trans s2)))), ?_, ?_⟩
  · simp [hz2, step3, step2, l1]
  · simp [hz2, step3, step2, k1, rz]



#print axioms lProgFinal1


/-! ### 全域化: 負の入力と、上界の検査が失敗して `!_` を返す道

`h` の入力 `n` は 64 ビットの言葉。負なら `cmp x9,#0; b.ge` を通らず `mov x9,#0`(深さ 0 = 底の枝だけ)。
上界 `n·k + c` が `2^64` を越える(積の `umulh`・和の `b.cs`)か `2^40` 以上なら `.L16`(`x0 = x1 = 0` = `!_`)へ飛ぶ。 -/

/-- `lHB` の入力 `n` を一般の `V`(`V.toInt < 1`)にしたもの。底の枝だけが走る -/
def lHBV (sh : Nat) (cb ct : List Int) (g : Nat) (V : W) : Prop :=
  ∀ (P : Array I3), EnvOn (lEnvW sh cb ct g) P (g + 1 + gPre.size) (g + 1 + gPre.size + (lBA sh cb ct).size) →
    (∀ k z, (lBA sh cb ct)[k]? = some z → P[g + 1 + gPre.size + k]? = some z) →
    ∀ x2 : HSt, x2.s.pc = g + 1 + gPre.size → (lPr sh cb ct 0 (x2.s.m gSd).toNat ∧ x2.s.m gN = V) →
      (∀ k v', (fun _ => (none : Option (BitVec 8))) k = some v' → x2.hb k = v') →
      lcnt cb ct 0 ≤ (x2.s.m gSl).toNat → (lob sh (substV cb V.toInt) ct 0).length = lcnt cb ct 0 * 2 ^ sh →
      ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + gPre.size + (lBA sh cb ct).size ∧ (y.s.r 1).toNat = lcnt cb ct 0 ∧
        (∀ j, j < lcnt cb ct 0 * 2 ^ sh → (lob sh (substV cb V.toInt) ct 0)[j]? = some (y.hb ((x2.s.m gSd).toNat + j))) ∧
        (∀ k, (∀ j, j < lcnt cb ct 0 * 2 ^ sh → k ≠ (x2.s.m gSd).toNat + j) → ¬ (fun _ => False) k → y.hb k = x2.hb k) ∧
        y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk

theorem lHBV_of (sh : Nat) (cb ct : List Int) (g : Nat) (hsh : sh < 64) (V : W) (hV : V.toInt < 1) : lHBV sh cb ct g V := by
  intro P hE hP x2 hpc hg hsr hle hob
  obtain ⟨y, gy, py, r1, ob1, fr1, h1, sp1, k1⟩ := lBodyBase sh cb ct g hsh V hV P hP x2 hpc hg hle
  exact ⟨y, gy, py, r1, ob1, fun k hk _ => fr1 k hk, h1, sp1, k1⟩

theorem lgN_call_ok (sh : Nat) (cb ct : List Int) (g : Nat) (V : W) (hsh : sh < 64) (hB : lHBV sh cb ct g V)
    (t : Int) (P : Array I3) (pcb : Nat)
    (hG : ∀ k z, (fnFrame gPre (lBA sh cb ct))[k]? = some z → P[g + k]? = some z)
    (hbl : P[pcb]? = some (I3.base (I2.bl t))) (hg : (Int.ofNat pcb + t).toNat = g)
    (x : HSt) (hpc : x.s.pc = pcb) (hr0 : x.s.r 0 = V)
    (hPr : lPr sh cb ct 0 (x.s.r 8).toNat)
    (hlim : (lcnt cb ct 0) ≤ (x.s.r 15).toNat) :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = pcb + 1 ∧ (z.s.r 1).toNat = (lcnt cb ct 0) ∧ z.s.m = x.s.m ∧
      z.h = x.h ∧ z.sp = x.sp ∧ z.s.stk = x.s.stk := by
  obtain ⟨hE, hG2⟩ := hP_split hG
  obtain ⟨hPre, hG3⟩ := hP_split hG2
  obtain ⟨hBody, hG4⟩ := hP_split hG3
  obtain ⟨x4, hx4⟩ : ∃ v, v = step3 (I3.base (I2.bl t)) x := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ v, v = step3 (I3.base I2.enter) x4 := ⟨_, rfl⟩
  have p4 : x4.s.pc = g := by rw [← hg]; simp [hx4, step3, step2, hpc]
  have p5 : x5.s.pc = g + 1 := by simp [hx5, step3, step2, p4]
  have g4 : Steps3 P x x4 := by rw [hx4]; exact go1 _ _ hpc hbl
  have g45 : Steps3 P x4 x5 := by rw [hx5]; exact go1 _ _ p4 (at_pc (hE 0 _ (by simp)) (by omega))
  have f4 : x4.s.m = x.s.m ∧ x4.h = x.h ∧ x4.hb = x.hb ∧ x4.sp = x.sp ∧ x4.s.stk = x.s.stk ∧ x4.s.r 8 = x.s.r 8 ∧
      x4.s.r 15 = x.s.r 15 ∧ x4.s.r 0 = x.s.r 0 ∧ x4.s.lr = pcb + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx4, step3, step2, hpc]
  have f5 : x5.s.m = (fun _ => 0) ∧ x5.h = x.h ∧ x5.hb = x.hb ∧ x5.sp = x.sp ∧ x5.s.stk = (x.s.m, pcb + 1) :: x.s.stk ∧
      x5.s.r 8 = x.s.r 8 ∧ x5.s.r 15 = x.s.r 15 ∧ x5.s.r 0 = x.s.r 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx5, step3, step2, f4]
  obtain ⟨x6, g56, p6, d6, s6, hb6, h6, sp6, k6, good⟩ :=
    preMem1_ok gN gSd gSl (V) (by decide) (by decide) (by decide) (lPr sh cb ct 0) (lcnt cb ct 0)
      (fun x2 => lPr sh cb ct 0 (x2.s.m gSd).toNat ∧ x2.s.m gN = V)
      (fun x2 hP _ hm => ⟨hP, hm⟩) g P (fun k z hk => at_pc (hPre k z hk) (by simp <;> omega)) x5 p5 f5.1
      (by rw [f5.2.2.2.2.2.2.2]; exact hr0)
      (by rw [f5.2.2.2.2.2.1]; exact hPr) (by rw [f5.2.2.2.2.2.2.1]; exact hlim)
  have hsr' : ∀ k v', (fun _ => (none : Option (BitVec 8))) k = some v' → x6.hb k = v' := fun k v' hv' => by simp at hv'
  have hr' : (lcnt cb ct 0) ≤ (x6.s.m gSl).toNat := by rw [s6, f5.2.2.2.2.2.2.1]; exact hlim
  obtain ⟨y, gy, py, r1, -, -, h7, sp7, k7⟩ := hB P (lEnv_on sh cb ct g P hG)
    (fun k z hk => at_pc (hBody k z hk) (by simp <;> omega)) x6 p6 good hsr' hr' (by rw [lob_len]; simp [lcnt, substV_length])
  obtain ⟨x7, hx7⟩ : ∃ v, v = step3 (I3.base I2.leave) y := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = step3 (I3.base I2.ret) x7 := ⟨_, rfl⟩
  have hk7 : y.s.stk = (x.s.m, pcb + 1) :: x.s.stk := by rw [k7, k6, f5.2.2.2.2.1]
  have p7 : x7.s.pc = g + 1 + gPre.size + (lBA sh cb ct).size + 1 := by simp [hx7, step3, step2, hk7, py]
  have f7 : x7.s.lr = pcb + 1 ∧ x7.s.m = x.s.m ∧ x7.s.stk = x.s.stk ∧ x7.h = y.h ∧ x7.sp = y.sp ∧
      x7.s.r = y.s.r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx7, step3, step2, hk7]
  have gz : Steps3 P y x8 := by
    have a1 : Steps3 P y x7 := by rw [hx7]; exact go1 _ _ py (at_pc (hG4 0 _ (by simp)) (by simp <;> omega))
    have a2 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (at_pc (hG4 1 _ (by simp)) (by simp <;> omega))
    exact a1.trans a2
  refine ⟨x8, g4.trans (g45.trans (g56.trans (gy.trans gz))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx8, step3, step2, f7.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2, r1]
  · simp [hx8, step3, step2, f7.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.1, h7, h6, f5.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.1, sp7, sp6, f5.2.2.2.1]
  · simp [hx8, step3, step2, f7.2.2.1]



/-- 上界の検査(`adds; b.cs; lsr; cbnz`)が失敗側へ飛ぶ: 和が `2^64` を越える、または `2^40` 以上 -/
theorem lTailK_fail (c w : Nat) (hc : c ≤ 2 ^ 20) (hw : w < 2 ^ 64) (hf : 2 ^ 40 ≤ w + c) (P : Array I3) (b : Nat) (y : HSt)
    (hP : ∀ k z, tl4[k]? = some z → P[b + k]? = some z)
    (hpc : y.s.pc = b) (hr9 : y.s.r 9 = BitVec.ofNat 64 w) (hr11 : y.s.r 11 = BitVec.ofInt 64 (c:Int)) :
    ∃ yf : HSt, Steps3 P y yf ∧ yf.s.pc = b + 12 ∧ (∀ j, j ≠ 9 → j ≠ 11 → yf.s.r j = y.s.r j) ∧ yf.sp = y.sp ∧ yf.h = y.h ∧
      yf.hb = y.hb ∧ yf.s.stk = y.s.stk ∧ yf.s.lr = y.s.lr ∧ yf.s.m = y.s.m := by
  have q4 := hP 0 (I3.addsC 11 11 9) (by simp [tl4])
  have q5 := hP 1 (I3.bhs 11) (by simp [tl4])
  have q6 := hP 2 (I3.lsrI 9 11 40) (by simp [tl4])
  have q7 := hP 3 (I3.cbnzF 9 9) (by simp [tl4])
  obtain ⟨x8, hx8⟩ : ∃ y', y' = step3 (I3.addsC 11 11 9) y := ⟨_, rfl⟩
  obtain ⟨x9, hx9⟩ : ∃ y', y' = step3 (I3.bhs 11) x8 := ⟨_, rfl⟩
  have hc64 : c < 2 ^ 64 := by omega
  have p8 : x8.s.pc = b + 1 := by rw [hx8]; simp [step3, hpc]
  have g8 : Steps3 P y x8 := by rw [hx8]; exact go1 _ _ hpc (by simpa using q4)
  have hcn : (BitVec.ofInt 64 (c:Int) : W).toNat = c := by
    have : BitVec.ofInt 64 (c:Int) = BitVec.ofNat 64 c := by simp
    rw [this, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc64
  have hwn : (BitVec.ofNat 64 w : W).toNat = w := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  have f8 : x8.s.r 9 = y.s.r 9 ∧ x8.sp = y.sp ∧ x8.h = y.h ∧ x8.hb = y.hb ∧ x8.s.stk = y.s.stk ∧ x8.s.lr = y.s.lr ∧ x8.s.m = y.s.m ∧
      (∀ j, j ≠ 11 → x8.s.r j = y.s.r j) := by
    rw [hx8]; simp [step3, St.set]; intro j hj; simp [hj]
  have r8_11 : x8.s.r 11 = BitVec.ofNat 64 (w + c) := by
    rw [hx8]; simp [step3, St.set, hr11, hr9]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_comm]
    simp [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hc64]
  by_cases hov : 2 ^ 64 ≤ w + c
  · have c8 : x8.c = true := by
      rw [hx8]; simp only [step3]; rw [hr11, hr9, hcn, hwn]; simp; omega
    have p9 : x9.s.pc = b + 12 := by rw [hx9]; simp [step3, c8, p8]
    have g9 : Steps3 P x8 x9 := by rw [hx9]; exact go1 _ _ p8 (by simpa using q5)
    refine ⟨x9, g8.trans g9, p9, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j h9 h11; rw [hx9]; simp [step3, c8]; rw [f8.2.2.2.2.2.2.2 j h11]
    · rw [hx9]; simp [step3, c8, f8.2.1]
    · rw [hx9]; simp [step3, c8, f8.2.2.1]
    · rw [hx9]; simp [step3, c8, f8.2.2.2.1]
    · rw [hx9]; simp [step3, c8, f8.2.2.2.2.1]
    · rw [hx9]; simp [step3, c8, f8.2.2.2.2.2.1]
    · rw [hx9]; simp [step3, c8, f8.2.2.2.2.2.2.1]
  · have c8 : x8.c = false := by
      rw [hx8]; simp only [step3]; rw [hr11, hr9, hcn, hwn]; simp; omega
    have p9 : x9.s.pc = b + 2 := by rw [hx9]; simp [step3, c8, p8]
    have g9 : Steps3 P x8 x9 := by rw [hx9]; exact go1 _ _ p8 (by simpa using q5)
    have f9 : x9.s = { x8.s with pc := x8.s.pc + 1 } ∧ x9.h = x8.h ∧ x9.hb = x8.hb ∧ x9.sp = x8.sp ∧ x9.c = x8.c := by
      rw [hx9]; simp [step3, c8]
    obtain ⟨x10, hx10⟩ : ∃ y', y' = step3 (I3.lsrI 9 11 40) x9 := ⟨_, rfl⟩
    obtain ⟨x11, hx11⟩ : ∃ y', y' = step3 (I3.cbnzF 9 9) x10 := ⟨_, rfl⟩
    have sh40 : (BitVec.ofNat 64 (w + c) >>> 40 : W) ≠ 0 := by
      intro h
      have h2 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      simp at h2
      omega
    have p10 : x10.s.pc = b + 3 := by rw [hx10]; simp [step3, f9.1, p8]
    have g10 : Steps3 P x9 x10 := by rw [hx10]; exact go1 _ _ p9 (by simpa using q6)
    have r10_9 : x10.s.r 9 ≠ 0 := by
      rw [hx10]; simp [step3, St.set, f9.1, r8_11]; exact sh40
    have r10_9' : ¬ (x10.s.r 9 = 0#64) := r10_9
    have p11 : x11.s.pc = b + 12 := by rw [hx11]; simp [step3, r10_9', p10]
    have g11 : Steps3 P x10 x11 := by rw [hx11]; exact go1 _ _ p10 (by simpa using q7)
    have f10 : (∀ j, j ≠ 9 → x10.s.r j = x9.s.r j) ∧ x10.h = x9.h ∧ x10.hb = x9.hb ∧ x10.sp = x9.sp ∧ x10.s.stk = x9.s.stk ∧ x10.s.lr = x9.s.lr ∧ x10.s.m = x9.s.m := by
      rw [hx10]; simp [step3, St.set]; intro j hj; simp [hj]
    have f11 : x11.s.r = x10.s.r ∧ x11.h = x10.h ∧ x11.hb = x10.hb ∧ x11.sp = x10.sp ∧ x11.s.stk = x10.s.stk ∧ x11.s.lr = x10.s.lr ∧ x11.s.m = x10.s.m := by
      rw [hx11]; simp [step3, r10_9']
    refine ⟨x11, g8.trans (g9.trans (g10.trans g11)), p11, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j h9 h11; rw [f11.1, f10.1 j h9, f9.1]; simp only []; exact f8.2.2.2.2.2.2.2 j h11
    · rw [f11.2.2.2.1, f10.2.2.2.1, f9.2.2.2.1, f8.2.1]
    · rw [f11.2.1, f10.2.1, f9.2.1, f8.2.2.1]
    · rw [f11.2.2.1, f10.2.2.1, f9.2.2.1, f8.2.2.2.1]
    · rw [f11.2.2.2.2.1, f10.2.2.2.2.1, f9.1]; exact f8.2.2.2.2.1
    · rw [f11.2.2.2.2.2.1, f10.2.2.2.2.2.1, f9.1]; exact f8.2.2.2.2.2.1
    · rw [f11.2.2.2.2.2.2, f10.2.2.2.2.2.2, f9.1]; exact f8.2.2.2.2.2.2.1


/-- 入力の言葉 `V` の下限を 0 で切った値(`cmp x9,#0; b.ge; mov x9,#0` の結果) -/
def wOf (V : W) : Nat := if V.toInt < 0 then 0 else V.toNat

theorem lHeadPre_ok (c : Nat) (hc : c ≤ 2 ^ 20) (V : W) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ k z, (lL1 c ++ lMid0)[k]? = some z → P[b + k]? = some z) (hpc : x.s.pc = b) (hr0 : x.s.r 0 = V) :
    ∃ xd : HSt, Steps3 P x xd ∧ xd.s.pc = b + 12 ∧ xd.s.r 9 = BitVec.ofNat 64 (wOf V) ∧ xd.s.r 11 = BitVec.ofInt 64 (c:Int) ∧
      xd.s.r 0 = V ∧ xd.s.r 29 = x.s.r 29 ∧ xd.sp = x.sp ∧ xd.h = x.h ∧ xd.hb = x.hb ∧ xd.s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧
      xd.s.lr = x.s.lr := by
  obtain ⟨hP1, hP3⟩ := hPL_split hP
  have hl1 : (lL1 c).length = 8 := by simp [lL1]
  obtain ⟨g1, p1⟩ := seq_ok P (lL1 c) b x hP1 (lL1_lin c) hpc
  rw [hl1] at p1
  have f1 : (runB (lL1 c) x).s.r 0 = V ∧ (runB (lL1 c) x).s.r 9 = V ∧ (runB (lL1 c) x).s.r 11 = BitVec.ofInt 64 (c:Int) ∧
      (runB (lL1 c) x).h = x.h ∧ (runB (lL1 c) x).hb = x.hb ∧ (runB (lL1 c) x).sp = x.sp ∧ (runB (lL1 c) x).s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧
      (runB (lL1 c) x).s.r 29 = x.s.r 29 ∧ (runB (lL1 c) x).s.lr = x.s.lr := by
    simp [runB, lL1, bb, step3, step2, step, St.set, hr0, hN, hA]
  obtain ⟨hr0', hr9', hr11', hh1, hb1, hs1, hk1, hr29', hlr1⟩ := f1
  obtain ⟨y0, hy0⟩ : ∃ y, y = runB (lL1 c) x := ⟨_, rfl⟩
  rw [← hy0] at g1 p1 hr0' hr9' hr11' hh1 hb1 hs1 hk1 hr29' hlr1
  have at_ : ∀ k (i : I3), lMid0[k]? = some i → P[b + 8 + k]? = some i := fun k i hk => by
    have := hP3 k i hk; rw [hl1] at this; exact this
  have q0 := at_ 0 (bb (I.cmpI 9 0)) (by simp [lMid0])
  have q1 := at_ 1 (bb (I.bc Cond.ge 2)) (by simp [lMid0])
  have q2 := at_ 2 (bb (I.movi 9 0)) (by simp [lMid0])
  have q3 := at_ 3 (bb (I.mov 16 9)) (by simp [lMid0])
  obtain ⟨x5, hx5⟩ : ∃ y, y = step3 (bb (I.cmpI 9 0)) y0 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ y, y = step3 (bb (I.bc Cond.ge 2)) x5 := ⟨_, rfl⟩
  have e5 : x5.s = ({ y0.s with pc := y0.s.pc + 1 } : St).flagsSub (y0.s.r 9) (immW 0) := by rw [hx5]; rfl
  have p5 : x5.s.pc = b + 9 := by rw [hx5]; simp [bb, step3, step2, step, p1]
  have f5 : x5.s.r = y0.s.r ∧ x5.h = y0.h ∧ x5.hb = y0.hb ∧ x5.sp = y0.sp ∧ x5.s.stk = y0.s.stk ∧ x5.s.lr = y0.s.lr := by
    rw [hx5]; simp [bb, step3, step2, step, St.flagsSub]
  have g5 : Steps3 P y0 x5 := by rw [hx5]; exact go1 _ _ (by omega) (by simpa using q0)
  have h0 : (immW 0).toInt = 0 := by simp [immW]
  have hge : Cond.ge.holds x5.s = decide (0 ≤ V.toInt) := by rw [e5, hold_ge, hr9', h0]
  have g6 : Steps3 P x5 x6 := by rw [hx6]; exact go1 _ _ p5 (by simpa [Nat.add_assoc] using q1)
  have f6 : x6.s.r = x5.s.r ∧ x6.h = x5.h ∧ x6.hb = x5.hb ∧ x6.sp = x5.sp ∧ x6.s.stk = x5.s.stk ∧ x6.s.lr = x5.s.lr := by
    rw [hx6]; simp only [bb, step3, step2, step]; split <;> simp
  have hVtn : BitVec.ofNat 64 V.toNat = V := by simp [BitVec.ofNat_toNat]
  by_cases hneg : V.toInt < 0
  · -- 負: `b.ge` を通らず `mov x9,#0`
    have hnh : Cond.ge.holds x5.s = false := by rw [hge]; simp; omega
    have p6 : x6.s.pc = b + 10 := by rw [hx6]; simp [bb, step3, step2, step, p5, hnh]
    obtain ⟨x7, hx7⟩ : ∃ y, y = step3 (bb (I.movi 9 0)) x6 := ⟨_, rfl⟩
    obtain ⟨x8, hx8⟩ : ∃ y, y = step3 (bb (I.mov 16 9)) x7 := ⟨_, rfl⟩
    have p7 : x7.s.pc = b + 11 := by rw [hx7]; simp [bb, step3, step2, step, p6]
    have p8 : x8.s.pc = b + 12 := by rw [hx8]; simp [bb, step3, step2, step, p7]
    have g7 : Steps3 P x6 x7 := by rw [hx7]; exact go1 _ _ p6 (by simpa [Nat.add_assoc] using q2)
    have g8 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (by simpa [Nat.add_assoc] using q3)
    have f7 : x7.s.r 9 = 0 ∧ x7.h = x6.h ∧ x7.hb = x6.hb ∧ x7.sp = x6.sp ∧ x7.s.stk = x6.s.stk ∧ x7.s.lr = x6.s.lr ∧ (∀ j, j ≠ 9 → x7.s.r j = x6.s.r j) := by
      rw [hx7]; simp [bb, step3, step2, step, St.set]; intro j hj; simp [hj]
    have f8 : x8.s.r 9 = x7.s.r 9 ∧ x8.h = x7.h ∧ x8.hb = x7.hb ∧ x8.sp = x7.sp ∧ x8.s.stk = x7.s.stk ∧ x8.s.lr = x7.s.lr ∧ (∀ j, j ≠ 16 → x8.s.r j = x7.s.r j) := by
      rw [hx8]; simp [bb, step3, step2, step, St.set]; intro j hj; simp [hj]
    have hw : wOf V = 0 := by simp [wOf, hneg]
    refine ⟨x8, g1.trans (g5.trans (g6.trans (g7.trans g8))), p8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f8.1, f7.1, hw]; simp
    · rw [f8.2.2.2.2.2.2 11 (by decide), f7.2.2.2.2.2.2 11 (by decide), f6.1, f5.1, hr11']
    · rw [f8.2.2.2.2.2.2 0 (by decide), f7.2.2.2.2.2.2 0 (by decide), f6.1, f5.1, hr0']
    · rw [f8.2.2.2.2.2.2 29 (by decide), f7.2.2.2.2.2.2 29 (by decide), f6.1, f5.1, hr29']
    · rw [f8.2.2.2.1, f7.2.2.2.1, f6.2.2.2.1, f5.2.2.2.1, hs1]
    · rw [f8.2.1, f7.2.1, f6.2.1, f5.2.1, hh1]
    · rw [f8.2.2.1, f7.2.2.1, f6.2.2.1, f5.2.2.1, hb1]
    · rw [f8.2.2.2.2.1, f7.2.2.2.2.1, f6.2.2.2.2.1, f5.2.2.2.2.1, hk1]
    · rw [f8.2.2.2.2.2.1, f7.2.2.2.2.2.1, f6.2.2.2.2.2, f5.2.2.2.2.2, hlr1]
  · -- 非負: `b.ge` を通って `mov x9,#0` を飛ばす
    have hnh : Cond.ge.holds x5.s = true := by rw [hge]; simp; omega
    have p6 : x6.s.pc = b + 11 := by rw [hx6]; simp [bb, step3, step2, step, p5, hnh]
    obtain ⟨x8, hx8⟩ : ∃ y, y = step3 (bb (I.mov 16 9)) x6 := ⟨_, rfl⟩
    have p8 : x8.s.pc = b + 12 := by rw [hx8]; simp [bb, step3, step2, step, p6]
    have g8 : Steps3 P x6 x8 := by rw [hx8]; exact go1 _ _ p6 (by simpa [Nat.add_assoc] using q3)
    have f8 : x8.s.r 9 = x6.s.r 9 ∧ x8.h = x6.h ∧ x8.hb = x6.hb ∧ x8.sp = x6.sp ∧ x8.s.stk = x6.s.stk ∧ x8.s.lr = x6.s.lr ∧ (∀ j, j ≠ 16 → x8.s.r j = x6.s.r j) := by
      rw [hx8]; simp [bb, step3, step2, step, St.set]; intro j hj; simp [hj]
    have hw : wOf V = V.toNat := by simp [wOf, hneg]
    refine ⟨x8, g1.trans (g5.trans (g6.trans g8)), p8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f8.1, f6.1, f5.1, hr9', hw, hVtn]
    · rw [f8.2.2.2.2.2.2 11 (by decide), f6.1, f5.1, hr11']
    · rw [f8.2.2.2.2.2.2 0 (by decide), f6.1, f5.1, hr0']
    · rw [f8.2.2.2.2.2.2 29 (by decide), f6.1, f5.1, hr29']
    · rw [f8.2.2.2.1, f6.2.2.2.1, f5.2.2.2.1, hs1]
    · rw [f8.2.1, f6.2.1, f5.2.1, hh1]
    · rw [f8.2.2.1, f6.2.2.1, f5.2.2.1, hb1]
    · rw [f8.2.2.2.2.1, f6.2.2.2.2.1, f5.2.2.2.2.1, hk1]
    · rw [f8.2.2.2.2.2.1, f6.2.2.2.2.2, f5.2.2.2.2.2, hlr1]


#print axioms lgN_call_ok
#print axioms lTailK_fail
#print axioms lHeadPre_ok

/-! ## 一般の積の枠での前置部(全域性の足場) -/

theorem hPL_join {P : Array I3} {b : Nat} {A B : List I3}
    (ha : ∀ k z, A[k]? = some z → P[b + k]? = some z) (hb : ∀ k z, B[k]? = some z → P[b + A.length + k]? = some z) :
    ∀ k z, (A ++ B)[k]? = some z → P[b + k]? = some z := by
  intro k z hk
  rcases Nat.lt_or_ge k A.length with h | h
  · rw [List.getElem?_append_left h] at hk; exact ha k z hk
  · rw [List.getElem?_append_right h] at hk
    have := hb (k - A.length) z hk
    rwa [show b + A.length + (k - A.length) = b + k by omega] at this

/-- 積の枠(`blkK k` か、`k = 1` の空)の契約: 通る側(`r9 ← r9 * k`)と、積が `2^64` を越えて失敗側(`.L16`)へ飛ぶ側 -/
structure BlkSpec (blk : List I3) (k : Nat) : Prop where
  ok : ∀ (P : Array I3) (b : Nat) (y : HSt), (∀ i z, blk[i]? = some z → P[b + i]? = some z) → y.s.pc = b →
    (y.s.r 9).toNat * k < 2 ^ 64 →
    ∃ yd : HSt, Steps3 P y yd ∧ yd.s.pc = b + blk.length ∧ yd.s.r 9 = BitVec.ofNat 64 ((y.s.r 9).toNat * k) ∧
      (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 12 → yd.s.r j = y.s.r j) ∧ yd.s.m = y.s.m ∧ yd.sp = y.sp ∧ yd.h = y.h ∧ yd.hb = y.hb ∧
      yd.s.lr = y.s.lr ∧ yd.s.stk = y.s.stk
  fail : ∀ (P : Array I3) (b : Nat) (y : HSt), (∀ i z, blk[i]? = some z → P[b + i]? = some z) → y.s.pc = b →
    2 ^ 64 ≤ (y.s.r 9).toNat * k →
    ∃ yf : HSt, Steps3 P y yf ∧ yf.s.pc = b + blk.length + 12 ∧
      (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 12 → yf.s.r j = y.s.r j) ∧ yf.s.m = y.s.m ∧ yf.sp = y.sp ∧ yf.h = y.h ∧ yf.hb = y.hb ∧
      yf.s.lr = y.s.lr ∧ yf.s.stk = y.s.stk

theorem blkNil_spec : BlkSpec [] 1 where
  ok := fun P b y _ hpc hlt => ⟨y, Steps3.refl _, by simp [hpc], by simp [BitVec.ofNat_toNat], fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  fail := fun P b y _ hpc hge => by
    exfalso
    have := (y.s.r 9).isLt
    omega

theorem blkK_spec (k : Nat) (hk : k ≤ 2 ^ 20) : BlkSpec (blkK k) k where
  ok := fun P b y hP hpc h1 => by
    obtain ⟨g, p, r9, rj, m, sp, h, hb, lr, stk⟩ := kblk_steps k hk P b y h1 hP hpc
    exact ⟨_, g, by simpa [blkK] using p, r9, rj, m, sp, h, hb, lr, stk⟩
  fail := fun P b y hP hpc hge => by
    have hko : (BitVec.ofInt 64 (k:Int) : W).toNat = k := ofIntc k hk
    have hkm : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
    have q0 := hP 0 (bb (I.movi 10 (k:Int))) (by simp [blkK])
    have q1 := hP 1 (I3.umulh 12 9 10) (by simp [blkK])
    have q2 := hP 2 (I3.cbnzF 12 14) (by simp [blkK])
    obtain ⟨y1, hy1⟩ : ∃ w, w = step3 (bb (I.movi 10 (k:Int))) y := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ w, w = step3 (I3.umulh 12 9 10) y1 := ⟨_, rfl⟩
    obtain ⟨y3, hy3⟩ : ∃ w, w = step3 (I3.cbnzF 12 14) y2 := ⟨_, rfl⟩
    have p1 : y1.s.pc = b + 1 := by rw [hy1]; simp [bb, step3, step2, step, hpc]
    have p2 : y2.s.pc = b + 2 := by rw [hy2]; simp [step3, p1]
    have g1 : Steps3 P y y1 := by rw [hy1]; exact go1 _ _ hpc (by simpa using q0)
    have g2 : Steps3 P y1 y2 := by rw [hy2]; exact go1 _ _ p1 (by simpa using q1)
    have r1_9 : y1.s.r 9 = y.s.r 9 := by rw [hy1]; simp [bb, step3, step2, step, St.set]
    have r1_10 : y1.s.r 10 = BitVec.ofInt 64 (k:Int) := by rw [hy1]; simp [bb, step3, step2, step, St.set]
    have hne : y2.s.r 12 ≠ 0 := by
      rw [hy2]; simp only [step3, St.set]
      rw [r1_9, r1_10]
      simp only [if_true, ne_eq]
      intro h
      have h2 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, hko] at h2
      have hlt : (y.s.r 9).toNat * k / 2 ^ 64 % 2 ^ 64 = (y.s.r 9).toNat * k / 2 ^ 64 := by
        apply Nat.mod_eq_of_lt
        have h1 := (y.s.r 9).isLt
        have : (y.s.r 9).toNat * k < 2 ^ 64 * 2 ^ 64 := by
          have hkl : k < 2 ^ 64 := by omega
          exact Nat.mul_lt_mul'' h1 hkl
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr this
      simp at h2
      rw [hlt] at h2
      have : 2 ^ 64 ≤ (y.s.r 9).toNat * k := hge
      have := Nat.div_pos this (by decide)
      omega
    have hne' : ¬ (y2.s.r 12 = 0#64) := hne
    have p3 : y3.s.pc = b + 16 := by rw [hy3]; simp [step3, hne', p2]
    have g3 : Steps3 P y2 y3 := by rw [hy3]; exact go1 _ _ p2 (by simpa using q2)
    refine ⟨y3, g1.trans (g2.trans g3), by simpa [blkK] using p3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j h9 h10 h12
      rw [hy3]; simp [step3, hne']
      rw [hy2]; simp [step3, St.set, h12]
      rw [hy1]; simp [bb, step3, step2, step, St.set, h10]
    · rw [hy3]; simp [step3, hne']; rw [hy2]; simp [step3, St.set]; rw [hy1]; simp [bb, step3, step2, step, St.set]
    · rw [hy3]; simp [step3, hne']; rw [hy2]; simp [step3, St.set]; rw [hy1]; simp [bb, step3, step2, step, St.set]
    · rw [hy3]; simp [step3, hne']; rw [hy2]; simp [step3, St.set]; rw [hy1]; simp [bb, step3, step2, step, St.set]
    · rw [hy3]; simp [step3, hne']; rw [hy2]; simp [step3, St.set]; rw [hy1]; simp [bb, step3, step2, step, St.set]
    · rw [hy3]; simp [step3, hne']; rw [hy2]; simp [step3, St.set]; rw [hy1]; simp [bb, step3, step2, step, St.set]
    · rw [hy3]; simp [step3, hne']; rw [hy2]; simp [step3, St.set]; rw [hy1]; simp [bb, step3, step2, step, St.set]


def lHeadG (c : Nat) (blk : List I3) (sh : Nat) : List I3 := lL1 c ++ (lMid0 ++ (blk ++ (tl4 ++ stkPreL sh)))

def lCodeG (c : Nat) (blk : List I3) (sh : Nat) (t : Int) : Array I3 :=
  (lHeadG c blk sh).toArray ++ (#[I3.base (I2.bl t)] ++ (stkSkipL.toArray ++ hTail.toArray))

theorem lHeadG_len (c : Nat) (blk : List I3) (sh : Nat) : (lHeadG c blk sh).length = 22 + blk.length := by
  simp [lHeadG, lL1, lMid0, tl4, stkPreL]; omega

/-- 前置部(通る側): `x0 = V` から、上界 `wOf V * k + c < 2^40` なら置き場を取り `x8`・`x15` を置いて `bl` の位置へ -/
theorem lPrefixG_ok (c : Nat) (blk : List I3) (k sh : Nat) (spec : BlkSpec blk k) (hc : c ≤ 2 ^ 20) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (V : W) (hB : wOf V * k + c < 2 ^ 40) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ i z, (lHeadG c blk sh)[i]? = some z → P[b + i]? = some z) (hpc : x.s.pc = b) (hr0 : x.s.r 0 = V) :
    ∃ x4 : HSt, Steps3 P x x4 ∧ x4.s.pc = b + 22 + blk.length ∧ x4.s.r 0 = V ∧
      x4.s.r 8 = x.sp - stkBytes sh (BitVec.ofNat 64 (wOf V * k + c)) ∧ x4.s.r 15 = BitVec.ofNat 64 (wOf V * k + c) ∧
      x4.sp = x.sp - stkBytes sh (BitVec.ofNat 64 (wOf V * k + c)) ∧ x4.hb = x.hb ∧ x4.h = x.h ∧
      x4.s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧ x4.s.r 29 = x.s.r 29 := by
  obtain ⟨hP1, hP2⟩ := hPL_split hP
  obtain ⟨hP3, hP4⟩ := hPL_split hP2
  obtain ⟨hP5, hP6⟩ := hPL_split hP4
  have hl1 : (lL1 c).length = 8 := by simp [lL1]
  have hm : lMid0.length = 4 := rfl
  have hw : wOf V * k < 2 ^ 40 := by omega
  obtain ⟨xd, g1, p1, r9, r11, r0, r29, sp, h, hb, stk, lr⟩ := lHeadPre_ok c hc V P b x
    (hPL_join hP1 hP3) hpc hr0
  have hwlt : wOf V < 2 ^ 64 := by
    have := V.isLt
    unfold wOf; split <;> omega
  have hmod : wOf V % 2 ^ 64 = wOf V := Nat.mod_eq_of_lt hwlt
  have hr9 : xd.s.r 9 = BitVec.ofNat 64 (wOf V) := r9
  have hxt : (xd.s.r 9).toNat = wOf V := by rw [hr9, BitVec.toNat_ofNat, hmod]
  have hwl : (xd.s.r 9).toNat * k < 2 ^ 64 := by
    rw [hxt]
    have : (2:Nat) ^ 40 < 2 ^ 64 := by decide
    omega
  obtain ⟨yd, g2, p2, q9, qj, qm, qsp, qh, qhb, qlr, qstk⟩ := spec.ok P (b + 12) xd
    (fun i z hi => by
      have := hP5 i z hi
      rwa [show b + (lL1 c).length + lMid0.length + i = b + 12 + i by rw [hl1, hm]] at this) (by simpa using p1) hwl
  rw [hxt] at q9
  have hy11 : yd.s.r 11 = BitVec.ofInt 64 (c:Int) := by rw [qj 11 (by omega) (by omega) (by omega)]; exact r11
  obtain ⟨x4, g3, p3, a0, a8, a15, asp, ahb, ah, astk, a29⟩ := lTailK_ok c sh (wOf V * k) hc hsh hB P (b + 12 + blk.length) yd
    (fun i z hi => by
      have := hP6 i z hi
      rwa [show b + (lL1 c).length + lMid0.length + blk.length + i = b + 12 + blk.length + i by rw [hl1, hm]] at this)
    (by simpa using p2) q9 hy11
  refine ⟨x4, g1.trans (g2.trans g3), by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a0, qj 0 (by omega) (by omega) (by omega)]; exact r0
  · rw [a8, qsp, sp]
  · exact a15
  · rw [asp, qsp, sp]
  · rw [ahb, qhb, hb]
  · rw [ah, qh, h]
  · rw [astk, qstk, stk]
  · rw [a29, qj 29 (by omega) (by omega) (by omega)]; exact r29


/-- 前置部(失敗側): 上界 `wOf V * k + c ≥ 2^40` なら `.L16` の位置(`b + 24 + blk.length`)へ。置き場は取らない -/
theorem lPrefixG_fail (c : Nat) (blk : List I3) (k sh : Nat) (spec : BlkSpec blk k) (hc : c ≤ 2 ^ 20)
    (V : W) (hB : 2 ^ 40 ≤ wOf V * k + c) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ i z, (lHeadG c blk sh)[i]? = some z → P[b + i]? = some z) (hpc : x.s.pc = b) (hr0 : x.s.r 0 = V) :
    ∃ xf : HSt, Steps3 P x xf ∧ xf.s.pc = b + 24 + blk.length ∧ xf.sp = x.sp ∧ xf.h = x.h ∧ xf.hb = x.hb ∧
      xf.s.stk = (x.s.m, x.s.lr) :: x.s.stk ∧ xf.s.r 29 = x.s.r 29 := by
  obtain ⟨hP1, hP2⟩ := hPL_split hP
  obtain ⟨hP3, hP4⟩ := hPL_split hP2
  obtain ⟨hP5, hP6⟩ := hPL_split hP4
  have hl1 : (lL1 c).length = 8 := by simp [lL1]
  have hm : lMid0.length = 4 := rfl
  have hwlt : wOf V < 2 ^ 64 := by
    have := V.isLt
    unfold wOf; split <;> omega
  have hmod : wOf V % 2 ^ 64 = wOf V := Nat.mod_eq_of_lt hwlt
  obtain ⟨xd, g1, p1, r9, r11, r0, r29, sp, h, hb, stk, lr⟩ := lHeadPre_ok c hc V P b x
    (hPL_join hP1 hP3) hpc hr0
  have hr9 : xd.s.r 9 = BitVec.ofNat 64 (wOf V) := r9
  have hxt : (xd.s.r 9).toNat = wOf V := by rw [hr9, BitVec.toNat_ofNat, hmod]
  have hblk : ∀ i z, blk[i]? = some z → P[b + 12 + i]? = some z := fun i z hi => by
    have := hP5 i z hi
    rwa [show b + (lL1 c).length + lMid0.length + i = b + 12 + i by rw [hl1, hm]] at this
  have hP6' : ∀ i z, tl4[i]? = some z → P[b + 12 + blk.length + i]? = some z := fun i z hi => by
    have := hP6 i z (by rw [List.getElem?_append_left (by simp [tl4] at hi ⊢; exact (List.getElem?_eq_some_iff.mp hi).1)]; exact hi)
    rwa [show b + (lL1 c).length + lMid0.length + blk.length + i = b + 12 + blk.length + i by rw [hl1, hm]] at this
  rcases Nat.lt_or_ge ((xd.s.r 9).toNat * k) (2 ^ 64) with hl | hg
  · obtain ⟨yd, g2, p2, q9, qj, qm, qsp, qh, qhb, qlr, qstk⟩ := spec.ok P (b + 12) xd hblk (by simpa using p1) hl
    rw [hxt] at q9 hl
    have hy11 : yd.s.r 11 = BitVec.ofInt 64 (c:Int) := by rw [qj 11 (by omega) (by omega) (by omega)]; exact r11
    obtain ⟨yf, g3, p3, fj, fsp, fh, fhb, fstk, flr, fm⟩ := lTailK_fail c (wOf V * k) hc hl (by omega) P (b + 12 + blk.length) yd hP6'
      (by simpa using p2) q9 hy11
    refine ⟨yf, g1.trans (g2.trans g3), by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fsp, qsp, sp]
    · rw [fh, qh, h]
    · rw [fhb, qhb, hb]
    · rw [fstk, qstk, stk]
    · rw [fj 29 (by omega) (by omega), qj 29 (by omega) (by omega) (by omega)]; exact r29
  · obtain ⟨yf, g2, p2, fj, fm, fsp, fh, fhb, flr, fstk⟩ := spec.fail P (b + 12) xd hblk (by simpa using p1) hg
    refine ⟨yf, g1.trans g2, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fsp, sp]
    · rw [fh, h]
    · rw [fhb, hb]
    · rw [fstk, stk]
    · rw [fj 29 (by omega) (by omega) (by omega)]; exact r29


#print axioms blkK_spec
#print axioms lPrefixG_ok
#print axioms lPrefixG_fail

theorem lHTail_run (P : Array I3) (b : Nat) (z : HSt) (m0 : _) (lr0 : _) (s0 : _)
    (hP : ∀ i w, hTail[i]? = some w → P[b + i]? = some w) (hpc : z.s.pc = b)
    (hstk : z.s.stk = (m0, lr0) :: s0) :
    ∃ z5 : HSt, Steps3 P z z5 ∧ z5.s.pc = lr0 ∧ z5.s.r 0 = z.s.r 1 ∧ z5.sp = z5.s.r 29 ∧ z5.s.stk = s0 ∧ z5.s.m = m0 := by
  have t0 : P[b]? = some (bb (I.mov 9 0)) := by simpa using hP 0 _ (by simp [hTail])
  have t1 : P[b + 1]? = some (bb (I.mov 0 1)) := by simpa using hP 1 _ (by simp [hTail])
  have t2 : P[b + 2]? = some (I3.spMov 29) := by simpa using hP 2 _ (by simp [hTail])
  have t3 : P[b + 3]? = some (I3.base I2.leave) := by simpa using hP 3 _ (by simp [hTail])
  have t4 : P[b + 4]? = some (I3.base I2.ret) := by simpa using hP 4 _ (by simp [hTail])
  obtain ⟨z1, hz1⟩ : ∃ y, y = step3 (bb (I.mov 9 0)) z := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ y, y = step3 (bb (I.mov 0 1)) z1 := ⟨_, rfl⟩
  obtain ⟨z3, hz3⟩ : ∃ y, y = step3 (I3.spMov 29) z2 := ⟨_, rfl⟩
  obtain ⟨z4, hz4⟩ : ∃ y, y = step3 (I3.base I2.leave) z3 := ⟨_, rfl⟩
  obtain ⟨z5, hz5⟩ : ∃ y, y = step3 (I3.base I2.ret) z4 := ⟨_, rfl⟩
  have pz1 : z1.s.pc = b + 1 := by simp [hz1, bb, step3, step2, step, hpc]
  have pz2 : z2.s.pc = b + 2 := by simp [hz2, bb, step3, step2, step, pz1]
  have pz3 : z3.s.pc = b + 3 := by simp [hz3, step3, pz2]
  have kz2 : z2.s.stk = (m0, lr0) :: s0 := by simp [hz2, hz1, bb, step3, step2, step, hstk]
  have kz3 : z3.s.stk = (m0, lr0) :: s0 := by simp [hz3, hz2, hz1, bb, step3, step2, step, hstk]
  have pz4 : z4.s.pc = b + 4 := by simp [hz4, step3, step2, kz3, pz3]
  have lz4 : z4.s.lr = lr0 := by simp [hz4, step3, step2, kz3]
  have s0' : Steps3 P z z1 := by rw [hz1]; exact go1 _ _ hpc t0
  have s1 : Steps3 P z1 z2 := by rw [hz2]; exact go1 _ _ pz1 t1
  have s2 : Steps3 P z2 z3 := by rw [hz3]; exact go1 _ _ pz2 t2
  have s3 : Steps3 P z3 z4 := by rw [hz4]; exact go1 _ _ pz3 t3
  have s4 : Steps3 P z4 z5 := by rw [hz5]; exact go1 _ _ pz4 t4
  have r1' : z2.s.r 0 = z.s.r 1 := by simp [hz2, hz1, bb, step3, step2, step, St.set]
  have m4 : z4.s.m = m0 := by simp [hz4, step3, step2, kz3]
  refine ⟨z5, s0'.trans (s1.trans (s2.trans (s3.trans s4))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hz5, step3, step2, lz4]
  · have : z4.s.r 0 = z.s.r 1 := by
      have e3 : z3.s.r 0 = z.s.r 1 := by simp [hz3, step3, r1']
      simp [hz4, step3, step2, kz3, e3]
    simp only [hz5, step3, step2, this]
  · simp [hz5, step3, step2, hz4, hz3, kz2]
  · simp [hz5, step3, step2, hz4, kz3]
  · simp [hz5, step3, step2, m4]

theorem lgW_call_ok (sh : Nat) (cb ct : List Int) (g : Nat) (V : W) (hsh : sh < 64) (hV : wOf V + 1 < 2 ^ 62)
    (t : Int) (P : Array I3) (pcb : Nat)
    (hG : ∀ k z, (fnFrame gPre (lBA sh cb ct))[k]? = some z → P[g + k]? = some z)
    (hbl : P[pcb]? = some (I3.base (I2.bl t))) (hg : (Int.ofNat pcb + t).toNat = g)
    (x : HSt) (hpc : x.s.pc = pcb) (hr0 : x.s.r 0 = V)
    (hPr : lPr sh cb ct (wOf V) (x.s.r 8).toNat)
    (hlim : (lcnt cb ct (wOf V)) ≤ (x.s.r 15).toNat) :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = pcb + 1 ∧ (z.s.r 1).toNat = (lcnt cb ct (wOf V)) ∧ z.s.m = x.s.m ∧
      z.h = x.h ∧ z.sp = x.sp ∧ z.s.stk = x.s.stk := by
  by_cases hneg : V.toInt < 1
  · have hc := BitVec.toInt_eq_toNat_cond V
    have hw : wOf V = 0 := by unfold wOf; split <;> split at hc <;> omega
    rw [hw] at hPr hlim ⊢
    exact lgN_call_ok sh cb ct g V hsh (lHBV_of sh cb ct g hsh V hneg) t P pcb hG hbl hg x hpc hr0 hPr hlim
  · have hc := BitVec.toInt_eq_toNat_cond V
    have hw : wOf V = V.toNat := by unfold wOf; split <;> split at hc <;> omega
    rw [hw] at hPr hlim hV ⊢
    exact lg_call_ok sh cb ct g V.toNat hsh hV ((lK_all sh cb ct g hsh V.toNat hV).1) t P pcb hG hbl hg x hpc
      (by rw [hr0]; simp) hPr hlim

theorem lCallerG_total (sh : Nat) (cb ct : List Int) (c k g : Nat) (blk : List I3) (spec : BlkSpec blk k)
    (hc : c ≤ 2 ^ 20) (hk1 : 1 ≤ k) (hcc : c = cb.length + ct.length) (hct : ct.length = k) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (V : W) (t : Int) (P : Array I3) (b : Nat) (x : HSt)
    (hP : ∀ i z, (lCodeG c blk sh t)[i]? = some z → P[b + i]? = some z)
    (ht : (Int.ofNat (b + 22 + blk.length) + t).toNat = g)
    (hG : ∀ i z, (fnFrame gPre (lBA sh cb ct))[i]? = some z → P[g + i]? = some z)
    (hpc : x.s.pc = b) (hr0 : x.s.r 0 = V)
    (hroom : wOf V * k + c < 2 ^ 40 → (stkBytes sh (BitVec.ofNat 64 (wOf V * k + c))).toNat + 2 ^ sh ≤ x.sp.toNat)
    (hsp : x.sp.toNat ≤ 2 ^ 60) :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = x.s.lr ∧
      z.s.r 0 = (if wOf V * k + c < 2 ^ 40 then BitVec.ofNat 64 (lcnt cb ct (wOf V)) else 0#64) ∧ z.sp = z.s.r 29 ∧
      z.s.stk = x.s.stk ∧ z.s.m = x.s.m := by
  obtain ⟨hPh, hPr⟩ := hP_split hP
  obtain ⟨hPb, hPst⟩ := hP_split hPr
  obtain ⟨hPs, hPt⟩ := hP_split hPst
  have hhs : (lHeadG c blk sh).toArray.size = 22 + blk.length := by simp [lHeadG_len c blk sh]
  have hPh' : ∀ i z, (lHeadG c blk sh)[i]? = some z → P[b + i]? = some z := fun i z hi => hPh i z (by simpa using hi)
  have sk : ∀ i z, stkSkipL[i]? = some z → P[b + 22 + blk.length + 1 + i]? = some z := fun i z hi => by
    have := hPs i z (by simpa using hi); rw [hhs] at this
    simpa [Nat.add_assoc] using this
  have hTl : ∀ i z, hTail[i]? = some z → P[b + 22 + blk.length + 1 + 3 + i]? = some z := fun i z hi => by
    have := hPt i z (by simpa using hi); rw [hhs] at this
    simpa [Nat.add_assoc, stkSkipL] using this
  by_cases hB : wOf V * k + c < 2 ^ 40
  · simp only [hB, ite_true]
    have hbl : P[b + 22 + blk.length]? = some (I3.base (I2.bl t)) := by
      have := hPb 0 (I3.base (I2.bl t)) (by simp); rw [hhs] at this; simpa [Nat.add_assoc] using this
    obtain ⟨x4, g4, p4, r04, r84, r154, sp4, hb4, h4, k4, r294⟩ := lPrefixG_ok c blk k sh spec hc hsh V hB P b x hPh' hpc hr0
    have hroom' := hroom hB
    have hbyt0 : (stkBytes sh (BitVec.ofNat 64 (wOf V * k + c))).toNat < 2 ^ 64 := (stkBytes sh (BitVec.ofNat 64 (wOf V * k + c))).isLt
    have hd : (x.sp - stkBytes sh (BitVec.ofNat 64 (wOf V * k + c))).toNat = x.sp.toNat - (stkBytes sh (BitVec.ofNat 64 (wOf V * k + c))).toNat := by
      exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (Nat.le_add_right _ _) hroom'))
    have hlc : lcnt cb ct (wOf V) + ct.length = wOf V * k + c := by rw [lcnt_eq, hct]; omega
    have hlt : lcnt cb ct (wOf V) < 2 ^ 40 := by omega
    have hw8 : 2 ^ sh ≤ 8 := by rcases hsh with rfl | rfl | rfl <;> decide
    have hm8 : lcnt cb ct (wOf V) * 2 ^ sh ≤ 2 ^ 40 * 8 := Nat.mul_le_mul (by omega) hw8
    have h60 : (2:Nat) ^ 60 + 2 ^ 40 * 8 < 2 ^ 64 := by decide
    have hPr4 : lPr sh cb ct (wOf V) (x4.s.r 8).toNat := by
      rw [r84, hd]
      unfold lPr
      omega
    obtain ⟨zc, gzc, pzc, r1z0, mzc, hzc, spzc, kzc⟩ := lgW_call_ok sh cb ct g V (by rcases hsh with rfl | rfl | rfl <;> decide)
      (by have := Nat.mul_le_mul_left (wOf V) hk1; omega) t P (b + 22 + blk.length) hG hbl ht x4 p4 r04 hPr4
      (by rw [r154]; simp [BitVec.toNat_ofNat]; omega)
    have sk_at : P[b + 22 + blk.length + 1]? = some (bb (I.b 3)) := by simpa using sk 0 _ (by simp [stkSkipL])
    obtain ⟨z, hzd⟩ : ∃ z, z = step3 (bb (I.b 3)) zc := ⟨_, rfl⟩
    have gz : Steps3 P x4 z := gzc.trans (by rw [hzd]; exact go1 _ _ pzc sk_at)
    have pz : z.s.pc = b + 22 + blk.length + 4 := by simp [hzd, bb, step3, step2, step, pzc]; try omega
    have zs : z.s = { zc.s with pc := zc.s.pc + 3 } := by rw [hzd]; simp [bb, step3, step2, step]
    have r1z : (z.s.r 1).toNat = lcnt cb ct (wOf V) := by rw [zs]; exact r1z0
    have mz : z.s.m = x4.s.m := by rw [zs]; exact mzc
    have kz : z.s.stk = x4.s.stk := by rw [zs]; exact kzc
    have kz' : z.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by rw [kz, k4]
    obtain ⟨z5, g5, p5, r5, s5, k5, m5⟩ := lHTail_run P (b + 22 + blk.length + 4) z x.s.m x.s.lr x.s.stk
      (fun i w hi => by simpa [Nat.add_assoc] using hTl i w hi) pz kz'
    refine ⟨z5, g4.trans (gz.trans g5), p5, ?_, s5, k5, m5⟩
    rw [r5]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, r1z]
    omega
  · simp only [hB, ite_false]
    have hB' : 2 ^ 40 ≤ wOf V * k + c := by omega
    obtain ⟨xf, g4, p4, sp4, h4, hb4, k4, r294⟩ := lPrefixG_fail c blk k sh spec hc V hB' P b x hPh' hpc hr0
    have m1 : P[b + 22 + blk.length + 1 + 1]? = some (bb (I.movi 0 0)) := by simpa using sk 1 _ (by simp [stkSkipL])
    have m2 : P[b + 22 + blk.length + 1 + 2]? = some (bb (I.movi 1 0)) := by simpa using sk 2 _ (by simp [stkSkipL])
    obtain ⟨y1, hy1⟩ : ∃ y, y = step3 (bb (I.movi 0 0)) xf := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y, y = step3 (bb (I.movi 1 0)) y1 := ⟨_, rfl⟩
    have py1 : y1.s.pc = b + 22 + blk.length + 3 := by simp [hy1, bb, step3, step2, step, p4]; try omega
    have py2 : y2.s.pc = b + 22 + blk.length + 4 := by simp [hy2, bb, step3, step2, step, py1]
    have s1 : Steps3 P xf y1 := by rw [hy1]; exact go1 _ _ (by omega) (by rw [show b + 22 + blk.length + 1 + 1 = b + 24 + blk.length by omega] at m1; exact m1)
    have s2 : Steps3 P y1 y2 := by rw [hy2]; exact go1 _ _ py1 (by rw [show b + 22 + blk.length + 1 + 2 = b + 22 + blk.length + 3 by omega] at m2; exact m2)
    have ky : y2.s.stk = (x.s.m, x.s.lr) :: x.s.stk := by simp [hy2, hy1, bb, step3, step2, step, k4]
    have r1y : y2.s.r 1 = 0#64 := by simp [hy2, bb, step3, step2, step, St.set]
    obtain ⟨z5, g5, p5, r5, s5, k5, m5⟩ := lHTail_run P (b + 22 + blk.length + 4) y2 x.s.m x.s.lr x.s.stk
      (fun i w hi => by simpa [Nat.add_assoc] using hTl i w hi) py2 ky
    exact ⟨z5, g4.trans (s1.trans (s2.trans g5)), p5, by rw [r5, r1y], s5, k5, m5⟩

theorem lCodeG_nil (c sh : Nat) (t : Int) : lCodeG c [] sh t = lCode c sh t := by
  simp [lCodeG, lHeadG, lCode, lHead, hMidG, lMid0, tl4]

theorem lCodeG_blkK (c k sh : Nat) (t : Int) : lCodeG c (blkK k) sh t = lCodeK c k sh t := by
  simp [lCodeG, lHeadG, lCodeK, lHeadK]

#print axioms lCallerG_total
#print axioms lgW_call_ok

/-! ## プログラム全体の全域版 -/

theorem lCodeG_size (c : Nat) (blk : List I3) (sh : Nat) (t : Int) : (lCodeG c blk sh t).size = 31 + blk.length := by
  simp [lCodeG, lHeadG_len, stkSkipL, hTail]; omega

def lMainG (L : Nat) (n : Int) : Array I3 :=
  #[I3.base I2.enter, bb (I.movi 0 n), I3.base (I2.bl (-((L : Int) + 33))), I3.base I2.leave, I3.base I2.ret]

def lProgG (c sh : Nat) (cb ct : List Int) (blk : List I3) (n : Int) : Array I3 :=
  lFr sh cb ct ++ (lCodeG c blk sh (-(((lFr sh cb ct).size : Int) + 22 + blk.length)) ++ lMainG blk.length n)

theorem lProgTotal (sh : Nat) (cb ct : List Int) (c k : Nat) (blk : List I3) (spec : BlkSpec blk k)
    (hc : c ≤ 2 ^ 20) (hk1 : 1 ≤ k) (hcc : c = cb.length + ct.length) (hct : ct.length = k) (hsh : sh = 0 ∨ sh = 2 ∨ sh = 3)
    (n : Int) (y : HSt) (hpc : y.s.pc = (lFr sh cb ct).size + 31 + blk.length)
    (hroom : wOf (BitVec.ofInt 64 n) * k + c < 2 ^ 40 →
      (stkBytes sh (BitVec.ofNat 64 (wOf (BitVec.ofInt 64 n) * k + c))).toNat + 2 ^ sh ≤ (y.sp).toNat)
    (hsp : y.sp.toNat ≤ 2 ^ 60) :
    ∃ z : HSt, Steps3 (lProgG c sh cb ct blk n) y z ∧ z.s.pc = y.s.lr ∧
      z.s.r 0 = (if wOf (BitVec.ofInt 64 n) * k + c < 2 ^ 40 then BitVec.ofNat 64 (lcnt cb ct (wOf (BitVec.ofInt 64 n))) else 0#64) := by
  have hs : (lCodeG c blk sh (-(((lFr sh cb ct).size : Int) + 22 + blk.length))).size = 31 + blk.length := lCodeG_size c blk sh _
  have hm5 : (lMainG blk.length n).size = 5 := rfl
  have hPm : ∀ j z, (lMainG blk.length n)[j]? = some z → (lProgG c sh cb ct blk n)[(lFr sh cb ct).size + (31 + blk.length) + j]? = some z := fun j z h => by
    simp only [lProgG]
    rw [Array.getElem?_append_right (by omega)]
    rw [show (lFr sh cb ct).size + (31 + blk.length) + j - (lFr sh cb ct).size = (31 + blk.length) + j by omega]
    rw [Array.getElem?_append_right (by omega), hs]
    simpa using h
  have hPc : ∀ i z, (lCodeG c blk sh (-(((lFr sh cb ct).size : Int) + 22 + blk.length)))[i]? = some z → (lProgG c sh cb ct blk n)[(lFr sh cb ct).size + i]? = some z := fun i z h => by
    simp only [lProgG]
    rw [Array.getElem?_append_right (by omega)]
    rw [show (lFr sh cb ct).size + i - (lFr sh cb ct).size = i by omega]
    have hl : i < 31 + blk.length := by obtain ⟨h', _⟩ := Array.getElem?_eq_some_iff.mp h; exact hs ▸ h'
    rw [Array.getElem?_append_left (by omega)]; exact h
  have hPg : ∀ i z, (fnFrame gPre (lBA sh cb ct))[i]? = some z → (lProgG c sh cb ct blk n)[0 + i]? = some z := fun i z h => by
    simp only [lProgG, Nat.zero_add]
    rw [Array.getElem?_append_left (by obtain ⟨h', _⟩ := Array.getElem?_eq_some_iff.mp h; exact h')]
    exact h
  have e0 := hPm 0 (I3.base I2.enter) (by simp [lMainG])
  have e1 := hPm 1 (bb (I.movi 0 n)) (by simp [lMainG])
  have e2 := hPm 2 (I3.base (I2.bl (-((blk.length : Int) + 33)))) (by simp [lMainG])
  have e3 := hPm 3 (I3.base I2.leave) (by simp [lMainG])
  have e4 := hPm 4 (I3.base I2.ret) (by simp [lMainG])
  obtain ⟨y1, hy1⟩ : ∃ w, w = step3 (I3.base I2.enter) y := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ w, w = step3 (bb (I.movi 0 n)) y1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ w, w = step3 (I3.base (I2.bl (-((blk.length : Int) + 33)))) y2 := ⟨_, rfl⟩
  have p1 : y1.s.pc = (lFr sh cb ct).size + 32 + blk.length := by simp [hy1, step3, step2, hpc]; omega
  have p2 : y2.s.pc = (lFr sh cb ct).size + 33 + blk.length := by simp [hy2, bb, step3, step2, step, p1]; omega
  have px : x.s.pc = (lFr sh cb ct).size := by simp [hx, step3, step2, p2]; omega
  have g1 : Steps3 (lProgG c sh cb ct blk n) y y1 := by rw [hy1]; exact go1 _ _ hpc (by simpa [Nat.add_assoc] using e0)
  have g2 : Steps3 (lProgG c sh cb ct blk n) y1 y2 := by rw [hy2]; exact go1 _ _ p1 (by rw [show (lFr sh cb ct).size + 32 + blk.length = (lFr sh cb ct).size + (31 + blk.length) + 1 by omega]; exact e1)
  have g3 : Steps3 (lProgG c sh cb ct blk n) y2 x := by rw [hx]; exact go1 _ _ p2 (by rw [show (lFr sh cb ct).size + 33 + blk.length = (lFr sh cb ct).size + (31 + blk.length) + 2 by omega]; exact e2)
  have xr0 : x.s.r 0 = BitVec.ofInt 64 n := by simp [hx, hy2, bb, step3, step2, step, St.set]
  have xsp : x.sp = y.sp := by simp [hx, hy2, hy1, bb, step3, step2, step]
  have xlr : x.s.lr = (lFr sh cb ct).size + 34 + blk.length := by simp [hx, step3, step2, p2]; omega
  have xstk : x.s.stk = (y.s.m, y.s.lr) :: y.s.stk := by simp [hx, hy2, hy1, bb, step3, step2, step]
  obtain ⟨z, gz, pz, rz, spz, stz, mz⟩ := lCallerG_total sh cb ct c k 0 blk spec hc hk1 hcc hct hsh (BitVec.ofInt 64 n)
    (-(((lFr sh cb ct).size : Int) + 22 + blk.length))
    (lProgG c sh cb ct blk n) (lFr sh cb ct).size x
    hPc (by show (((((lFr sh cb ct).size + 22 + blk.length : Nat) : Int)) + -(((lFr sh cb ct).size : Int) + 22 + blk.length)).toNat = 0; omega) hPg px xr0
    (by rw [xsp]; exact hroom) (by rw [xsp]; exact hsp)
  have q3 : z.s.pc = (lFr sh cb ct).size + 34 + blk.length := by rw [pz, xlr]
  obtain ⟨z1, hz1⟩ : ∃ w, w = step3 (I3.base I2.leave) z := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ w, w = step3 (I3.base I2.ret) z1 := ⟨_, rfl⟩
  have stz' : z.s.stk = (y.s.m, y.s.lr) :: y.s.stk := by rw [stz, xstk]
  have r1 : z1.s.pc = (lFr sh cb ct).size + 35 + blk.length := by simp [hz1, step3, step2, stz', q3]; omega
  have l1 : z1.s.lr = y.s.lr := by simp [hz1, step3, step2, stz']
  have k1 : z1.s.r = z.s.r := by simp [hz1, step3, step2, stz']
  have s1 : Steps3 (lProgG c sh cb ct blk n) z z1 := by rw [hz1]; exact go1 _ _ q3 (by rw [show (lFr sh cb ct).size + 34 + blk.length = (lFr sh cb ct).size + (31 + blk.length) + 3 by omega]; exact e3)
  have s2 : Steps3 (lProgG c sh cb ct blk n) z1 z2 := by rw [hz2]; exact go1 _ _ r1 (by rw [show (lFr sh cb ct).size + 35 + blk.length = (lFr sh cb ct).size + (31 + blk.length) + 4 by omega]; exact e4)
  refine ⟨z2, g1.trans (g2.trans (g3.trans (gz.trans (s1.trans s2)))), ?_, ?_⟩
  · simp [hz2, step3, step2, l1]
  · simp [hz2, step3, step2, k1, rz]

theorem lProgG_blkK (c sh : Nat) (cb ct : List Int) (k n : Nat) :
    lProgG c sh cb ct (blkK k) n = lProg c k sh cb ct n := by
  have h4 : (blkK k).length = 4 := rfl
  have e : (-(((lFr sh cb ct).size : Int) + 22 + ((blkK k).length : Int))) = -(((lFr sh cb ct).size : Int) + 26) := by rw [h4]; omega
  simp only [lProgG, lProg, lMainG, lMainC, h4, lCodeG_blkK]
  rw [show (-(((lFr sh cb ct).size : Int) + 22 + ((4:Nat):Int))) = -(((lFr sh cb ct).size : Int) + 26) by omega]
  rfl

#print axioms lProgTotal

/-- 実例: `g : n ? n < 1 : 7 n / (g (n - 1))~ 5`・`h : n ? ||g n||`(底に変数 `n` を含む)。実 asm 全体は `lProg1 3 3 [7, varMark] [5] n`(`test_sirzbuild_lean.py` の `lprogLV`)。
`h n` は長さ `2 + n` のリストの長さ、つまり `2 + n` を返す -/
theorem lProgFinal_7n (n : Nat) (hn : n < 2 ^ 20) (y : HSt)
    (hpc : y.s.pc = (lFr 3 [7, varMark] [5]).size + 31) (hsp : y.sp = BitVec.ofNat 64 (2 ^ 40)) :
    ∃ z : HSt, Steps3 (lProg1 3 3 [7, varMark] [5] n) y z ∧ z.s.pc = y.s.lr ∧ z.s.r 0 = BitVec.ofNat 64 (2 + n) := by
  have := lProgFinal1 3 [7, varMark] [5] 3 n (by decide) (by decide) (by decide) (Or.inr (Or.inr rfl)) hn y hpc hsp
  simpa [lcnt_eq, Nat.add_comm] using this

#print axioms lProgFinal_7n

end SirZH
