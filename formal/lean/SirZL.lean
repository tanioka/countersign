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

def LIt.wr (sh scur : Nat) : LIt → Array I3
  | .sc c => #[bb (I.movi 0 c)] ++ (blockT sh scur).toArray
  | .call cl => cl ++ #[bb (I.ldr 9 scur), I3.addL 9 9 1 sh, bb (I.str 9 scur)]

def lWr (sh scur : Nat) : List LIt → Array I3
  | [] => #[]
  | it :: r => it.wr sh scur ++ lWr sh scur r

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

/-- 底の枝: 定数 `cb` の並び -/
def lBase (sh : Nat) (cb : List Int) : Array I3 :=
  lBuild sh gTot gSc gSd gSl gCap cb.length (cb.map LIt.sc)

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

/-- 底の枝 `lBase` の契約(`lBuildSc_ok` の `gTot/gSc/gSd/gSl/gCap` への具体化) -/
theorem lBase_ok (sh : Nat) (cb : List Int) (P : Array I3) (b : Nat)
    (hP : ∀ j z, (lBase sh cb)[j]? = some z → P[b + j]? = some z)
    (x : HSt) (hpc : x.s.pc = b)
    (hle : cb.length ≤ (x.s.m gSl).toNat) (hov : (x.s.m gSd).toNat + cb.length * 2 ^ sh < 2 ^ 64) (hsh : sh < 64) :
    ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (lBase sh cb).size ∧
      y.hb = wrAll (2 ^ sh) x.hb (x.s.m gSd).toNat cb ∧ y.s.r 0 = x.s.m gSd ∧ (y.s.r 1).toNat = cb.length ∧
      y.s.m = (fun i => if i = gSc then x.s.m gSd + BitVec.ofNat 64 (cb.length * 2 ^ sh) else if i = gTot then BitVec.ofNat 64 cb.length else x.s.m i) ∧
      y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.lr = x.s.lr ∧ y.s.z = x.s.z ∧ y.s.n = x.s.n ∧ y.s.v = x.s.v ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 9 → i ≠ 10 → y.s.r i = x.s.r i) :=
  lBuildSc_ok sh gTot gSc gSd gSl gCap cb.length cb rfl (by decide) P b hP x hpc hle hov hsh

end SirZH
