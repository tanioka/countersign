import SirZT
/-!
# 字面をレジスタに置く命令の並び(SirZPI、2027-01-02)

既定の形の模型(`SirZPE`〜`SirZPG`)は、字面を置く所を `I.movi r n` の 1 命令と見る。実際の機械語は、大きな字面では `movz`・`movn`・`movk` の 1〜4 命令になる。
ここでは、その並びを処理系(`sign_asm.emit_imm`)と同じ規則で定め(`immSeq`)、どの値でも、置く前のレジスタの中身に依らず、ちょうどその値になることを示す(`immSeq_ok`)。

この並びが書くのは置き先のレジスタだけで、旗・メモリは変えず、途中へ飛び込む所も無い。だから、まとめて `movi` の 1 命令と数えてよい(フレームを戻す命令と `ret` を 1 つに数えるのと同じ)。
並びが今の `sign_asm.py` の出力と同じことは `test_sirzpe_lean.py`。
-/
namespace SirZP
open SirZT

/-- 字面を置く命令。`c` は 16 ビットの即値、`s` はずらす量(16 ビット単位) -/
inductive Mv
  | mov (c : BitVec 16)                -- mov xd, #c
  | z (c : BitVec 16) (s : Fin 4)      -- movz xd, #c, lsl #(16 s)
  | n (c : BitVec 16) (s : Fin 4)      -- movn xd, #c, lsl #(16 s)
  | k (c : BitVec 16) (s : Fin 4)      -- movk xd, #c, lsl #(16 s)

/-- 16 ビットを s 番目の所へ置いた語 -/
def at16 (c : BitVec 16) : Fin 4 → W
  | 0 => c.zeroExtend 64
  | 1 => c.zeroExtend 64 <<< 16
  | 2 => c.zeroExtend 64 <<< 32
  | 3 => c.zeroExtend 64 <<< 48

def Mv.run (x : W) : Mv → W
  | .mov c => c.zeroExtend 64
  | .z c s => at16 c s
  | .n c s => ~~~ (at16 c s)
  | .k c s => (x &&& ~~~ (at16 0xFFFF#16 s)) ||| at16 c s
def runMv (x : W) (l : List Mv) : W := l.foldl Mv.run x

/-- 語の s 番目の 16 ビット -/
def part (u : W) : Fin 4 → BitVec 16
  | 0 => u.extractLsb' 0 16
  | 1 => u.extractLsb' 16 16
  | 2 => u.extractLsb' 32 16
  | 3 => u.extractLsb' 48 16

/-- 埋める値 `f` でない所だけ -/
def chunks (u : W) (f : BitVec 16) : List (Fin 4) := [0, 1, 2, 3].filter fun s => part u s != f

/-- 処理系の `emit_imm` -/
def immSeq (u : W) : List Mv :=
  if u ≤ 0xFFFF#64 then [.mov (part u 0)]
  else if (chunks u 0xFFFF#16).length < (chunks u 0#16).length then
    match chunks u 0xFFFF#16 with
    | [] => [.n 0#16 0]
    | s :: r => .n (~~~ (part u s)) s :: r.map fun s => .k (part u s) s
  else
    match chunks u 0#16 with
    | [] => []
    | s :: r => .z (part u s) s :: r.map fun s => .k (part u s) s

/-! ビットごとに見る: 桁 i は、i / 16 番目の所の、i % 16 の桁 -/

theorem at_bit (c : BitVec 16) (s : Fin 4) (i : Nat) (hi : i < 64) : (at16 c s).getLsbD i = (decide (i / 16 = s.val) && c.getLsbD (i - 16 * s.val)) := by
  have big : ∀ k, 16 ≤ k → c.getLsbD k = false := fun k hk => BitVec.getLsbD_of_ge c k hk
  by_cases h : i / 16 = s.val
  · rw [decide_eq_true h, Bool.true_and]
    match s with
    | 0 =>
      have h : i / 16 = 0 := h
      have e : i - 16 * (0 : Fin 4).val = i := by simp
      rw [e]; simp only [at16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    | 1 =>
      have h : i / 16 = 1 := h
      have a : ¬ i < 16 := by omega
      have b : i - 16 < 64 := by omega
      have e : i - 16 * (1 : Fin 4).val = i - 16 := by simp
      rw [e]; simp only [at16, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, decide_eq_false a, decide_eq_true b, Bool.true_and, Bool.not_false]
    | 2 =>
      have h : i / 16 = 2 := h
      have a : ¬ i < 32 := by omega
      have b : i - 32 < 64 := by omega
      have e : i - 16 * (2 : Fin 4).val = i - 32 := by simp
      rw [e]; simp only [at16, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, decide_eq_false a, decide_eq_true b, Bool.true_and, Bool.not_false]
    | 3 =>
      have h : i / 16 = 3 := h
      have a : ¬ i < 48 := by omega
      have b : i - 48 < 64 := by omega
      have e : i - 16 * (3 : Fin 4).val = i - 48 := by rfl
      rw [e]; simp only [at16, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, decide_eq_false a, decide_eq_true b, Bool.true_and, Bool.not_false]
  · rw [decide_eq_false h, Bool.false_and]
    match s with
    | 0 => simp only [at16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]; simp at h ⊢; intro _; exact big _ (by omega)
    | 1 | 2 | 3 =>
      simp only [at16, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]; simp at h ⊢
      intro _ h2 _; exact big _ (by omega)

theorem part_bit (u : W) (s : Fin 4) (i : Nat) (hi : i < 64) (h : i / 16 = s.val) : (part u s).getLsbD (i - 16 * s.val) = u.getLsbD i := by
  match s with
  | 0 =>
    have h : i / 16 = 0 := h
    have b : i - 0 < 16 := by omega
    have c : 0 + (i - 0) = i := by omega
    have e : i - 16 * (0 : Fin 4).val = i - 0 := by simp
    rw [e]; simp only [part, BitVec.getLsbD_extractLsb', decide_eq_true b, Bool.true_and, c]
  | 1 =>
    have h : i / 16 = 1 := h
    have b : i - 16 < 16 := by omega
    have c : 16 + (i - 16) = i := by omega
    have e : i - 16 * (1 : Fin 4).val = i - 16 := by simp
    rw [e]; simp only [part, BitVec.getLsbD_extractLsb', decide_eq_true b, Bool.true_and, c]
  | 2 =>
    have h : i / 16 = 2 := h
    have b : i - 32 < 16 := by omega
    have c : 32 + (i - 32) = i := by omega
    have e : i - 16 * (2 : Fin 4).val = i - 32 := by simp
    rw [e]; simp only [part, BitVec.getLsbD_extractLsb', decide_eq_true b, Bool.true_and, c]
  | 3 =>
    have h : i / 16 = 3 := h
    have b : i - 48 < 16 := by omega
    have c : 48 + (i - 48) = i := by omega
    have e : i - 16 * (3 : Fin 4).val = i - 48 := by rfl
    rw [e]; simp only [part, BitVec.getLsbD_extractLsb', decide_eq_true b, Bool.true_and, c]

/-- `movk` を並べた後の桁: 並べた所は u の桁、ほかは元のまま -/
theorem run_k (u : W) (l : List (Fin 4)) (x : W) (i : Nat) (hi : i < 64) :
    (runMv x (l.map fun s => .k (part u s) s)).getLsbD i = if (∃ s ∈ l, i / 16 = s.val) then u.getLsbD i else x.getLsbD i := by
  induction l generalizing x with
  | nil => simp [runMv]
  | cons s l ih =>
    have e : runMv x ((s :: l).map fun s => .k (part u s) s) = runMv (Mv.run x (.k (part u s) s)) (l.map fun s => .k (part u s) s) := rfl
    rw [e, ih]
    by_cases h1 : ∃ s ∈ l, i / 16 = s.val
    · rw [ite_eq_left h1, ite_eq_left (by obtain ⟨t, a, b⟩ := h1; exact ⟨t, List.mem_cons_of_mem _ a, b⟩)]
    · rw [ite_eq_right h1]
      simp only [Mv.run, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, at_bit _ _ _ hi]
      by_cases h2 : i / 16 = s.val
      · rw [ite_eq_left ⟨s, List.mem_cons_self, h2⟩]
        have hf : (0xFFFF#16).getLsbD (i - 16 * s.val) = true := by
          have : i - 16 * s.val < 16 := by omega
          generalize i - 16 * s.val = k at this ⊢
          match k, this with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
          | n + 16, h => omega
        simp [h2, hf, hi, part_bit u s i hi h2]
      · rw [ite_eq_right (by rintro ⟨t, a, b⟩; rcases List.mem_cons.1 a with rfl | a; exact h2 b; exact h1 ⟨t, a, b⟩)]
        simp [h2, hi]

/-- 埋める値と同じ所は、並びに入らない -/
theorem not_chunk {u : W} {f : BitVec 16} {i : Nat} (hi : i < 64) (h : ¬ ∃ s ∈ chunks u f, i / 16 = s.val) : u.getLsbD i = f.getLsbD (i % 16) := by
  have hs : i / 16 < 4 := by omega
  have e : part u ⟨i / 16, hs⟩ = f := by
    apply Classical.byContradiction; intro hne
    refine h ⟨⟨i / 16, hs⟩, ?_, rfl⟩
    unfold chunks
    refine List.mem_filter.2 ⟨?_, by simpa using hne⟩
    have : ∀ t : Fin 4, t ∈ [(0 : Fin 4), 1, 2, 3] := by decide
    exact this _
  rw [← part_bit u ⟨i / 16, hs⟩ i hi rfl, e]
  congr 1; simp only; omega

theorem seq_ok (u x : W) (f : BitVec 16) (fb : Bool) (hf : ∀ k, k < 16 → f.getLsbD k = fb) (s : Fin 4) (r : List (Fin 4)) (hc : chunks u f = s :: r) (y : W)
    (hy : ∀ i, i < 64 → y.getLsbD i = if i / 16 = s.val then u.getLsbD i else fb) : runMv y (r.map fun s => .k (part u s) s) = u := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [run_k u r y i hi, hy i hi]
  by_cases h1 : ∃ t ∈ r, i / 16 = t.val
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : i / 16 = s.val
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2, not_chunk (f := f) hi (by rw [hc]; rintro ⟨t, a, b⟩; rcases List.mem_cons.1 a with rfl | a; exact h2 b; exact h1 ⟨t, a, b⟩), hf _ (by omega)]

theorem fbit (k : Nat) (h : k < 16) : (0xFFFF#16).getLsbD k = true := by
  match k, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | n + 16, h => omega

theorem chunks_nil {u : W} (h : chunks u 0#16 = []) : u = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [not_chunk (f := 0#16) hi (by rw [h]; rintro ⟨t, a, -⟩; cases a)]; simp

/-- **字面の並びの正しさ**: どの語も、置く前の中身に依らず、ちょうどその値になる -/
theorem immSeq_ok (u x : W) : runMv x (immSeq u) = u := by
  unfold immSeq
  split
  · rename_i h
    have h : u.toNat ≤ 65535 := h
    simp only [runMv, List.foldl, Mv.run, part]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · rename_i h
    split
    · split
      · rename_i e
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [not_chunk (u := u) (f := 0xFFFF#16) hi (by rw [e]; rintro ⟨t, a, -⟩; cases a), fbit _ (by omega)]
        simp only [runMv, List.foldl, Mv.run, BitVec.getLsbD_not, at_bit _ _ _ hi]; simp [hi]
      · rename_i s r e
        refine seq_ok u x 0xFFFF#16 true fbit s r e (Mv.run x (.n (~~~ (part u s)) s)) ?_
        intro i hi
        simp only [Mv.run, BitVec.getLsbD_not, at_bit _ _ _ hi]
        by_cases h2 : i / 16 = s.val
        · have : i - 16 * s.val < 16 := by omega
          rw [ite_eq_left h2, ← part_bit u s i hi h2]; simp [h2, hi, this]
        · simp [h2, hi]
    · split
      · rename_i e; exact (h (by rw [chunks_nil e]; decide)).elim
      · rename_i s r e
        refine seq_ok u x 0#16 false (by simp) s r e (Mv.run x (.z (part u s) s)) ?_
        intro i hi
        simp only [Mv.run, at_bit _ _ _ hi]
        by_cases h2 : i / 16 = s.val
        · simp [h2, part_bit u s i hi h2]
        · simp [h2]

/-- 並びは 1〜4 命令 -/
theorem immSeq_len (u : W) : 1 ≤ (immSeq u).length ∧ (immSeq u).length ≤ 4 := by
  have hl : ∀ f, (chunks u f).length ≤ 4 := fun f => List.length_filter_le _ _
  unfold immSeq
  split
  · simp
  · rename_i h
    split
    · have := hl 0xFFFF#16; split <;> rename_i e <;> simp only [e, List.length_cons, List.length_map, List.length_nil] at this ⊢ <;> omega
    · have := hl 0#16
      split
      · rename_i e; exact (h (by rw [chunks_nil e]; decide)).elim
      · rename_i e; simp only [e, List.length_cons, List.length_map] at this ⊢; omega

/-- 模型の `movi` との対応: 字面 `n` の並びは、`I.movi` が置く語を置く -/
theorem immSeq_movi (r : Nat) (n : Int) (s : St) : (step (.movi r n) s).r r = runMv (s.r r) (immSeq (BitVec.ofInt 64 n)) := by
  rw [immSeq_ok]; simp [step, St.set]

/-- 並びの綴り(照合に使う) -/
def shMv (r : Nat) : Mv → String
  | .mov c => s!"mov x{r}, #{c.toNat}"
  | .z c s => s!"movz x{r}, #{c.toNat}{sh s}"
  | .n c s => s!"movn x{r}, #{c.toNat}{sh s}"
  | .k c s => s!"movk x{r}, #{c.toNat}{sh s}"
where sh (s : Fin 4) : String := if s = 0 then "" else s!", lsl #{16 * s.val}"
end SirZP
