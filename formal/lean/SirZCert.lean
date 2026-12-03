import SirZSym
open SirZAsm SirZF

/-!
# 生存の証明書の検査器 `certB`

`WCert`(`SirZProg.lean`)は pc の集合 `S` についての命題。`S` が有限のリストなら、各要素の検査は
計算でできる。`certB` が通れば `WCert` が成り立つ(`certB_sound`)。
`Lb` は「プログラムの外に出たときに出力として観測されるレジスタ」。
-/
namespace SirZF

def Item.succs (P : List Item) : Item → Nat → List Nat
  | .ins _, k => [k + 1]
  | .lab _, k => [k + 1]
  | .bcL _ l, k => [lidx P l, k + 1]
  | .bL l, k => [lidx P l]

theorem succs_iff (P : List Item) (it : Item) (k k' : Nat) : it.Succ P k k' ↔ k' ∈ it.succs P k := by
  cases it <;> simp [Item.Succ, Item.succs]

def certB (pre post : List Item) (W : List FI) (a : Nat) (Lb : Nat → Bool) (S : List Nat) : Bool :=
  let P := pre ++ (W.map Item.ins ++ post)
  let n0 := pre.length
  let m := W.length
  S.all (fun k =>
    decide (k < P.length) && (decide (k < n0) || k == n0 || decide (n0 + m ≤ k)) &&
    (if k == n0 then S.contains (n0 + m) || (decide (P.length ≤ n0 + m) && !Lb a)
     else match P[k]? with
       | some it => !it.rd a && (it.wr a || (it.succs P k).all (fun k' => S.contains k' || (decide (P.length ≤ k') && !Lb a)))
       | none => false))

theorem certB_sound (pre post : List Item) (W : List FI) (a : Nat) (Lb : Nat → Bool) (S : List Nat)
    (h : certB pre post W a Lb S = true) :
    WCert pre post W a (fun x => Lb x = true) (fun k => k ∈ S) := by
  intro k hk
  have h1 := List.all_eq_true.mp h k hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  obtain ⟨⟨hlt, hpos⟩, hrest⟩ := h1
  refine ⟨hlt, ?_, ?_, ?_⟩
  · rcases hpos with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro hk0
    try dsimp only at hrest
    rw [if_pos hk0] at hrest
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hrest
    rcases hrest with h2 | ⟨h2, h3⟩
    · exact Or.inl (List.contains_iff_mem.mp h2)
    · exact Or.inr ⟨h2, by simp [h3]⟩
  · intro hk0
    try dsimp only at hrest
    rw [if_neg hk0] at hrest
    cases hg : (pre ++ (W.map Item.ins ++ post))[k]? with
    | none => simp [hg] at hrest
    | some it =>
      simp only [hg, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrest
      obtain ⟨hrd, hw⟩ := hrest
      refine ⟨it, rfl, hrd, ?_⟩
      rcases hw with hw | hw
      · exact Or.inl hw
      · right
        intro k' hk'
        have := List.all_eq_true.mp hw k' ((succs_iff _ it k k').mp hk')
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
        rcases this with h2 | ⟨h2, h3⟩
        · exact Or.inl (List.contains_iff_mem.mp h2)
        · exact Or.inr ⟨h2, by simp [h3]⟩

def wfB (l : List Item) : Bool := l.all Item.wf

/-- 窓 1 つの置き換えの検査(記号実行 + 証明書)。通れば、置き換え前の実行が止まるなら、置き換え後も止まり出力は同じ -/
def peepOK (pre post : List Item) (W W' : List FI) (a : Nat) (Lb : Nat → Bool) (S : List Nat) : Bool :=
  wfB pre && wfB post && W.all FI.nb && W'.all FI.nb && decide (0 < W.length) &&
    winOK a W W' && S.contains pre.length && certB pre post W a Lb S

theorem peep_valid (pre post : List Item) (W W' : List FI) (a : Nat) (Lb : Nat → Bool) (S : List Nat)
    (h : peepOK pre post W W' a Lb S = true) :
    ∀ n f, f.pc = 0 → (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc →
      ∃ n', (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f).pc ∧
        ObsEq (fun x => Lb x = true) (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f) := by
  simp only [peepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpre, hpost⟩, hW⟩, hW'⟩, hm⟩, hwin⟩, hS0⟩, hcert⟩ := h
  have hpre' : ∀ it ∈ pre, it.wf = true := fun it hit => List.all_eq_true.mp hpre it hit
  have hpost' : ∀ it ∈ post, it.wf = true := fun it hit => List.all_eq_true.mp hpost it hit
  have hW1 : ∀ i ∈ W, i.nb = true := fun i hi => List.all_eq_true.mp hW i hi
  have hW1' : ∀ i ∈ W', i.nb = true := fun i hi => List.all_eq_true.mp hW' i hi
  have hc := certB_sound pre post W a Lb S hcert
  intro n f hf hend
  have hR : WRel pre post W W' a (fun x => Lb x = true) (fun k => k ∈ S) f f := by
    refine ⟨?_, Or.inl (by omega), Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [hf, phi_pre _ _ _ _ (by omega)]
  exact window_sound pre post W W' a (fun x => Lb x = true) (fun k => k ∈ S) hpre' hpost' hW1 hW1' hm
    (winOK_sound a W W' hW1 hW1' hwin) hc (List.contains_iff_mem.mp hS0) n f f hR hend

/-! ## 例 -/

-- 直線: mov x9,#5; sub x0,x1,x9  →  sub x0,x1,#5(x9 は出力でない)
example : peepOK [] [] [FI.movi 9 5, FI.sub 0 1 9] [FI.subI 0 1 (BitVec.ofInt 64 5)] 9 (fun x => decide (x < 9)) [0] = true := by decide

-- ループ(ラベルと後ろからの分岐): L0: mov x9,#1; subs x0,x0,x9; b.ne L0  →  L0: subs x0,x0,#1; b.ne L0
example : peepOK [Item.lab 0] [Item.bcL FCond.ne 0] [FI.movi 9 1, FI.subs 0 0 9] [FI.subsI 0 0 (BitVec.ofInt 64 1)] 9
    (fun x => decide (x < 9)) [0, 1, 3] = true := by decide

-- x9 が出力(L に入る)なら通らない
example : peepOK [] [] [FI.movi 9 5, FI.sub 0 1 9] [FI.subI 0 1 (BitVec.ofInt 64 5)] 9 (fun x => decide (x < 10)) [0] = false := by decide


-- P1: str x1,[k]; mov x9,#5; ldr x2,[k]  →  str x1,[k]; mov x9,#5; mov x2,x1(窓に `str` を含める)
example : peepOK [] [] [FI.str 1 3, FI.movi 9 5, FI.ldr 2 3] [FI.str 1 3, FI.movi 9 5, FI.mov 2 1] 9 (fun x => decide (x < 9)) [0] = true := by decide
-- 窓の途中で別の値を書いたら通らない
example : peepOK [] [] [FI.str 1 3, FI.str 4 3, FI.ldr 2 3] [FI.str 1 3, FI.str 4 3, FI.mov 2 1] 9 (fun x => decide (x < 9)) [0] = false := by decide

end SirZF
