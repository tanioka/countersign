import SirZLoopZ11
open SirZAsm

/-!
# 引数 n 個の呼び `callN`(項目 3・段階 2): 意味とコードの定義が、既存の `call1`/`call2` と一致すること

`E.callN f args`(`args` は `acons`/`anil` の鎖)の意味 `sem2`(`semArgs`)とコード `compileS2`(`compileArgs` + `siteTail`)を
定義した(`SirZAsm.lean`)。ここでは、引数 1 個・2 個のときに既存の `call1`/`call2` と **同じ意味・同じコード** になること、
引数 9 個(スタック渡しの境目)でも定義が空でなく動くことを確かめる。
**限り**: `lits2`・`arOk`・`Term`・`TermG` はまだ `callN` で偽のまま(段階 3 で本物にして `callN_ok` を証明する)。
したがって `compileS2_ok` はまだ `callN` を含む式を扱わない。
-/
namespace SirZArgN

/-- 引数 2 個の `callN` の意味は `call2` と同じ -/
theorem callN2_sem (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) (f : Nat) (x y : E) :
    sem2 Φ ρ (.callN f (.acons x (.acons y .anil))) = sem2 Φ ρ (.call2 f x y) := by
  simp [sem2, semArgs]

theorem callN1_sem (Φ : Nat → List (Option Int) → Option Int) (ρ : Nat → Option Int) (f : Nat) (x : E) :
    sem2 Φ ρ (.callN f (.acons x .anil)) = sem2 Φ ρ (.call1 f x) := by
  simp [sem2, semArgs]

/-- 引数 2 個の `callN` のコードは `call2` と同じ -/
theorem callN2_code (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a d f : Nat) (x y : E) :
    compileS2 nov base tgt a d (.callN f (.acons x (.acons y .anil))) = compileS2 nov base tgt a d (.call2 f x y) := by
  by_cases hx : (lateN x).isSome = true <;> by_cases hy : (lateN y).isSome = true <;>
    simp [compileS2, compileArgs, E.argList, hx, hy, Array.append_assoc, Nat.add_assoc]

theorem callN1_code (nov : AOp → E → E → Bool) (base : Nat) (tgt : Nat → Nat) (a d f : Nat) (x : E) :
    compileS2 nov base tgt a d (.callN f (.acons x .anil)) = compileS2 nov base tgt a d (.call1 f x) := by
  simp [compileS2, compileArgs, E.argList]

/-- 引数 9 個の呼び `f(1,2,…,9)` -/
def args9 : E :=
  .acons (.lit 1) (.acons (.lit 2) (.acons (.lit 3) (.acons (.lit 4) (.acons (.lit 5)
    (.acons (.lit 6) (.acons (.lit 7) (.acons (.lit 8) (.acons (.lit 9) .anil))))))))

theorem args9_len : args9.argList.length = 9 := by decide

/-- 9 引数の呼びの意味: 関数表が引数の和を返すなら 45(`sem2` の定義がモデルの中で動くことの確認。
実機の引数レジスタは 8 個までなので、9 個目以降を実機に写すにはスタック渡し(項目 3・段階 4)が要る) -/
theorem call9_sem :
    sem2 (fun _ vs => some ((vs.map (fun v => v.getD 0)).foldl (· + ·) 0)) (fun _ => none)
      (.callN 7 args9) = some 45 := by
  decide +kernel

/-- 変数 8,7,…,0 を引数にとる呼び(変数は遅い字面でないので、1 引数あたり `ldr`+`str` の 2 命令が積まれる) -/
def vargs : Nat → E
  | 0 => .anil
  | n+1 => .acons (.var n) (vargs n)

/-- 9 引数の呼びのコードの大きさ(モデルの中の定義の確認。実機に忠実なのは 8 引数まで): 引数の積み込みが 18 命令、全体 31 命令(段階 4e: 先頭 8 個は x0..x7 に読み、`sub sp`、9 個目は `ldr x9; str x9, [sp]` でスタックへ、`bl`、`add sp`) -/
theorem call9_code_size :
    (compileArgs (fun _ _ _ => false) 0 (fun _ => 100) 0 0 (vargs 9)).size = 18 ∧
    (compileS2 (fun _ _ _ => false) 0 (fun _ => 100) 0 0 (.callN 7 (vargs 9))).size = 31 := by
  decide +kernel



/-! ### `callN_ok`(段階 3a): 引数 n 個の呼びの意味保存
`call2_ok` を引数の個数について一般にした。引数の積み込みは `args2L_ok`、呼びの尾は `callEnd_ok`(どちらも元から個数に一般)。
`Term`/`lits2`/`arOk` は `callN` でまだ偽なので、`CompOk`(`Term` を含む)の形ではなく、引数ごとの `Term` と呼びの停止条件を明示した形で述べる。 -/


/-- 8 引数の呼び `f7(1,…,8)`(実機の引数レジスタ `x0〜x7` をちょうど使い切る) -/
def args8 : E :=
  .acons (.lit 1) (.acons (.lit 2) (.acons (.lit 3) (.acons (.lit 4) (.acons (.lit 5)
    (.acons (.lit 6) (.acons (.lit 7) (.acons (.lit 8) .anil)))))))

/-- 8 引数の呼び `f7(1,…,8)` について、`compileS2_ok_both` の前提(字面・引数の個数と 8 以下・変数の範囲)が実際に成り立つ(空虚でない確認)。
9 個にすると `arOkc` の「8 以下」が成り立たない(`call9_not_arOk`) -/
theorem call8_premises :
    (E.callN 7 args8).lits2c ∧ (E.callN 7 args8).arOkc (fun _ => 8) ∧ (E.callN 7 args8).maxVar ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [args8, E.lits2c, E.litsAc, E.arOkc, E.arOkAc, E.argList, E.maxVar, M]

theorem call9_not_arOk : ¬ (E.callN 7 args9).arOkc (fun _ => 9) := by
  simp [args9, E.arOkc, E.argList]

/-- 8 引数の呼びの意味保存(`compileS2_ok_both` の `callN` の場合を、実際の式に当てはめたもの) -/
theorem call8_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = (fun _ => 8) f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk) (a d : Nat) :
    CompOk nov Φ Dom ρ base tgt P (.callN 7 args8) a d :=
  (compileS2_ok_both nov Φ Dom hΦ hnov ρ hρ hvs base tgt (fun _ => 8) P hcall (.callN 7 args8)).1
    call8_premises.1 call8_premises.2.1 (by have := call8_premises.2.2; omega) a d

end SirZArgN

#print axioms SirZArgN.callN2_sem
#print axioms SirZArgN.callN2_code
#print axioms SirZArgN.call9_sem
#print axioms SirZArgN.call9_code_size
#print axioms SirZAsm.callN_ok
#print axioms SirZArgN.call8_premises
#print axioms SirZArgN.call9_not_arOk
#print axioms SirZArgN.call8_ok
#print axioms SirZAsm.compileS2_ok_both
