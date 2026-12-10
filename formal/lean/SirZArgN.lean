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

/-- 9 引数の呼びの意味: 関数表が引数の和を返すなら 45(空虚でないことの確認) -/
theorem call9_sem :
    sem2 (fun _ vs => some ((vs.map (fun v => v.getD 0)).foldl (· + ·) 0)) (fun _ => none)
      (.callN 7 args9) = some 45 := by
  decide +kernel

/-- 変数 8,7,…,0 を引数にとる呼び(変数は遅い字面でないので、1 引数あたり `ldr`+`str` の 2 命令が積まれる) -/
def vargs : Nat → E
  | 0 => .anil
  | n+1 => .acons (.var n) (vargs n)

/-- 9 引数の呼びのコード: 引数の積み込みが 18 命令、呼びの尾を含めて 28 命令 -/
theorem call9_code_size :
    (compileArgs (fun _ _ _ => false) 0 (fun _ => 100) 0 0 (vargs 9)).size = 18 ∧
    (compileS2 (fun _ _ _ => false) 0 (fun _ => 100) 0 0 (.callN 7 (vargs 9))).size = 28 := by
  decide +kernel

end SirZArgN

#print axioms SirZArgN.callN2_sem
#print axioms SirZArgN.callN2_code
#print axioms SirZArgN.call9_sem
#print axioms SirZArgN.call9_code_size
