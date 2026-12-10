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



/-! ### `callN_ok`(段階 3a): 引数 n 個の呼びの意味保存
`call2_ok` を引数の個数について一般にした。引数の積み込みは `args2L_ok`、呼びの尾は `callEnd_ok`(どちらも元から個数に一般)。
`Term`/`lits2`/`arOk` は `callN` でまだ偽なので、`CompOk`(`Term` を含む)の形ではなく、引数ごとの `Term` と呼びの停止条件を明示した形で述べる。 -/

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

theorem callN_ok (nov : AOp → E → E → Bool) (Φ : Nat → List (Option Int) → Option Int) (Dom : Nat → List (Option Int) → Prop)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (base : Nat)
    (tgt : Nat → Nat) (ar : Nat → Nat) (P : Array I2)
    (hcall : ∀ f (vs : List (Option Int)) (s : St), s.pc = tgt f → vs.length = ar f → (∀ v ∈ vs, ∃ z, v = some z) → (∀ v ∈ vs, InR v) →
      (∀ k (h : k < vs.length), s.r k = encode vs[k]) → Dom f vs →
      ∃ s', Steps2 P s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (Φ f vs) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk)
    (f : Nat) (args : E) (a d : Nat) (har : ar f = args.argList.length) (hl : ∀ x ∈ args.argList, x.lits2)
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
    simp [compileS2, compileArgs_eq]
  rw [hcode] at hG ⊢
  obtain ⟨s1, h1, p1, hs1, m1, k1⟩ := args2L_ok nov Φ Dom ρ base tgt P args.argList hc hT a d s hs hm (place_left hG)
  obtain ⟨s5, h5, p5, r5, m5, k5⟩ := callEnd_ok nov Φ Dom hΦ hnov ρ hρ hvs base tgt ar P hcall args.argList hl d f _ har
    (by intro hh; rw [← semArgs_eq]; apply hD; intro v hv; rw [semArgs_eq] at hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact hh x hx)
    (place_right hG) s1 p1 hs1
  refine ⟨s5, h1.trans h5, ?_, ?_, ?_, ?_⟩
  · rw [p5]; simp only [Array.size_append]; omega
  · rw [r5]; simp [sem2, semArgs_eq]
  · intro j hj; rw [m5]; exact m1 j hj
  · rw [k5]; exact k1

end SirZArgN

#print axioms SirZArgN.callN2_sem
#print axioms SirZArgN.callN2_code
#print axioms SirZArgN.call9_sem
#print axioms SirZArgN.call9_code_size
#print axioms SirZArgN.callN_ok
