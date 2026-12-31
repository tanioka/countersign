/-
  末尾の呼びを飛びにする翻訳(自分への呼びはループ、ほかの関数への呼びは `b g`)と、設計者の意味との橋。
  設計者の側は `SignLinkRows.lean` の `fnR_eval` をそのまま使う(翻訳が変わっても、関数の表の意味 `ΦRF` は同じ)。
-/
import SignLinkRows
import SirZTailG

namespace SignLink
open SignMath SignMath.Scope SirZT SirZBody

/-- **橋 5**: 枝と呼び(自分・互いへの末尾呼びを含む)のある関数の表を、今のコンパイラと同じ形(末尾の呼びは飛び)に翻訳した命令列の答えは、
    設計者の大きい歩みの答え。翻訳 `fnT` は、`sign_asm.py` の出力(最適化・深さの検査なし)と乱数で照合してある(`test_sirzt_lean.py`) -/
theorem compileT_designer (ar tgt : Nat → Nat) (body : Nat → Rows) (P : Array I2)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fnT tgt (ar f) f (tgt f) (body f))[k]? = some x → P[tgt f + k]? = some x)
    (k n : Nat) (fr : Frame Int n) (ρ : Nat → Option Int) (hf : FrOk fr ρ) (hρ : ∀ j, InR (ρ j)) (hvs : ∀ j, ∃ z, ρ j = some z)
    (Γ : Ctx) (hΓ : GSound ρ Γ) (e : E) (he : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ n) (ht : TermH (ΦRF body k) (DomRH body k) ρ e)
    (a d : Nat) (s : St) (hs : s.pc = a) (hm : ∀ j < n, s.m j = encode (ρ j))
    (hC : ∀ i x, (compileS2 (novG Γ) n tgt a d e)[i]? = some x → P[a + i]? = some x) :
    ∃ s' r, Steps2 P s s' ∧ s'.pc = a + (compileS2 (novG Γ) n tgt a d e).size ∧
      Eval (trPR ar body) fr (trE2 n e) r ∧ up (decode (s'.r 0)) = r := by
  have hin := ΦRF_inR body (fun f => (hb f).1) k
  obtain ⟨s', h, p, r, _, _⟩ := compileS2_fuelT_ok body ar tgt P hb hP k ρ hρ hvs Γ hΓ n e he har hv a d s hs hm hC
    (termH_term _ _ _ (domRH_domRF body k) _ _ ht)
  refine ⟨s', _, h, p, (trE2_step ar body _ _ (fnR_eval ar body hb k) n fr ρ hf e he har hv ht).1, ?_⟩
  rw [r, decode_encode _ (sem2_inR _ hin ρ hρ e he)]

/-! ## 実例 -/

/-- 入口の式 `e`(仮引数なし)を、関数の表 `P0` の後ろに置いて走らせる -/
theorem runT (ar tgt : Nat → Nat) (body : Nat → Rows) (P0 : Array I2)
    (hb : ∀ f, rowsLits2 (body f) ∧ rowsArOk ar (body f) ∧ (body f).maxVar ≤ ar f)
    (hP0 : ∀ f k x, (fnT tgt (ar f) f (tgt f) (body f))[k]? = some x → P0[tgt f + k]? = some x)
    (k : Nat) (e : E) (he : e.lits2) (har : e.arOk ar) (hv : e.maxVar ≤ 0) (ht : TermH (ΦRF body k) (DomRH body k) (fun _ => some 0) e) :
    ∃ s', Steps2 (P0 ++ compileS2 (novG fun _ => none) 0 tgt P0.size 0 e) { st3 with pc := P0.size } s' ∧
      Eval (trPR ar body) (⟨[], rfl⟩ : Frame Int 0) (trE2 0 e) (up (sem2 (ΦRF body k) (fun _ => some 0) e)) ∧
      up (decode (s'.r 0)) = up (sem2 (ΦRF body k) (fun _ => some 0) e) := by
  have hf : FrOk (⟨[], rfl⟩ : Frame Int 0) (fun _ => some 0) := fun i => i.elim0
  obtain ⟨s', r, h, _, hE, hr⟩ := compileT_designer ar tgt body (P0 ++ compileS2 (novG fun _ => none) 0 tgt P0.size 0 e) hb
    (by intro g i x hx
        have hx' := hP0 g i x hx
        have hi : tgt g + i < P0.size := by
          rcases Nat.lt_or_ge (tgt g + i) P0.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at hx'; cases hx'
        rw [Array.getElem?_append_left hi]; exact hx')
    k 0 ⟨[], rfl⟩ (fun _ => some 0) hf (by intro j z h; cases h; unfold M; omega) (fun _ => ⟨0, rfl⟩)
    (fun _ => none) (Γ0_ok _) e he har hv ht P0.size 0 { st3 with pc := P0.size } rfl (by intro j hj; omega)
    (by intro i x hx; rw [Array.getElem?_append_right (by omega)]; simpa using hx)
  have e2 := (trE2_step ar body _ _ (fnR_eval ar body hb k) 0 ⟨[], rfl⟩ (fun _ => some 0) hf e he har hv ht).1
  have : r = up (sem2 (ΦRF body k) (fun _ => some 0) e) := eval_det hE _ e2
  exact ⟨s', h, e2, by rw [hr, this]⟩

/-- ループ: `sum : x y ?` ⏎ `x > 0 : sum (x - 1) (y + x)` ⏎ `y`(番号 0。使わない番号は空の本体) -/
def sumB : Nat → Rows
  | 0 => .row (.val (.cmp .gt (.var 0) (.lit 0))) (.call2 0 (.op .sub (.var 0) (.lit 1)) (.op .add (.var 1) (.var 0))) (.dflt (.var 1))
  | _ => .nil
/-- 表の置き場: 番号 0 は先頭、使わない番号はその後ろ -/
def sumT : Nat → Nat
  | 0 => 0
  | _ => 37
def sumP : Array I2 := fnT sumT 2 0 0 (sumB 0) ++ fnT sumT 2 1 37 .nil

/-- `sum 5 0` は、命令列(ループ)でも設計者の意味でも 15 -/
theorem sum5 : ∃ s', Steps2 (sumP ++ compileS2 (novG fun _ => none) 0 sumT sumP.size 0 (.call2 0 (.lit 5) (.lit 0))) { st3 with pc := sumP.size } s' ∧
    Eval (trPR (fun _ => 2) sumB) (⟨[], rfl⟩ : Frame Int 0) (.call 0 [.lit 5, .lit 0]) (some (.atom 15)) ∧ up (decode (s'.r 0)) = some (.atom 15) := by
  have h := runT (fun _ => 2) sumT sumB sumP
    (by intro f; rcases f with _ | f <;> simp [sumB, rowsLits2, rowsArOk, Rows.maxVar, Cn.maxVar, E.maxVar, E.lits2, E.arOk, Cn.lits, E.lits, M])
    (by intro f
        have z : (fnT sumT 2 0 0 (sumB 0)).size = 37 := by decide +kernel
        rcases f with _ | f
        · intro k x hx
          have : k < (fnT sumT 2 0 0 (sumB 0)).size := (Array.getElem?_eq_some_iff.mp hx).1
          show (_ ++ _)[0 + k]? = _
          rw [Nat.zero_add, Array.getElem?_append_left this]; exact hx
        · intro k x hx
          show (_ ++ _)[37 + k]? = _
          rw [Array.getElem?_append_right (by omega), z, Nat.add_sub_cancel_left]; exact hx)
    7 (.call2 0 (.lit 5) (.lit 0)) (by simp [E.lits2, M]) (by simp [E.arOk]) (by simp [E.maxVar])
    (by simp [DomRH, TermRH, TermH, RootV, sumB, ΦRF, rowsSem2, ctruth, sem, sem2, envOf, arith, arithInt, cmpSem, CmpOp.holds, clamp, M])
  have e : sem2 (ΦRF sumB 7) (fun _ => some 0) (.call2 0 (.lit 5) (.lit 0)) = some 15 := by decide +kernel
  rw [e] at h; exact h

/-- 互いへの飛び: `even : n ?` ⏎ `n > 0 : odd (n - 1)` ⏎ `1` と `odd : n ?` ⏎ `n > 0 : even (n - 1)` ⏎ `0` -/
def eoTB : Nat → Rows
  | 0 => .row (.val (.cmp .gt (.var 0) (.lit 0))) (.call1 1 (.op .sub (.var 0) (.lit 1))) (.dflt (.lit 1))
  | 1 => .row (.val (.cmp .gt (.var 0) (.lit 0))) (.call1 0 (.op .sub (.var 0) (.lit 1))) (.dflt (.lit 0))
  | _ => .nil
def eoT : Nat → Nat
  | 0 => 0
  | 1 => 21
  | _ => 42
def eoP : Array I2 := (fnT eoT 1 0 0 (eoTB 0) ++ fnT eoT 1 1 21 (eoTB 1)) ++ fnT eoT 1 2 42 .nil

/-- `even 4` は、命令列(`b odd`・`b even` で飛び合う)でも設計者の意味でも 1 -/
theorem even4 : ∃ s', Steps2 (eoP ++ compileS2 (novG fun _ => none) 0 eoT eoP.size 0 (.call1 0 (.lit 4))) { st3 with pc := eoP.size } s' ∧
    Eval (trPR (fun _ => 1) eoTB) (⟨[], rfl⟩ : Frame Int 0) (.call 0 [.lit 4]) (some (.atom 1)) ∧ up (decode (s'.r 0)) = some (.atom 1) := by
  have h := runT (fun _ => 1) eoT eoTB eoP
    (by intro f; rcases f with _ | _ | f <;> simp [eoTB, rowsLits2, rowsArOk, Rows.maxVar, Cn.maxVar, E.maxVar, E.lits2, E.arOk, Cn.lits, E.lits, M])
    (by intro f
        have z0 : (fnT eoT 1 0 0 (eoTB 0)).size = 21 := by decide +kernel
        have z1 : (fnT eoT 1 1 21 (eoTB 1)).size = 21 := by decide +kernel
        rcases f with _ | _ | f
        · intro k x hx
          have : k < (fnT eoT 1 0 0 (eoTB 0)).size := (Array.getElem?_eq_some_iff.mp hx).1
          show ((_ ++ _) ++ _)[0 + k]? = _
          rw [Nat.zero_add, Array.getElem?_append_left (by rw [Array.size_append]; omega), Array.getElem?_append_left this]; exact hx
        · intro k x hx
          have : k < (fnT eoT 1 1 21 (eoTB 1)).size := (Array.getElem?_eq_some_iff.mp hx).1
          show ((_ ++ _) ++ _)[21 + k]? = _
          rw [Array.getElem?_append_left (by rw [Array.size_append]; omega), Array.getElem?_append_right (by omega), z0, Nat.add_sub_cancel_left]; exact hx
        · intro k x hx
          show ((_ ++ _) ++ _)[42 + k]? = _
          rw [Array.getElem?_append_right (by rw [Array.size_append]; omega), Array.size_append, z0, z1, Nat.add_sub_cancel_left]; exact hx)
    6 (.call1 0 (.lit 4)) (by simp [E.lits2, M]) (by simp [E.arOk]) (by simp [E.maxVar])
    (by simp [DomRH, TermRH, TermH, RootV, eoTB, ΦRF, rowsSem2, ctruth, sem, sem2, envOf, arith, arithInt, cmpSem, CmpOp.holds, clamp, M])
  have e : sem2 (ΦRF eoTB 6) (fun _ => some 0) (.call1 0 (.lit 4)) = some 1 := by decide +kernel
  rw [e] at h; exact h

/-- 末尾の呼びの実引数が `!_`: `u : n ?` ⏎ `n > 0 : u (1 / 0)` ⏎ `9`。`u 1` は `!_`(先頭へ戻らず、9 へも進まない) -/
def uB : Nat → Rows
  | 0 => .row (.val (.cmp .gt (.var 0) (.lit 0))) (.call1 0 (.op .div (.lit 1) (.lit 0))) (.dflt (.lit 9))
  | _ => .nil
def uT : Nat → Nat
  | 0 => 0
  | _ => 27
def uP : Array I2 := fnT uT 1 0 0 (uB 0) ++ fnT uT 1 1 27 .nil
theorem u1 : ∃ s', Steps2 (uP ++ compileS2 (novG fun _ => none) 0 uT uP.size 0 (.call1 0 (.lit 1))) { st3 with pc := uP.size } s' ∧
    Eval (trPR (fun _ => 1) uB) (⟨[], rfl⟩ : Frame Int 0) (.call 0 [.lit 1]) none ∧ up (decode (s'.r 0)) = none := by
  have h := runT (fun _ => 1) uT uB uP
    (by intro f; rcases f with _ | f <;> simp [uB, rowsLits2, rowsArOk, Rows.maxVar, Cn.maxVar, E.maxVar, E.lits2, E.arOk, Cn.lits, E.lits, M])
    (by intro f
        have z : (fnT uT 1 0 0 (uB 0)).size = 27 := by decide +kernel
        rcases f with _ | f
        · intro k x hx
          have : k < (fnT uT 1 0 0 (uB 0)).size := (Array.getElem?_eq_some_iff.mp hx).1
          show (_ ++ _)[0 + k]? = _
          rw [Nat.zero_add, Array.getElem?_append_left this]; exact hx
        · intro k x hx
          show (_ ++ _)[27 + k]? = _
          rw [Array.getElem?_append_right (by omega), z, Nat.add_sub_cancel_left]; exact hx)
    3 (.call1 0 (.lit 1)) (by simp [E.lits2, M]) (by simp [E.arOk]) (by simp [E.maxVar])
    (by simp [DomRH, TermRH, TermH, RootV, uB, ΦRF, rowsSem2, ctruth, sem, sem2, envOf, arith, arithInt, cmpSem, CmpOp.holds, clamp, M])
  have e : sem2 (ΦRF uB 3) (fun _ => some 0) (.call1 0 (.lit 1)) = none := by decide +kernel
  rw [e] at h; exact h

end SignLink

#print axioms SignLink.compileT_designer
#print axioms SignLink.sum5
#print axioms SignLink.even4
#print axioms SignLink.u1
