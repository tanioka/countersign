/-
  冷たい道を関数の後ろに置いた実の配置(今の処理系 sign_asm.py の出力)が、`SirZT` の模型(`b.vs` を `I.bvsC` の 1 歩とする)と同じに動く。

  模型の命令列 `p`(`I2` の列。関数の全体でもよい)の `i` 番が `I.bvsC` なら、実の命令列 `q` は
    * `i` 番に `b.vs`(`I.bc Cond.vs (c i - i)`。`c i` は冷たい道の置き場)
    * `c i` 番から(最小値の見張りの後)`adrp x12, _sign_iovf; mov x13, #1; str x13, [..]; movz x0, #0x8000, lsl #48; b 戻り`
      (戻り = `i + 2`。後ろ向きの `I2.bk (c i + 5 - (i + 2))`)。冷たい道の頭には、Int の最小値の見張り `I.minG` がある(2026-12-24)
  を持ち、ほかの番(`p.size` より前)は `p` と同じ。冷たい道は `p.size` 以降に置く。どこに置くか(`c`)は問わない
  (今の処理系はテンプレートごとに出てきた順に詰める)。実の出力がこの形かは sirzt_gen.py と test_sirzt_lean.py が確かめる。

  定理 `lower_steps`: 模型の道 `Steps2 p s t` は、そのまま実の道 `Steps2 q s t` になる(着く状態は同じ。溢れた印・x12・x13 まで)。
  これで、`SirZT` の定理(`compileS_ok`・`fcode_ok` など、模型の道について言う物)は、冷たい道を後ろに置いた実の配置でも成り立つ。
-/
import SirZT

namespace SirZTOut
open SirZT

/-- 実の配置 `q` が、模型 `p` と冷たい道の置き場 `c` に合う -/
structure Lowered (p q : Array I2) (c : Nat → Nat) : Prop where
  same : ∀ i (hi : i < p.size), p[i] ≠ I2.base I.bvsC → ∃ h : i < q.size, q[i] = p[i]
  site : ∀ i (hi : i < p.size), p[i] = I2.base I.bvsC →
    p.size ≤ c i ∧
    q[i]? = some (I2.base (I.bc Cond.vs (c i - i))) ∧
    q[c i]? = some (I2.base I.minG) ∧
    q[c i + 1]? = some (I2.base I.adrpI) ∧ q[c i + 2]? = some (I2.base (I.movi 13 1)) ∧ q[c i + 3]? = some (I2.base I.strF) ∧
    q[c i + 4]? = some (I2.base (I.movz 0)) ∧ q[c i + 5]? = some (I2.bk (c i + 5 - (i + 2)))

theorem go? {q : Array I2} {s s2 : St} (i : I2) (h : q[s.pc]? = some i) (h2 : Steps2 q (step2 i s) s2) : Steps2 q s s2 := by
  have hlt : s.pc < q.size := by
    cases Nat.lt_or_ge s.pc q.size with
    | inl h => exact h
    | inr h' => simp [Array.getElem?_eq_none h'] at h
  refine Steps2.step s s2 hlt ?_
  have : q[s.pc] = i := by simpa [Array.getElem?_eq_getElem hlt] using h
  rw [this]; exact h2

/-- 1 つの `b.vs`(V が立っている時): 実の配置では冷たい道を通る 7 歩(見張りを含む)、模型では 1 歩。着く状態は同じ -/
theorem cold_path {p q : Array I2} {c : Nat → Nat} (L : Lowered p q c) (s t : St) (hi : s.pc < p.size)
    (hb : p[s.pc] = I2.base I.bvsC) (hv : s.v = true) (ht : Steps2 q (step2 (I2.base I.bvsC) s) t) : Steps2 q s t := by
  obtain ⟨hc0, q0, qg, q1, q2, q3, q4, q5⟩ := L.site s.pc hi hb
  have e : s.pc + (c s.pc - s.pc) = c s.pc := by omega
  have hone : (BitVec.ofInt 64 1 != 0) = true := by decide
  refine go? _ q0 ?_
  simp only [step2, step, Cond.holds, hv, ite_true, e]
  refine go? _ (by simpa using qg) ?_
  refine go? _ (by simpa [step2, step, St.set] using q1) ?_
  refine go? _ (by simpa [step2, step, St.set] using q2) ?_
  refine go? _ (by simpa [step2, step, St.set] using q3) ?_
  refine go? _ (by simpa [step2, step, St.set] using q4) ?_
  refine go? _ (by simpa [step2, step, St.set] using q5) ?_
  have hst : step2 (I2.bk (c s.pc + 3 - s.pc))
      (step2 (I2.base (I.movz 0)) (step2 (I2.base I.strF) (step2 (I2.base (I.movi 13 1)) (step2 (I2.base I.adrpI)
        (step2 (I2.base I.minG) { s with v := true, pc := c s.pc }))))) = step2 (I2.base I.bvsC) s := by
    have hpc' : c s.pc + 1 + 1 + 1 + 1 + 1 - (c s.pc + 3 - s.pc) = s.pc + 2 := by omega
    simp only [step2, step, St.set, hv, ite_true, hone, hpc']
    congr 1
    funext k
    by_cases h0 : k = 0 <;> by_cases h12 : k = 12 <;> by_cases h13 : k = 13 <;> simp_all
  rw [hst]; exact ht

/-- 模型の道は、冷たい道を後ろに置いた実の配置でも道になる(着く状態は同じ) -/
theorem lower_steps {p q : Array I2} {c : Nat → Nat} (L : Lowered p q c) {s t : St} (h : Steps2 p s t) : Steps2 q s t := by
  induction h with
  | refl s => exact Steps2.refl s
  | step s s2 hlt hs ih =>
      by_cases hb : p[s.pc] = I2.base I.bvsC
      · rw [hb] at hs ih
        by_cases hv : s.v = true
        · exact cold_path L s s2 hlt hb hv ih
        · obtain ⟨_, q0, _⟩ := L.site s.pc hlt hb
          refine go? _ q0 ?_
          have hv' : s.v = false := by simpa using hv
          simpa [step2, step, Cond.holds, hv'] using ih
      · obtain ⟨hq, he⟩ := L.same s.pc hlt hb
        refine Steps2.step s s2 hq ?_
        rw [he]; exact ih

end SirZTOut

#print axioms SirZTOut.lower_steps
