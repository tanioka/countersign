import SirZLoopD
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (4): 呼びの契約を `Steps2` から作る(SirZLoopE)

`loop_ok` などの `hcall`(呼び先は `Steps2` で戻る)から `CallContractL`(`PathK` 版)を作る。
差は「道が終わり `n = a + |q|` に途中で着かない」こと(`hav`)で、これが自分への非末尾呼びを除く仮定になる。
-/
namespace SirZBody

/-- `Steps2` の道が途中で `n` 番地に着かない(着くのは終点だけ)なら、`PathK` の道になる -/
theorem pathK_of_steps2_avoid {P2 : Array I2} {n : Nat} {s t : St} (h : Steps2 P2 s t)
    (H : ∀ u, Steps2 P2 s u → Steps2 P2 u t → u.pc = n → u = t) : ∃ k, PathK P2 n k s t := by
  induction h with
  | refl s => exact ⟨0, PathK.here s⟩
  | step s s2 hlt rest ih =>
    by_cases hs : s.pc = n
    · have := H s (Steps2.refl s) (Steps2.step s s2 hlt rest) hs
      subst this
      exact ⟨0, PathK.here _⟩
    · obtain ⟨k, hk⟩ := ih (fun u h1 h2 hu => H u (Steps2.step s u hlt h1) h2 hu)
      exact ⟨k + 1, PathK.go k s s2 hs hlt hk⟩

/-- **呼びの契約(`Steps2` 版 → `PathK` 版)**: 各呼びで、呼び先が `Steps2` で `x0 = κ`・枠不変で戻り先に戻り、
その道が終わり `a + |q|` に途中で着かないなら `CallContractL` -/
theorem callContractL_of_steps2 (Inv : St → Prop) (κ : Nat → FSt → SirZAsm.W) (P2 : Array I2) (a : Nat) (q : Array LC)
    (hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Inv s → s.pc = a + j →
      ∃ s'', Steps2 P2 (step2 (.bl t) s) s'' ∧ s''.pc = a + j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m)
    (hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Inv s → s.pc = a + j →
      ∀ s'', Steps2 P2 (step2 (.bl t) s) s'' → s''.pc = a + j + 1 →
      ∀ u, Steps2 P2 (step2 (.bl t) s) u → Steps2 P2 u s'' → u.pc = a + q.size → u = s'') :
    CallContractL Inv κ P2 a q := by
  intro j h id t hq hP s hI hpc
  obtain ⟨s'', h1, h2, h3, h4⟩ := hcall j h id t hq hP s hI hpc
  obtain ⟨m, hm⟩ := pathK_of_steps2_avoid h1 (hav j h id t hq hP s hI hpc s'' h1 h2)
  exact ⟨m, s'', hm, h2, h3, h4⟩

end SirZBody
