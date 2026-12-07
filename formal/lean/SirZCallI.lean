import SirZCallH
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# 本体の中では後戻りしない(`StableR` の元)

前向きの分岐だけの本体 `p` と、範囲 `[p.size+1, hi)` の中で走って `j+1` に戻る呼び先の下で、
本体の終わりに着くまでの道(`Path`)の上で、本体の中の位置は戻らない: 同じ位置に着くなら同じ状態。
-/
namespace SirZBody

/-- 走りの範囲 `[lo, hi)` の中で `a` に着く走りと、同じ状態から出る道は、範囲の中にいるか、`a` の先で続く -/
theorem RunIn.cmp {P : Array I2} {lo hi n : Nat} {a b : St} (h : RunIn P lo hi a b) :
    ∀ x, Path P n a x → (lo ≤ x.pc ∧ x.pc < hi) ∨ Path P n b x := by
  induction h with
  | refl s => intro x hx; exact Or.inr hx
  | step s t h1 h2 hlt _ ih =>
    intro x hx
    cases hx with
    | here => exact Or.inl ⟨h1, h2⟩
    | go _ _ hn hlt' hx' => exact ih x hx'

theorem no_back {Inv : St → Prop} (P2 : Array I2) (p : Array IC) (hi : Nat) (hE : Embed P2 p) (hF : Fwd p)
    (hX : ∀ c : St, Inv c → ∀ id t, c.pc < p.size → p[c.pc]? = some (IC.call id) → P2[c.pc]? = some (I2.bl t) →
      ∃ s'', RunIn P2 (p.size + 1) hi (step2 (.bl t) c) s'' ∧ s''.pc = c.pc + 1 ∧ Inv s'')
    (hIB : ∀ (c : St) x, c.pc < p.size → p[c.pc]? = some (IC.base x) → Inv c → Inv (step x c)) :
    ∀ k (c : St), p.size - c.pc ≤ k → Inv c → c.pc < p.size → ∀ t, Path P2 p.size c t → t.pc < p.size →
      c.pc ≤ t.pc ∧ (c.pc = t.pc → c = t) := by
  intro k
  induction k with
  | zero => intro c hk _ hc; omega
  | succ k ih =>
    intro s hk hI hs t hp ht
    cases hp with
    | here => exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | go _ _ hn hsz hp' =>
      have hEj := hE s.pc hs
      have hFj := hF s.pc hs
      have hq : ∀ x, p[s.pc] = x → p[s.pc]? = some x := fun x hx => by simp [hs, hx]
      generalize hx : p[s.pc] = x at hEj hFj
      cases x with
      | base x =>
        simp only at hEj hFj
        have hpc := step_pc_fwd (s := s) x p.size (by cases x <;> simp_all) hs
        have hget : P2[s.pc] = .base x := (Array.getElem?_eq_some_iff.mp hEj).2
        have hu : (step2 (.base x) s).pc = (step x s).pc := rfl
        rw [hget] at hp'
        by_cases hlt : (step2 (.base x) s).pc < p.size
        · have := ih (step2 (.base x) s) (by omega) (hIB s x hs (hq _ hx) hI) hlt t hp' ht
          exact ⟨by omega, fun h => by omega⟩
        · cases hp' with
          | here => omega
          | go _ _ hn' _ _ => omega
      | call id =>
        simp only at hEj hFj
        obtain ⟨t0, ht0⟩ := hEj
        have hget : P2[s.pc] = .bl t0 := (Array.getElem?_eq_some_iff.mp ht0).2
        obtain ⟨s'', hR, hp2, hI2⟩ := hX s hI id t0 hs (hq _ hx) ht0
        rw [hget] at hp'
        rcases hR.cmp (n := p.size) t hp' with hin | hp3
        · omega
        · by_cases hlt : s''.pc < p.size
          · have := ih s'' (by omega) hI2 hlt t hp3 ht
            exact ⟨by omega, fun h => by omega⟩
          · cases hp3 with
            | here => omega
            | go _ _ hn' _ _ => omega


/-- 同じ状態から出る 2 つの道は、一方が他方の先 -/
theorem Path.cmp {P : Array I2} {n : Nat} {s a b : St} (h1 : Path P n s a) (h2 : Path P n s b) :
    Path P n a b ∨ Path P n b a := by
  induction h1 generalizing b with
  | here _ => exact Or.inl h2
  | go s a hn hlt h' ih =>
    cases h2 with
    | here => exact Or.inr (Path.go s a hn hlt h')
    | go _ _ _ _ h2' => exact ih h2'

/-- 後戻りしない本体(`no_back` の結論)では、入口から着く道の上で位置 `j` にいる状態は 1 つだけ。
だから、引数を作るコードが位置 `j` に着いた状態(`sa`)で引数が `vals` なら、位置 `j` に着くどの状態でも引数は `vals` -/
theorem reach_args_path {P2 : Array I2} {n : Nat} {Inv : St → Prop} {s0 sa : St} {j K : Nat} {vals : Nat → SirZAsm.W}
    (hnb : ∀ a b : St, Inv a → a.pc < n → Path P2 n a b → b.pc < n → a.pc ≤ b.pc ∧ (a.pc = b.pc → a = b))
    (hj : j < n) (hsa : Path P2 n s0 sa) (hsaj : sa.pc = j) (hIsa : Inv sa) (hIc : ∀ c, Path P2 n s0 c → Inv c)
    (hv : ∀ k, k < K → sa.r k = vals k) :
    ∀ c, Path P2 n s0 c → c.pc = j → ∀ k, k < K → c.r k = vals k := by
  intro c hc hcj k hk
  have heq : sa = c := by
    rcases hsa.cmp hc with h | h
    · exact ((hnb sa c hIsa (by omega) h (by omega)).2 (by omega))
    · exact ((hnb c sa (hIc c hc) (by omega) h (by omega)).2 (by omega)).symm
  subst heq
  exact hv k hk

end SirZBody
