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


theorem Path.step_here {P : Array I2} {n : Nat} {c : St} (hn : c.pc ≠ n) (hlt : c.pc < P.size) :
    Path P n c (step2 P[c.pc] c) := Path.go c _ hn hlt (Path.here _)

/-- **`Path` 版の到達可能性で言い直した本体の橋**: `Inv` は「入口 `s0` から本体の終わりの手前まで、最初に着く道で着く状態」。
`Stable` は要らない(後戻りしないことは `no_back` が受け持つ)。 -/
theorem real_call_body_returns_path (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (hF : Fwd p) (s0 : St)
    (hC : CallContract (fun c => Path P2 p.size s0 c) κ P2 p)
    (P : List Item) (hlab : LabOKC P p) (D : List (List RL)) (hD : DAC ar p D) (hD0 : RL.r 0 ∈ D.getD p.size [])
    (hs0 : s0.pc = 0) (v : SirZAsm.W) (s' : St) (hreal : Path P2 p.size s0 s' ∧ s'.pc = p.size ∧ s'.r 0 = v)
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v := by
  refine real_call_body_returns κ ar h8 hκ (fun c => Path P2 p.size s0 c) P2 p hE hF hC ?_ ?_ P hlab D hD hD0 s0
    (Path.here s0) hs0 v s' hreal f hrel hf0
  · intro c x hlt hq hI
    have hEj := hE c.pc hlt
    have hx : p[c.pc] = IC.base x := (Array.getElem?_eq_some_iff.mp hq).2
    rw [hx] at hEj
    simp only at hEj
    have hsz : c.pc < P2.size := (Array.getElem?_eq_some_iff.mp hEj).1
    have hg : P2[c.pc] = .base x := (Array.getElem?_eq_some_iff.mp hEj).2
    have := Path.step_here (P := P2) (n := p.size) (c := c) (by omega) hsz
    rw [hg] at this
    exact hI.trans (by omega) this
  · intro c c'' id t hlt hq ht hI hp _ _ _
    have hsz : c.pc < P2.size := (Array.getElem?_eq_some_iff.mp ht).1
    have hg : P2[c.pc] = .bl t := (Array.getElem?_eq_some_iff.mp ht).2
    have h1 : Path P2 p.size c c'' := by
      have := Path.go c c'' (n := p.size) (by omega) hsz (by rw [hg]; exact hp)
      exact this
    exact hI.trans (by omega) h1


/-- **呼び点ごとの仮定から、`Path` 版の到達可能性の `CallContract`**: `StableR` の代わりに `no_back` の結論(`hnb`)を使う -/
theorem callContract_pathreach (Φ : Nat → List (Option Int) → Option Int) (ar : Nat → Nat)
    (P2 : Array I2) (p : Array IC) (s0 : St)
    (hnb : ∀ a b : St, Path P2 p.size s0 a → a.pc < p.size → Path P2 p.size a b → b.pc < p.size →
      a.pc ≤ b.pc ∧ (a.pc = b.pc → a = b))
    (hsite : ∀ j (h : j < p.size) id t, p[j] = .call id → P2[j]? = some (.bl t) →
      ∃ vs : List (Option Int), vs.length = ar id ∧ (∀ v ∈ vs, InR v) ∧
        (∃ sa, Path P2 p.size s0 sa ∧ sa.pc = j ∧ ∀ k, k < ar id → sa.r k = encode (vs.getD k none)) ∧
        ∀ s : St, s.pc = j → (∀ k, k < ar id → s.r k = encode (vs.getD k none)) →
          ∃ s'', Path P2 p.size (step2 (.bl t) s) s'' ∧ s''.pc = j + 1 ∧ s''.r 0 = encode (Φ id vs) ∧
            s''.m = s.m) :
    CallContract (fun c => Path P2 p.size s0 c) (kapPhi Φ ar) P2 p := by
  intro j h id t hx ht s hI hpc
  obtain ⟨vs, hlen, hR, ⟨sa, hsa, hsaj, hsav⟩, hcal⟩ := hsite j h id t hx ht
  have hv := reach_args_path (Inv := fun c => Path P2 p.size s0 c) (vals := fun k => encode (vs.getD k none))
    (hnb := hnb) h hsa hsaj hsa (fun c hc => hc) hsav s hI hpc
  obtain ⟨s'', h1, h2, h3, h4⟩ := hcal s hpc hv
  refine ⟨s'', h1, h2, ?_, h4⟩
  rw [h3]
  unfold kapPhi
  congr 1
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    have hkv : k < vs.length := hk1
    have hk : k < ar id := by omega
    have : (liftF s).r k = s.r k := rfl
    rw [this, hv k hk]
    have hg : vs.getD k none = vs[k] := by simp [List.getD, hkv]
    rw [hg, decode_encode _ (hR _ (List.getElem_mem hkv))]

end SirZBody
