import SirZLoopI
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (9): 複数の呼び先(SirZLoopJ)

`toLC` は呼びを全部 `call 0` に写していた。ここでは呼び先の番地から呼び先の番号 `idOf` を引く `toLCa` に替え、呼び先ごとに別の神託 `κ id` を使えるようにする。
-/
namespace SirZBody

/-- `j` 番目の命令を写す。`bl t` は呼び先の絶対番地 `a + j + t` から番号を引く -/
def toLCa (idOf : Nat → Nat) (a j : Nat) : I2 → Option LC
  | .base i => some (.ic (.base i))
  | .bl t => some (.ic (.call (idOf (Int.toNat (Int.ofNat (a + j) + t)))))
  | .bk t => some (.back t)
  | _ => none

def toLCs (idOf : Nat → Nat) (a : Nat) (c : Array I2) : Option (Array LC) :=
  ((List.range c.size).mapM (fun j => (c[j]?).bind (toLCa idOf a j))).map List.toArray

theorem list_mapM_range {β : Type} (g : Nat → Option β) : ∀ (ls : List Nat) (q : List β), ls.mapM g = some q →
    ls.length = q.length ∧ ∀ i (h1 : i < ls.length) (h2 : i < q.length), g ls[i] = some q[i] := by
  intro ls
  induction ls with
  | nil => intro q h; simp [List.mapM_nil] at h; subst h; simp
  | cons x xs ih =>
    intro q h
    simp only [List.mapM_cons] at h
    cases hx : g x with
    | none => rw [hx] at h; simp at h
    | some y =>
      rw [hx] at h
      cases hxs : xs.mapM g with
      | none => rw [hxs] at h; simp at h
      | some ys =>
        rw [hxs] at h; simp at h; subst h
        obtain ⟨hl, hj⟩ := ih ys hxs
        refine ⟨by simp [hl], ?_⟩
        intro i h1 h2
        cases i with
        | zero => simpa using hx
        | succ i => simpa using hj i (by simpa using h1) (by simpa using h2)

/-- 本体の出力 `c` を `toLCs` で写した `q` は、`c` が `P2` の `a` 番地からに載っていれば `EmbedL P2 a q` -/
theorem embedL_of_toLCs (idOf : Nat → Nat) (P2 c : Array I2) (a : Nat) (q : Array LC) (h : toLCs idOf a c = some q)
    (hG : ∀ (k : Nat) (x : I2), c[k]? = some x → P2[a + k]? = some x) : EmbedL P2 a q := by
  unfold toLCs at h
  cases hq : (List.range c.size).mapM (fun j => (c[j]?).bind (toLCa idOf a j)) with
  | none => rw [hq] at h; simp at h
  | some q0 =>
    rw [hq] at h
    simp at h
    subst h
    obtain ⟨hl, hj⟩ := list_mapM_range _ _ q0 hq
    intro j hj'
    have hjq : j < q0.length := by simpa using hj'
    have hl' : c.size = q0.length := by simpa using hl
    have hjc : j < (List.range c.size).length := by simp; omega
    have hcs : j < c.size := by omega
    have e := hj j hjc hjq
    have hrj : (List.range c.size)[j] = j := by simp
    rw [hrj] at e
    have hpj : (q0.toArray)[j] = q0[j] := by simp
    rw [hpj]
    have hcj : c[j]? = some c[j] := by simp
    have hP := hG j _ hcj
    rw [hcj] at e
    simp only [Option.bind_some] at e
    cases hq' : c[j] with
    | base i =>
      rw [hq'] at e hP
      simp [toLCa] at e
      rw [← e]; exact hP
    | bl t =>
      rw [hq'] at e hP
      simp [toLCa] at e
      rw [← e]; exact ⟨t, hP⟩
    | bk t =>
      rw [hq'] at e hP
      simp [toLCa] at e
      rw [← e]; exact hP
    | _ => rw [hq'] at e; simp [toLCa] at e

/-- `loop_real_chk` の、本体の写しを `EmbedL` で直接受ける版(呼び先ごとに別の番号を使える) -/
theorem loop_real_chk' (κ : Nat → FSt → SirZAsm.W) (ar : Nat → Nat) (h8 : ∀ id, ar id ≤ 8) (hκ : ArgDepA ar κ)
    (P2 : Array I2) (a : Nat) (q : Array LC) (hE : EmbedL P2 a q) (hF : fwdbL q = true) (s0 : St)
    (hcall : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Steps2 P2 s0 s → s.pc = a + j →
      ∃ s'', Steps2 P2 (step2 (.bl t) s) s'' ∧ s''.pc = a + j + 1 ∧ s''.r 0 = κ id (liftF s) ∧ s''.m = s.m)
    (hav : ∀ j (h : j < q.size) id t, q[j] = .ic (.call id) → P2[a + j]? = some (.bl t) → ∀ s : St, Steps2 P2 s0 s → s.pc = a + j →
      ∀ s'', Steps2 P2 (step2 (.bl t) s) s'' → s''.pc = a + j + 1 →
      ∀ u, Steps2 P2 (step2 (.bl t) s) u → Steps2 P2 u s'' → u.pc = a + q.size → u = s'')
    (hS : Stable P2 (a + q.size))
    (P : List Item) (hlab : labOKbL P q = true) (D : List (List RL)) (hD : dacbL ar q D = true) (hD0 : RL.r 0 ∈ D.getD q.size [])
    (hs0 : s0.pc = a) (v : SirZAsm.W) (s' : St) (hreal : Steps2 P2 s0 s' ∧ s'.pc = a + q.size ∧ s'.r 0 = v)
    (f : FSt) (hrel : RelX (relS a s0) f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK κ P f g ∧ g.r 0 = v :=
  real_loop_returns_reach κ ar h8 hκ P2 a q hE (fwdbL_sound q hF) s0
    (callContractL_of_steps2 _ κ P2 a q hcall hav) hS P (labOKbL_sound P q hlab) D (dacbL_sound ar q D hD) hD0 hs0 v s' hreal f hrel hf0

end SirZBody
