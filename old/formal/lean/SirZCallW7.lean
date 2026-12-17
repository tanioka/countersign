import SirZCallW6
open SirZAsm SirZStkArg SirZBody

namespace SirZBody

/-- 式が呼ぶ関数の番号 -/
def callIds : SirZAsm.E → List Nat
  | .lit _ => [] | .var _ => [] | .neg e => callIds e
  | .op _ l r => callIds l ++ callIds r
  | .cmp _ l r => callIds l ++ callIds r
  | .call1 f x => f :: callIds x
  | .call2 f x y => f :: (callIds x ++ callIds y)
  | .anil => []
  | .acons a r => callIds a ++ callIds r
  | .callN f x => f :: callIds x

/-- 列 `c`(絶対位置 `a` から)のどの `bl t` も、`S` のどれかの関数 `f` の位置 `tgt f` を指す -/
def BlOK (tgt : Nat → Nat) (S : List Nat) (a : Nat) (c : Array I2) : Prop :=
  ∀ j t, c[j]? = some (I2.bl t) → ∃ f ∈ S, (Int.ofNat (a + j) + t).toNat = tgt f

theorem BlOK_base (tgt : Nat → Nat) (S : List Nat) (a : Nat) (c : Array SirZAsm.I) : BlOK tgt S a (c.map I2.base) := by
  intro j t h
  have : (c.map I2.base)[j]? = (c[j]?).map I2.base := by simp
  rw [this] at h
  cases hc : c[j]? <;> simp [hc] at h

theorem BlOK_append (tgt : Nat → Nat) (S : List Nat) (a : Nat) (A B : Array I2)
    (hA : BlOK tgt S a A) (hB : BlOK tgt S (a + A.size) B) : BlOK tgt S a (A ++ B) := by
  intro j t h
  by_cases hj : j < A.size
  · rw [Array.getElem?_append_left hj] at h
    exact hA j t h
  · have hj' : A.size ≤ j := by omega
    rw [Array.getElem?_append_right hj'] at h
    obtain ⟨f, hf, he⟩ := hB (j - A.size) t h
    refine ⟨f, hf, ?_⟩
    have : a + A.size + (j - A.size) = a + j := by omega
    rw [this] at he; exact he

theorem BlOK_mono (tgt : Nat → Nat) {S S' : List Nat} (h : ∀ f ∈ S, f ∈ S') {a : Nat} {c : Array I2}
    (hc : BlOK tgt S a c) : BlOK tgt S' a c := by
  intro j t hj
  obtain ⟨f, hf, he⟩ := hc j t hj
  exact ⟨f, h f hf, he⟩

theorem BlOK_single (tgt : Nat → Nat) (S : List Nat) (a : Nat) (t : Int) (f : Nat) (hf : f ∈ S)
    (ht : (Int.ofNat a + t).toNat = tgt f) : BlOK tgt S a #[I2.bl t] := by
  intro j t' h
  have hj : j = 0 := by
    by_cases h0 : j = 0
    · exact h0
    · rw [Array.getElem?_eq_none (by simp; omega)] at h; cases h
  subst hj
  simp at h
  subst h
  exact ⟨f, hf, by simpa using ht⟩


theorem BlOK_siteTail (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat)
    (as : List SirZAsm.E) (S : List Nat) (hf : f ∈ S) : BlOK tgt S a' (siteTail nov base tgt a' d f as) := by
  unfold siteTail
  refine BlOK_append _ _ _ _ _ (BlOK_append _ _ _ _ _ (BlOK_base _ _ _ _) ?_) ?_
  · apply BlOK_single _ _ _ _ f hf
    simp [Array.size_map]
    omega
  · split
    · intro j t h
      have : (#[I2.base (I.b 2), I2.base (I.movz 0)] : Array I2)[j]? = some (I2.bl t) := h
      have hj : j < 2 := by
        by_cases hh : j < 2
        · exact hh
        · rw [Array.getElem?_eq_none (by simp; omega)] at this; cases this
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp at h
    · intro j t h
      rw [Array.getElem?_eq_none (by simp)] at h; cases h


theorem BlOK_stkCode (tgt : Nat → Nat) (S : List Nat) (base L : Nat) (lt : Nat → Option Int) :
    ∀ (n a : Nat), BlOK tgt S a (stkCodeL base L lt n) := by
  intro n
  induction n with
  | zero => intro a; intro j t h; simp [stkCodeL] at h
  | succ n ih =>
    intro a
    simp only [stkCodeL]
    refine BlOK_append _ _ _ _ _ (ih a) ?_
    intro j t h
    by_cases hh : j < 2
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp at h
    · rw [Array.getElem?_eq_none (by simp; omega)] at h; cases h

theorem BlOK_alloca (tgt : Nat → Nat) (S : List Nat) (b : Nat) : BlOK tgt S b #[I2.alloca] := by
  intro j t h
  by_cases hh : j < 1
  · have : j = 0 := by omega
    subst this; simp at h
  · rw [Array.getElem?_eq_none (by simp; omega)] at h; cases h

theorem BlOK_siteTailS (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (base : Nat) (tgt : Nat → Nat) (a' d f : Nat)
    (as : List SirZAsm.E) (S : List Nat) (hf : f ∈ S) : BlOK tgt S a' (siteTailS nov base tgt a' d f as) := by
  unfold siteTailS
  refine BlOK_append _ _ _ _ _ (BlOK_append _ _ _ _ _ (BlOK_append _ _ _ _ _ (BlOK_append _ _ _ _ _
    (BlOK_append _ _ _ _ _ (BlOK_base _ _ _ _) (BlOK_alloca _ _ _)) (BlOK_stkCode _ _ _ _ _ _ _)) ?_)
    (BlOK_alloca _ _ _)) ?_
  · apply BlOK_single _ _ _ _ f hf
    simp [Array.size_map, stkCodeL_size]
    omega
  · split
    · intro j t h
      have : (#[I2.base (I.b 2), I2.base (I.movz 0)] : Array I2)[j]? = some (I2.bl t) := h
      have hj : j < 2 := by
        by_cases hh : j < 2
        · exact hh
        · rw [Array.getElem?_eq_none (by simp; omega)] at this; cases this
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp at h
    · intro j t h
      rw [Array.getElem?_eq_none (by simp)] at h; cases h

theorem BlOK_one (tgt : Nat → Nat) (S : List Nat) (a : Nat) (i : SirZAsm.I) : BlOK tgt S a #[I2.base i] := by
  intro j t h
  have hj : j = 0 := by
    by_cases h0 : j = 0
    · exact h0
    · rw [Array.getElem?_eq_none (by simp; omega)] at h; cases h
  subst hj; simp at h

theorem BlOK_empty (tgt : Nat → Nat) (S : List Nat) (a : Nat) : BlOK tgt S a #[] := by
  intro j t h; simp at h

theorem BlOK_cond (tgt : Nat → Nat) (S : List Nat) (a : Nat) (b : Bool) (A : Array I2) (hA : BlOK tgt S a A) :
    BlOK tgt S a (if b = true then #[] else A) := by
  split
  · exact BlOK_empty _ _ _
  · exact hA

theorem BlOK_push (tgt : Nat → Nat) (S : List Nat) (a : Nat) (A : Array I2) (i : SirZAsm.I) (hA : BlOK tgt S a A) :
    BlOK tgt S a (A.push (I2.base i)) := by
  have : A.push (I2.base i) = A ++ #[I2.base i] := by simp
  rw [this]
  exact BlOK_append _ _ _ _ _ hA (BlOK_one _ _ _ _)

theorem BlOK_both (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (base : Nat) (tgt : Nat → Nat) (e : SirZAsm.E) :
    (∀ a d, BlOK tgt (callIds e) a (compileS2 nov base tgt a d e)) ∧
    ((∀ a d, BlOK tgt (callIds e) a (compileArgs nov base tgt a d e)) ∧
      (∀ i a d, BlOK tgt (callIds e) a (compileArgsS nov base tgt i a d e))) := by
  induction e with
  | lit n =>
    refine ⟨?_, ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩⟩
    intro a d; simp only [compileS2]; exact BlOK_one _ _ _ _
  | var k =>
    refine ⟨?_, ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩⟩
    intro a d; simp only [compileS2]; exact BlOK_one _ _ _ _
  | neg e ih =>
    refine ⟨?_, ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩⟩
    replace ih := ih.1
    intro a d
    match e, ih with
    | .lit n, _ => simp only [compileS2]; exact BlOK_one _ _ _ _
    | .var k, ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
    | .neg e', ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
    | .op o l r, ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
    | .cmp c l r, ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
    | .call1 f x, ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
    | .call2 f x y, ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
    | .anil, ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
    | .acons x y, ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
    | .callN f x, ih => simp only [compileS2]; exact BlOK_append _ _ _ _ _ (ih a d) (BlOK_base _ _ _ _)
  | cmp c l r ihl ihr =>
    refine ⟨?_, ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩⟩
    replace ihl := ihl.1
    replace ihr := ihr.1
    intro a d
    simp only [compileS2]
    refine BlOK_append _ _ _ _ _ (BlOK_append _ _ _ _ _ ?_ ?_) (BlOK_base _ _ _ _)
    · apply BlOK_cond
      refine BlOK_append _ _ _ _ _ (BlOK_mono _ ?_ (ihl a d)) (BlOK_one _ _ _ _)
      intro f hf; simp [callIds, hf]
    · apply BlOK_cond
      refine BlOK_append _ _ _ _ _ (BlOK_mono _ ?_ (ihr _ _)) (BlOK_one _ _ _ _)
      intro f hf; simp [callIds, hf]
  | op o l r ihl ihr =>
    refine ⟨?_, ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩⟩
    replace ihl := ihl.1
    replace ihr := ihr.1
    intro a d
    have hl : ∀ f ∈ callIds l, f ∈ callIds (SirZAsm.E.op o l r) := by intro f hf; simp [callIds, hf]
    have hr : ∀ f ∈ callIds r, f ∈ callIds (SirZAsm.E.op o l r) := by intro f hf; simp [callIds, hf]
    simp only [compileS2]
    split
    · exact BlOK_append _ _ _ _ _ (BlOK_mono _ hl (ihl a d)) (BlOK_base _ _ _ _)
    · rw [Array.append_assoc, Array.append_assoc]
      refine BlOK_append _ _ _ _ _ (BlOK_mono _ hl (ihl a d)) ?_
      refine BlOK_append _ _ _ _ _ (BlOK_one _ _ _ _) ?_
      refine BlOK_append _ _ _ _ _ (BlOK_mono _ hr (ihr _ _)) (BlOK_base _ _ _ _)
  | call1 f x ih =>
    refine ⟨?_, ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩⟩
    replace ih := ih.1
    intro a d
    simp only [compileS2]
    refine BlOK_append _ _ _ _ _ ?_ (BlOK_siteTail _ _ _ _ _ _ _ _ (by simp [callIds]))
    apply BlOK_cond
    exact BlOK_append _ _ _ _ _ (BlOK_mono _ (by intro g hg; simp [callIds, hg]) (ih a d)) (BlOK_one _ _ _ _)
  | call2 f x y ihx ihy =>
    refine ⟨?_, ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩⟩
    replace ihx := ihx.1
    replace ihy := ihy.1
    intro a d
    have hf : f ∈ callIds (SirZAsm.E.call2 f x y) := by simp [callIds]
    have hx : ∀ g ∈ callIds x, g ∈ callIds (SirZAsm.E.call2 f x y) := by intro g hg; simp [callIds, hg]
    have hy : ∀ g ∈ callIds y, g ∈ callIds (SirZAsm.E.call2 f x y) := by intro g hg; simp [callIds, hg]
    simp only [compileS2]
    rw [Array.append_assoc]
    refine BlOK_append _ _ _ _ _ ?_ (BlOK_append _ _ _ _ _ ?_ (BlOK_siteTail nov base tgt _ d f [x, y] _ hf))
    · apply BlOK_cond
      exact BlOK_append _ _ _ _ _ (BlOK_mono _ hx (ihx a d)) (BlOK_one _ _ _ _)
    · apply BlOK_cond
      exact BlOK_append _ _ _ _ _ (BlOK_mono _ hy (ihy _ _)) (BlOK_one _ _ _ _)
  | anil =>
    refine ⟨fun a d => ?_, ?_⟩
    · simp only [compileS2]; exact BlOK_one _ _ _ _
    · exact ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩
  | acons x r ihx ihr =>
    refine ⟨fun a d => ?_, ?_⟩
    · simp only [compileS2]; exact BlOK_one _ _ _ _
    · refine ⟨fun a d => ?_, fun i a d => ?_⟩
      · simp only [compileArgs]
        refine BlOK_append _ _ _ _ _ ?_ (BlOK_mono _ (by intro g hg; simp [callIds, hg]) (ihr.2.1 _ _))
        apply BlOK_cond
        exact BlOK_append _ _ _ _ _ (BlOK_mono _ (by intro g hg; simp [callIds, hg]) (ihx.1 a d)) (BlOK_one _ _ _ _)
      · simp only [compileArgsS]
        refine BlOK_append _ _ _ _ _ ?_ (BlOK_mono _ (by intro g hg; simp [callIds, hg]) (ihr.2.2 _ _ _))
        apply BlOK_cond
        exact BlOK_append _ _ _ _ _ (BlOK_mono _ (by intro g hg; simp [callIds, hg]) (ihx.1 a d)) (BlOK_one _ _ _ _)
  | callN f x ih =>
    refine ⟨fun a d => ?_, ?_⟩
    · simp only [compileS2]
      by_cases h : x.argList.length ≤ 8
      · simp only [h, if_true]
        exact BlOK_append _ _ _ _ _ (BlOK_mono _ (by intro g hg; simp [callIds, hg]) (ih.2.1 a d))
          (BlOK_siteTail nov base tgt _ d f _ _ (by simp [callIds]))
      · simp only [h, if_false]
        exact BlOK_append _ _ _ _ _ (BlOK_mono _ (by intro g hg; simp [callIds, hg]) (ih.2.2 0 a d))
          (BlOK_siteTailS nov base tgt _ d f _ _ (by simp [callIds]))
    · exact ⟨fun a d => by simp only [compileArgs]; exact BlOK_empty _ _ _, fun i a d => by simp only [compileArgsS]; exact BlOK_empty _ _ _⟩

theorem BlOK_compileS2 (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (base : Nat) (tgt : Nat → Nat) (e : SirZAsm.E) :
    ∀ a d, BlOK tgt (callIds e) a (compileS2 nov base tgt a d e) := (BlOK_both nov base tgt e).1

/-- `p = c.mapM toIC` の要素 `p[j] = call id` なら、`c[j]` は `bl _` -/
theorem mapM_call_src (c : Array I2) (p : Array IC) (h : c.mapM toIC = some p) (j id : Nat)
    (hj : p[j]? = some (IC.call id)) : ∃ t, c[j]? = some (I2.bl t) := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hq : c.toList.mapM toIC with
  | none => rw [hq] at h; simp at h
  | some q =>
    rw [hq] at h
    simp at h
    subst h
    obtain ⟨hl, hjj⟩ := list_mapM_toIC c.toList q hq
    have hjq : j < q.length := by
      have := (Array.getElem?_eq_some_iff.mp hj).1
      simpa using this
    have hjc : j < c.toList.length := by omega
    have e := hjj j hjc hjq
    have hc : c.toList[j] = c[j]'(by simpa using hjc) := by simp
    rw [hc] at e
    have hqj : q[j] = IC.call id := by
      have : (q.toArray)[j]? = some q[j] := by simp
      rw [this] at hj; exact Option.some.inj hj
    rw [hqj] at e
    have hcj : c[j]? = some (c[j]'(by simpa using hjc)) := by simp
    cases hq' : c[j]'(by simpa using hjc) with
    | base i => rw [hq'] at e; simp [toIC] at e
    | bl t => exact ⟨t, by rw [hcj, hq']⟩
    | _ => rw [hq'] at e; simp [toIC] at e

/-- **`hmap` を作り方から出す**: 主の式 `e` が呼ぶのが関数 0 だけなら、`compileS2` の出力 `c`(絶対位置 0 から)を `P2` に置き、
`p = c.mapM toIC` としたとき、どの `call` の飛び先も `tgt 0`(`toIC` は `bl` をすべて `call 0` に写す)。 -/
theorem hmap_of_compileS2 (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (base : Nat) (tgt : Nat → Nat) (d : Nat)
    (e : SirZAsm.E) (he : ∀ f ∈ callIds e, f = 0) (P2 : Array I2) (p : Array IC)
    (hp : (compileS2 nov base tgt 0 d e).mapM toIC = some p)
    (hG : ∀ (k : Nat) (x : I2), (compileS2 nov base tgt 0 d e)[k]? = some x → P2[0 + k]? = some x) :
    ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id := by
  intro j id t h1 h2
  have hid : id = 0 := by
    have hp' := hp
    rw [Array.mapM_eq_mapM_toList] at hp'
    cases hq : (compileS2 nov base tgt 0 d e).toList.mapM toIC with
    | none => rw [hq] at hp'; simp at hp'
    | some q =>
      rw [hq] at hp'; simp at hp'; subst hp'
      obtain ⟨hl, hjj⟩ := list_mapM_toIC _ q hq
      have hjq : j < q.length := by have := (Array.getElem?_eq_some_iff.mp h1).1; simpa using this
      have hjc : j < (compileS2 nov base tgt 0 d e).toList.length := by omega
      have e1 := hjj j hjc hjq
      have hqj : q[j] = IC.call id := by
        have : (q.toArray)[j]? = some q[j] := by simp
        rw [this] at h1; exact Option.some.inj h1
      rw [hqj] at e1
      cases hq' : (compileS2 nov base tgt 0 d e).toList[j] with
      | bl t' => rw [hq'] at e1; simp [toIC] at e1; exact e1.symm
      | base i => rw [hq'] at e1; simp [toIC] at e1
      | _ => rw [hq'] at e1; simp [toIC] at e1
  obtain ⟨t', hc⟩ := mapM_call_src _ p hp j id h1
  have hP := hG j _ hc
  rw [Nat.zero_add, h2] at hP
  have : t = t' := by injection hP with hh; injection hh with hh'
  subst this
  obtain ⟨f, hf, hft⟩ := BlOK_compileS2 nov base tgt e 0 d j t hc
  rw [he f hf] at hft
  rw [hid]
  simpa using hft

end SirZBody
