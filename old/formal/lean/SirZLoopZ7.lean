import SirZLoopY
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# ループ形の橋 (28): 呼び先がループ形(後ろ向き分岐を持つ)の別の関数(SirZLoopZ7)

呼び元 `g x = if x ≤ 0 then 0 else g ((x - 1) + h (x - 1))`(`SirZLoopY` の `g` の内側の自分への呼びを別の関数 `h` に替えたもの)が呼ぶ
`h x = if x ≤ 0 then 0 else h (x - 1)`(呼びを持たないループ。コンパイラ模型の出力 `fcodeG 1 (loopCode …)`)を、実機の別の関数として 55 番地に置く。
-/
namespace SirZBody

/-- `selftail_fn_ok_deep` の止まる番地を一般にした版で、呼びを持たない関数(`Dom` が空)用。止まる番地 `e` は枠の `enter`・`ret` の後ろでなければ何でもよい -/
theorem loopfn_deep (nov : AOp → SirZAsm.E → SirZAsm.E → Bool) (Φ : Nat → List (Option Int) → Option Int)
    (hΦ : ∀ f vs, (∀ v ∈ vs, InR v) → InR (Φ f vs))
    (hnov1 : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem2 Φ ρ l = some a → sem2 Φ ρ r = some b → ∃ z, arithInt o a b = some z)
    (tgt ar : Nat → Nat) (P : Array I2)
    (c : Cn) (v : SirZAsm.E) (as : List SirZAsm.E)
    (hc : c.lits) (hcv : c.maxVar ≤ as.length)
    (hv : v.lits2 ∧ v.arOk ar ∧ v.maxVar ≤ as.length) (has : ∀ x ∈ as, x.lits2 ∧ x.arOk ar ∧ x.maxVar ≤ as.length)
    (a : Nat)
    (hP : ∀ k x, (fcodeG as.length (loopCode nov tgt c v as (a + 1 + as.length)))[k]? = some x → P[a + k]? = some x)
    (e : Nat) (he0 : e ≠ a) (he1 : e ≠ a + ((1 + as.length) + (loopCode nov tgt c v as (a + 1 + as.length)).size + 1)) :
    ∀ k (vs : List (Option Int)) (s : St), s.pc = a → vs.length = as.length → (∀ w ∈ vs, ∃ z, w = some z) →
      (∀ w ∈ vs, InR w) → (∀ j (h : j < vs.length), s.r j = encode vs[j]) →
      LDom Φ (fun _ _ => False) c v as k (envOf vs) →
      ∃ s' m, PathS P (StopLen e s.stk.length) m s s' ∧
        s'.pc = s.lr ∧ s'.r 0 = encode (LΦ Φ c v as k (envOf vs)) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  intro k vs s hs hlen hall hin hreg hD
  refine fcodeG_ok_at_deepL as.length _ P a hP (envOf vs) (LΦ Φ c v as k (envOf vs)) e he0 he1 s hs ?_ ?_
  · intro j hj
    have hj' : j < vs.length := by omega
    obtain ⟨z, hz⟩ := hall vs[j] (List.getElem_mem hj')
    have : envOf vs j = vs[j] := by simp [envOf, List.getElem?_eq_getElem hj', hz]
    rw [this]; exact hreg j hj'
  · intro sb hsb hstk hm hGB
    obtain ⟨u, hu, pu, ru, ku⟩ := loop_ok_deep nov Φ (fun _ _ => False) (StopLen e s.stk.length)
      hΦ hnov1 hnov tgt ar P (fun f vs s0 hpc hl ha hin hreg hns hdm => hdm.elim) c v as hc hcv hv has (a + 1 + as.length) hGB
      k (envOf vs) (envOf_inR_gen vs hin) (envOf_some vs) sb hD (by omega)
      (fun w hw h => by have := h.2; rw [hw, hstk] at this; simp at this; omega) hm
    obtain ⟨m, hm'⟩ := hu
    exact ⟨u, m, hm', by omega, ru, ku⟩

/-! ## 呼び先 `h x = if x ≤ 0 then 0 else h (x - 1)`(ループ、呼びなし) -/

theorem LΦ_valH : ∀ n (z : Int), 0 ≤ z → z ≤ 1000 → z.toNat = n → LΦ Φr cR vR [sub1] (n + 1) (envOf [some z]) = some 0 := by
  intro n
  induction n with
  | zero =>
    intro z h0 h1 hz
    have : z = 0 := by omega
    subst this
    have := M_big
    simp [LΦ, cR_true 0 (by omega) (by omega), vR, sem2, clamp]; omega
  | succ n ih =>
    intro z h0 h1 hz
    have hz1 : 1 ≤ z := by omega
    have ih' := ih (z - 1) (by omega) (by omega) (by omega)
    rw [LΦ, if_neg (by rw [cR_false z hz1]; simp)]
    simp only [List.map_cons, List.map_nil, sub1_val z hz1 h1]
    exact ih'

theorem LDom_valH : ∀ n (z : Int), 0 ≤ z → z ≤ 1000 → z.toNat = n →
    LDom Φr (fun _ _ => False) cR vR [sub1] (n + 1) (envOf [some z]) := by
  intro n
  induction n with
  | zero =>
    intro z h0 h1 hz
    have : z = 0 := by omega
    subst this
    refine ⟨fun _ => by simp [vR, Term], fun h => ?_⟩
    have := cR_true 0 (by omega) (by omega)
    simp [this] at h
  | succ n ih =>
    intro z h0 h1 hz
    have hz1 : 1 ≤ z := by omega
    refine ⟨fun h => ?_, fun _ => ⟨?_, fun _ => ?_⟩⟩
    · have := cR_false z hz1
      rw [this] at h; cases h
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [sub1, Term]
      exact ⟨trivial, trivial⟩
    · simp only [List.map_cons, List.map_nil]
      rw [sub1_val z hz1 h1]
      exact ih (z - 1) (by omega) (by omega) (by omega)

def tgtZ : Nat → Nat := fun _ => 55
def bodyZ : Array I2 := loopCode novR0 tgtZ cR vR [asR0] (0 + 1 + 1)
def hBodyZ : Array I2 := loopCode novR0 tgtZ cR vR [sub1] (55 + 1 + 1)
def hCodeZ : Array I2 := fcodeG 1 hBodyZ
def P2Z : Array I2 := fcodeG 1 bodyZ ++ hCodeZ

theorem bodyZ_size : bodyZ.size = 51 := by decide +kernel
theorem hBodyZ_size : hBodyZ.size = 21 := by decide +kernel
theorem hCodeZ_size : hCodeZ.size = 25 := by decide +kernel
theorem P2Z_size : P2Z.size = 80 := by decide +kernel

theorem hG_Zh : ∀ k x, (fcodeG 1 (loopCode novR0 tgtZ cR vR [sub1] (55 + 1 + [sub1].length)))[k]? = some x → P2Z[55 + k]? = some x := by
  intro k x h
  have hs : (fcodeG 1 bodyZ).size = 55 := by
    decide +kernel
  simp only [P2Z, Array.getElem?_append, hs]
  rw [if_neg (by omega)]
  simpa [hCodeZ, hBodyZ] using h


/-- 呼び先 `h` の走り: 55 番地の頭に `x0 = z`(`0 ≤ z ≤ 1000`)で入ると、呼び元の出口 `StopLen 53` に当たらずに戻り先へ着き `x0 = 0` -/
theorem fn_deepH (z : Int) (hz0 : 0 ≤ z) (hz1 : z ≤ 1000) (s : St) (hs : s.pc = 55) (hr : s.r 0 = encode (some z)) :
    ∃ s' m, PathS P2Z (StopLen 53 s.stk.length) m s s' ∧
      s'.pc = s.lr ∧ s'.r 0 = encode (some 0) ∧ s'.m = s.m ∧ s'.lr = s.lr ∧ s'.stk = s.stk := by
  have hM := M_big
  have hb := hBodyZ_size
  obtain ⟨s', m, hp, h1, h2, h3, h4, h5⟩ := loopfn_deep novR0 Φr (fun f vs _ => by
      cases vs with
      | nil => intro w h; simp [Φr] at h
      | cons a t => cases t with
        | cons _ _ => intro w h; simp [Φr] at h
        | nil => cases a with
          | none => intro w h; simp [Φr] at h
          | some y => intro w h; simp only [Φr] at h; split at h <;> simp at h <;> subst h <;> omega)
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtZ arR P2Z
    cR vR [sub1] (by simp [cR, SirZAsm.Cn.lits, SirZAsm.E.lits]; omega) (by simp [cR, Cn.maxVar, SirZAsm.E.maxVar])
    (by simp [vR, SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [sub1, SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    55 hG_Zh 53 (by decide) (by show 53 ≠ 55 + ((1 + 1) + hBodyZ.size + 1); omega)
    (z.toNat + 1) [some z] s hs rfl (by intro w hw; simp at hw; subst hw; exact ⟨z, rfl⟩)
    (by intro w hw; simp at hw; subst hw; intro y hy; cases hy; omega)
    (by intro j hj; simp at hj; subst hj; simpa using hr) (LDom_valH z.toNat z hz0 hz1 rfl)
  exact ⟨s', m, hp, h1, by rw [h2, LΦ_valH z.toNat z hz0 hz1 rfl], h3, h4, h5⟩


/-! ## 枠の積みの不変条件(2 つの関数)
呼び元 `g` は 0〜54(出口の `leave` が 53、`ret` が 54)、呼び先 `h` は 55〜79(`enter` 55、本体 56〜77、`leave` 78、`ret` 79)。枠の底の戻り先は `P2Z.size = 80`(命令の無い番地)。 -/

theorem step_pc_mem (x : I) (c : St) : (step x c).pc ∈ succs2 c.pc x := by
  cases x <;> simp [step, succs2, St.set, St.flagsSub] <;> first | omega | (split <;> simp)

def GoodZ (c : St) : Prop := (c.lr = 28 ∨ c.lr = 80) ∧ (∀ fr ∈ c.stk, fr.2 = 28 ∨ fr.2 = 80)

def Good2Z (c : St) : Prop :=
  GoodZ c ∧ (c.stk = [] → (c.pc = 54 ∨ 80 ≤ c.pc) ∧ (c.pc = 54 → c.lr = 80)) ∧
    (c.stk ≠ [] → c.stk.getLast?.map Prod.snd = some 80) ∧ (c.stk.length ≤ 1 → ¬(56 ≤ c.pc ∧ c.pc ≤ 78))

def okIZ (k : Nat) : I2 → Bool
  | .bl _ => decide (k + 1 = 28) || decide (k + 1 = 80)
  | _ => true

def okSZ (k : Nat) : I2 → Bool
  | .leave => decide (k = 53) || decide (k = 78)
  | .ret => decide (k = 54) || decide (k = 79)
  | .enter => decide (k ≠ 54) && decide (k < 80)
  | .base x => (decide (k < 54) && (succs2 k x).all (fun t => decide (t < 56) || decide (78 < t))) || (decide (56 ≤ k) && decide (k ≤ 78))
  | .bl t => decide (k < 54) && (decide ((k : Int) + t < 56) || decide (78 < (k : Int) + t))
  | .bk t => (decide (k < 54) && (decide (k - t < 56) || decide (78 < k - t))) || (decide (56 ≤ k) && decide (k ≤ 78))
  | .jmp t => (decide (k < 54) && (decide (t < 56) || decide (78 < t))) || (decide (56 ≤ k) && decide (k ≤ 78))
  | .alloca => decide (k < 54) || (decide (56 ≤ k) && decide (k ≤ 78))
  | .sto _ _ => decide (k < 54) || (decide (56 ≤ k) && decide (k ≤ 78))
  | .ldo _ _ => decide (k < 54) || (decide (56 ≤ k) && decide (k ≤ 78))

def allOKZ : Bool := (List.range P2Z.size).all (fun k => match P2Z[k]? with | some i => okIZ k i && okSZ k i | none => false)
theorem allOKZ_t : allOKZ = true := by decide +kernel

theorem good2_stepZ (i : I2) (k : Nat) (h1 : okIZ k i = true) (h2 : okSZ k i = true) (c : St) (hc : Good2Z c) (hk : c.pc = k) :
    Good2Z (step2 i c) := by
  obtain ⟨⟨hl, hf⟩, hs1, hs2, hs3⟩ := hc
  subst hk
  have hne : c.stk = [] → c.pc = 54 ∨ 80 ≤ c.pc := fun e => (hs1 e).1
  cases i with
  | base x =>
    have hfl := step_frame x c
    have hpm := step_pc_mem x c
    show Good2Z (step x c)
    simp only [okSZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
    have hstk : c.stk ≠ [] := fun e => by
      rcases hne e with h | h <;> rcases h2 with ⟨h3, _⟩ | ⟨h3, h4⟩ <;> omega
    refine ⟨⟨by rw [hfl.2]; exact hl, by rw [hfl.1]; exact hf⟩, fun e => absurd (by rw [hfl.1] at e; exact e) hstk,
      fun _ => by rw [hfl.1]; exact hs2 hstk, fun hlen => ?_⟩
    rw [hfl.1] at hlen
    have hn := hs3 hlen
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := h4 _ hpm
      rcases this with h5 | h5 <;> omega
    · omega
  | enter =>
    simp only [okSZ, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hstk : c.stk ≠ [] := fun e => by rcases hne e with h | h <;> omega
    refine ⟨⟨by simpa [step2] using hl, ?_⟩, fun e => by simp [step2] at e, fun _ => ?_, fun hlen => ?_⟩
    · intro fr hfr
      simp only [step2, List.mem_cons] at hfr
      rcases hfr with rfl | hfr
      · exact hl
      · exact hf fr hfr
    · cases hs : c.stk with
      | nil => exact absurd hs hstk
      | cons r1 rs => have := hs2 hstk; rw [hs] at this; simpa [step2, hs, List.getLast?_cons_cons] using this
    · simp [step2] at hlen
      cases hs : c.stk with
      | nil => exact absurd hs hstk
      | cons r1 rs => rw [hs] at hlen; simp at hlen
  | leave =>
    simp only [okSZ, Bool.or_eq_true, decide_eq_true_eq] at h2
    have hstk : c.stk ≠ [] := fun e => by rcases hne e with h | h <;> omega
    cases hs : c.stk with
    | nil => exact absurd hs hstk
    | cons fr rest =>
      have e : step2 I2.leave c = { c with pc := c.pc + 1, m := fr.1, lr := fr.2, stk := rest } := by
        obtain ⟨m0, l0⟩ := fr; simp [step2, hs]
      rw [e]
      have hfr := hf fr (by rw [hs]; simp)
      have hs2' := hs2 hstk
      rw [hs] at hs2'
      have hs3' := hs3
      rw [hs] at hs3'
      refine ⟨⟨hfr, fun x hx => hf x (by rw [hs]; exact List.mem_cons_of_mem _ hx)⟩, fun hr => ?_, fun hr => ?_, fun hlen => ?_⟩
      · subst hr
        simp [List.getLast?] at hs2'
        have h3 := hs3' (by simp)
        refine ⟨Or.inl (by show c.pc + 1 = 54; omega), fun _ => ?_⟩
        simpa using hs2'
      · cases rest with
        | nil => exact absurd rfl hr
        | cons r1 rs => simpa [List.getLast?_cons_cons] using hs2'
      · show ¬(56 ≤ c.pc + 1 ∧ c.pc + 1 ≤ 78)
        omega
  | bl t =>
    simp only [okIZ, okSZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    have hstk : c.stk ≠ [] := fun e => by rcases hne e with h | h <;> omega
    refine ⟨⟨by simp [step2]; omega, by simpa [step2] using hf⟩, fun e => absurd (by simpa [step2] using e) hstk,
      fun _ => by simpa [step2] using hs2 hstk, fun hlen => ?_⟩
    simp only [step2] at hlen ⊢
    have e : Int.ofNat c.pc = (c.pc : Int) := rfl
    omega
  | ret =>
    simp only [okSZ, Bool.or_eq_true, decide_eq_true_eq] at h2
    by_cases he : c.stk = []
    · have h54 : c.pc = 54 := by rcases hne he with h | h <;> omega
      have hl' := (hs1 he).2 h54
      refine ⟨⟨by simpa [step2] using hl, by simpa [step2] using hf⟩, fun _ => ⟨Or.inr (by simp [step2, hl']), fun h => by simp [step2, hl'] at h⟩,
        fun h => absurd (by simpa [step2] using he) h, fun hlen => ?_⟩
      simp [step2, hl']
    · refine ⟨⟨by simpa [step2] using hl, by simpa [step2] using hf⟩, fun e => absurd (by simpa [step2] using e) he,
        fun _ => by simpa [step2] using hs2 he, fun hlen => ?_⟩
      simp only [step2] at hlen ⊢
      rcases hl with h | h <;> omega
  | bk t =>
    simp only [okSZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hstk : c.stk ≠ [] := fun e => by rcases hne e with h | h <;> omega
    refine ⟨⟨hl, hf⟩, fun e => absurd e hstk, fun _ => hs2 hstk, fun hlen => ?_⟩
    have hn := hs3 hlen
    simp only [step2]
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases h4 with h5 | h5 <;> omega
    · omega
  | jmp t =>
    simp only [okSZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hstk : c.stk ≠ [] := fun e => by rcases hne e with h | h <;> omega
    refine ⟨⟨hl, hf⟩, fun e => absurd e hstk, fun _ => hs2 hstk, fun hlen => ?_⟩
    have hn := hs3 hlen
    simp only [step2]
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases h4 with h5 | h5 <;> omega
    · omega
  | alloca =>
    simp only [okSZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hstk : c.stk ≠ [] := fun e => by rcases hne e with h | h <;> omega
    refine ⟨⟨hl, hf⟩, fun e => absurd e hstk, fun _ => hs2 hstk, fun hlen => ?_⟩
    have hn := hs3 hlen
    simp only [step2]
    omega
  | sto a j =>
    simp only [okSZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hstk : c.stk ≠ [] := fun e => by rcases hne e with h | h <;> omega
    refine ⟨⟨hl, hf⟩, fun e => absurd e hstk, fun _ => hs2 hstk, fun hlen => ?_⟩
    have hn := hs3 hlen
    simp only [step2]
    omega
  | ldo d j =>
    simp only [okSZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    have hstk : c.stk ≠ [] := fun e => by rcases hne e with h | h <;> omega
    refine ⟨⟨hl, hf⟩, fun e => absurd e hstk, fun _ => hs2 hstk, fun hlen => ?_⟩
    have hn := hs3 hlen
    simp only [step2]
    omega

theorem good2_reachZ {s t : St} (hs : Good2Z s) (h : Steps2 P2Z s t) : Good2Z t := by
  induction h with
  | refl s => exact hs
  | step s s2 hlt _ ih =>
    refine ih (good2_stepZ _ s.pc ?_ ?_ s hs rfl)
    · have := (List.all_eq_true.mp allOKZ_t) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using (Bool.and_eq_true _ _ |>.mp (by simpa using this)).1
    · have := (List.all_eq_true.mp allOKZ_t) s.pc (List.mem_range.mpr hlt)
      rw [Array.getElem?_eq_getElem hlt] at this
      simpa using (Bool.and_eq_true _ _ |>.mp (by simpa using this)).2

def s0Z (z : Int) : St := { r := fun _ => 0, m := fun j => if j = 0 then encode (some z) else 0, z := false, n := false, v := false, pc := 2, lr := 80, stk := [(fun _ => 0, 80)] }

theorem good2_s0Z (z : Int) : Good2Z (s0Z z) := by
  refine ⟨⟨by simp [s0Z], ?_⟩, fun h => absurd h (by simp [s0Z]), fun _ => ?_, fun _ => by simp [s0Z]⟩
  · intro fr hfr; simp [s0Z] at hfr; subst hfr; simp
  · simp [s0Z, List.getLast?]

theorem P2Z_leave : P2Z[53]? = some I2.leave := by decide +kernel
theorem P2Z_ret : P2Z[54]? = some I2.ret := by decide +kernel
theorem P2Z_get (p : Nat) (h : p < P2Z.size) (i : I2) (h' : P2Z[p]? = some i) : P2Z[p] = i := by
  rw [Array.getElem?_eq_getElem h] at h'; simpa using h'

/-- 出口 `pc = 53` に深さ 1 で着いた状態から先へ進んで再び `pc = 53` にいるなら、動いていない(`leave`・`ret` で関数の外(`pc = 80`、命令の無い番地)へ出る) -/
theorem arrive_uniqueZ {s'' s' : St} (hg : Good2Z s'') (hpc : s''.pc = 53) (hlen : s''.stk.length ≤ 1)
    (h : Steps2 P2Z s'' s') (hp' : s'.pc = 53) : s' = s'' := by
  cases h with
  | refl => rfl
  | step _ _ hlt h1 =>
    exfalso
    obtain ⟨hg0, hs1, hs2, _⟩ := hg
    have hne : s''.stk ≠ [] := fun e => by rcases (hs1 e).1 with h | h <;> omega
    obtain ⟨fr, hfr⟩ : ∃ fr, s''.stk = [fr] := by
      cases hs : s''.stk with
      | nil => exact absurd hs hne
      | cons a rest =>
        cases rest with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => rw [hs] at hlen; simp at hlen
    have h42 : fr.2 = 80 := by
      have := hs2 hne
      rw [hfr] at this
      simpa [List.getLast?] using this
    have e0 := P2Z_get _ hlt I2.leave (by rw [hpc]; exact P2Z_leave)
    rw [e0] at h1
    have e1 : step2 I2.leave s'' = { s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } := by
      obtain ⟨m0, l0⟩ := fr; simp [step2, hfr]
    rw [e1] at h1
    cases h1 with
    | refl => simp at hp'; omega
    | step _ _ hlt2 h2 =>
      have hh : (({ s'' with pc := s''.pc + 1, m := fr.1, lr := fr.2, stk := [] } : St)).pc = 54 := by simp [hpc]
      have e2 := P2Z_get _ hlt2 I2.ret (by rw [hh]; exact P2Z_ret)
      rw [e2] at h2
      cases h2 with
      | refl => simp [step2, h42] at hp'
      | step _ _ hlt3 _ => simp [step2, h42, P2Z_size] at hlt3


def f0Z (z : Int) : FSt := { r := (s0Z z).r, m := (s0Z z).m, n := false, z := false, c := false, v := false, pc := 0 }
def eZ : Nat := 2 + bodyZ.size
theorem eZ_53 : eZ = 53 := by rw [eZ, bodyZ_size]
theorem P2Z_idx {p : Nat} {i : I2} (h : P2Z[p]? = some i) : p < P2Z.size := (Array.getElem?_eq_some_iff.mp h).1
def blOKZ : Bool := (List.range P2Z.size).all (fun p => match P2Z[p]? with
  | some (.bl t) => decide (t = 28 ∧ p = 27)
  | _ => true)
theorem blOKZ_t : blOKZ = true := by decide +kernel
def bkOKZ : Bool := (List.range P2Z.size).all (fun p => match P2Z[p]? with
  | some (.bk t) => decide (p < 53 → p = 51 ∧ t = 49)
  | _ => true)
theorem bkOKZ_t : bkOKZ = true := by decide +kernel
theorem bl_atZ {p : Nat} {t : Int} (h : P2Z[p]? = some (I2.bl t)) : p = 27 := by
  have := (List.all_eq_true.mp blOKZ_t) p (List.mem_range.mpr (P2Z_idx h))
  rw [h] at this; simp at this; exact this.2
theorem bl_tZ {p : Nat} {t : Int} (h : P2Z[p]? = some (I2.bl t)) : t = 28 := by
  have := (List.all_eq_true.mp blOKZ_t) p (List.mem_range.mpr (P2Z_idx h))
  rw [h] at this; simp at this; exact this.1
def xferOK : Bool := (List.range 53).all (fun p => match P2Z[p]? with
  | some (.base x) => decide (P2R[p]? = some (I2.base x))
  | _ => true)
theorem xferOK_t : xferOK = true := by decide +kernel
theorem xferZ {p : Nat} {x : I} (hp : p < 53) (h : P2Z[p]? = some (I2.base x)) : P2R[p]? = some (I2.base x) := by
  have := (List.all_eq_true.mp xferOK_t) p (List.mem_range.mpr hp)
  rw [h] at this; simpa using this
theorem hG_Z : ∀ k x, bodyZ[k]? = some x → P2Z[2 + k]? = some x := by
  intro k x h
  have hk : k < bodyZ.size := Classical.byContradiction fun hh => by
    rw [Array.getElem?_eq_none (by omega)] at h; cases h
  have := fG_body 1 bodyZ k hk
  have e : 1 + 1 + k = 2 + k := by omega
  rw [e] at this
  have e2 : P2Z[2 + k]? = (fcodeG 1 bodyZ)[2 + k]? := by
    unfold P2Z
    exact Array.getElem?_append_left (by have := Array.getElem?_eq_some_iff.mp this; exact this.1)
  rw [e2, this]
  rw [Array.getElem?_eq_getElem hk] at h
  simpa using h

theorem hreal_genZ (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ s', (∃ k, PathS P2Z (StopLen eZ (s0Z z).stk.length) k (s0Z z) s') ∧ s'.pc = eZ ∧ s'.r 0 = encode (some 0) ∧ s'.stk = (s0Z z).stk := by
  have hM := M_big
  obtain ⟨s', hst, hpc, hr, hstk⟩ := loop_ok_deep novR0 Φr
    (fun f ws => if f = 0 then (∃ w, ws = [some w] ∧ 0 ≤ w ∧ w ≤ 1000) ∧ (match ws with | [some w] => w.toNat | _ => 0) < z.toNat else False)
    (StopLen eZ 0)
    (fun f vs _ => by
      cases vs with
      | nil => intro w h; simp [Φr] at h
      | cons a t => cases t with
        | cons _ _ => intro w h; simp [Φr] at h
        | nil => cases a with
          | none => intro w h; simp [Φr] at h
          | some y => intro w h; simp only [Φr] at h; split at h <;> simp at h <;> subst h <;> omega)
    (fun o l r h => by simp [novR0] at h) (fun o l r h => by simp [novR0] at h) tgtZ arR P2Z
    (fun f vs s hpc hl ha hin hreg hns hdom => by
      by_cases hf : f = 0
      · simp only [hf, if_true] at hdom
        obtain ⟨⟨w, rfl, hw0, hw1⟩, _⟩ := hdom
        have hs0 : s.pc = 55 := by simpa [tgtZ] using hpc
        obtain ⟨s', m, hp, a1, a2, a3, a4, a5⟩ := fn_deepH w hw0 hw1 s hs0 (by simpa using hreg 0 (by simp))
        refine ⟨s', ⟨m, PathS.mono (fun u hu => ?_) hp⟩, a1, ?_, a3, a4, a5⟩
        · have he : eZ = 53 := by decide +kernel
          rw [he] at hu; exact StopLen.mono (Nat.zero_le _) u hu
        · rw [a2]; simp [Φr, hw0]
      · simp [hf] at hdom)
    cR vR [asR0] (by simp [cR, SirZAsm.Cn.lits, SirZAsm.E.lits]; omega) (by simp [cR, Cn.maxVar, SirZAsm.E.maxVar])
    (by simp [vR, SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp [asR0, sub1, SirZAsm.E.lits2, SirZAsm.E.arOk, SirZAsm.E.maxVar, arR]; omega)
    2 (fun k x h => by simpa [bodyZ] using hG_Z k x h)
    (z.toNat + 1) (envOf [some z]) (fun j => by
      intro w hw
      simp only [envOf] at hw
      cases hj : [some z][j]? with
      | none => simp [hj] at hw; omega
      | some o => cases o with
        | none => simp [hj] at hw; omega
        | some y =>
          simp [hj] at hw; subst hw
          have : j = 0 := by
            by_cases hj0 : j = 0
            · exact hj0
            · simp [List.getElem?_cons, hj0] at hj
          subst this; simp at hj; subst hj; omega)
    (fun j => by simp only [envOf]; cases [some z][j]? with
      | none => exact ⟨0, rfl⟩
      | some o => cases o with
        | none => exact ⟨0, rfl⟩
        | some y => exact ⟨y, rfl⟩) (s0Z z)
    (LDom_val z z.toNat z h0 (Int.le_refl _) h1 rfl) rfl
    (fun u hu hu' => by
      have : u.stk.length = 1 := by rw [hu]; rfl
      have h2 := hu'.2; omega)
    (fun j hj => by
      simp at hj; subst hj; simp [s0Z, envOf])
  have hst2 := hst.toSteps2
  have hlen : s'.stk.length ≤ 1 := by rw [hstk]; simp [s0Z]
  have hpc' : s'.pc = eZ := by rw [hpc]; simp [eZ, bodyZ]
  obtain ⟨k, s'', hp, hpc2, hr2⟩ := pathS_of_steps2_hit (Stp := StopLen eZ 1) hst2 ⟨hpc', hlen⟩
  have hg := good2_reachZ (good2_s0Z z) hp.toSteps2
  have he : eZ = 53 := by decide +kernel
  have hu : s' = s'' := arrive_uniqueZ hg (by rw [← he]; exact hpc2.1) hpc2.2 hr2 (by rw [hpc', he])
  subst hu
  have e : (s0Z z).stk.length = 1 := by simp [s0Z]
  refine ⟨s', ⟨k, by rw [e]; exact hp⟩, hpc', ?_, hstk⟩
  rw [hr]
  have := LΦ_val z.toNat z h0 h1 rfl
  rw [this]


theorem hC_Z (s0 : St) (q : Array LC) (hsz : q.size = bodyZ.size) :
    CallContractS (fun c => Steps2 P2Z s0 c ∧ c.stk = s0.stk ∧ QR c) κR P2Z 2 q (StopLen (2 + q.size) s0.stk.length) := by
  intro j h id t hq' hP s hI hpc
  have h27 : s.pc = 27 := by rw [hpc]; exact bl_atZ hP
  have ht : t = 28 := bl_tZ hP
  obtain ⟨x, hF⟩ := hI.2.2
  rw [h27] at hF
  simp only [FR] at hF
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hF
  have hst : (step2 (.bl t) s).pc = 55 := by
    show (Int.ofNat s.pc + t).toNat = 55
    rw [h27, ht]; rfl
  have hbr : (step2 (.bl t) s).r 0 = encode (some (x - 1)) := a5
  obtain ⟨s'', m, hp, h1, h2, h3, h4, h5⟩ := fn_deepH (x - 1) (by omega) (by omega) (step2 (.bl t) s) hst hbr
  have hlr : (step2 (.bl t) s).lr = 2 + j + 1 := by simp [step2, hpc]
  refine ⟨m, s'', ?_, by rw [h1, hlr], by rw [h2]; rfl, h3, h5⟩
  have hstk : (step2 (.bl t) s).stk = s0.stk := hI.2.1
  have e1 : 53 = 2 + q.size := by rw [hsz, bodyZ_size]
  rw [hstk, e1] at hp
  exact hp

/-- **一般の入力**: `0 ≤ z ≤ 1000` の任意の `z` で、`g x = if x ≤ 0 then 0 else g ((x-1) + g (x-1))`(呼びの引数 `x-1` が定数でない)の実機の走り(枠の底の戻り先 55)と、Python が出した命令列 `itemsR` の抽象機械が同じ `x0` で止まる -/
theorem loop_exampleZ7 (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 1000) :
    ∃ g, HaltsK κR itemsR (f0Z z) g ∧ g.r 0 = encode (LΦ Φr cR vR [asR0] (z.toNat + 1) (envOf [some z])) := by
  have hs : (toLCs idX 2 bodyZ).isSome = true := by decide +kernel
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hF : fwdbL q = true := by
    have : (match toLCs idX 2 bodyZ with | some q => fwdbL q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hL : labOKbL itemsR q = true := by
    have : (match toLCs idX 2 bodyZ with | some q => labOKbL itemsR q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hD : dacFinalbL (fun _ => 1) q = true := by
    have : (match toLCs idX 2 bodyZ with | some q => dacFinalbL (fun _ => 1) q | none => false) = true := by decide +kernel
    rwa [hq] at this
  have hsz : q.size = bodyZ.size := by
    have : (match toLCs idX 2 bodyZ with | some q => decide (q.size = bodyZ.size) | none => false) = true := by decide +kernel
    rw [hq] at this; simpa using this
  simp only [dacFinalbL, Bool.and_eq_true, List.contains_iff_mem] at hD
  rw [LΦ_val z.toNat z h0 h1 rfl]
  obtain ⟨s', hpath, hpc, hr, hstk⟩ := hreal_genZ z h0 h1
  have hq51 : q.size = 51 := by rw [hsz]; exact bodyZ_size
  have he : 2 + q.size = eZ := by rw [hsz]; rfl
  refine loop_real_chkL3 κR (fun _ => 1) (fun _ => by decide) hκ_R P2Z 2 q
    (embedL_of_toLCs idX P2Z bodyZ 2 q hq hG_Z) hF (s0Z z) QR ⟨z, by
      show FR 2 z (s0Z z)
      simp only [FR]; exact ⟨h0, h1, by simp [s0Z]⟩⟩ (fun c x _ _ _ => (step_ls x c).2)
    (fun c x hge hlt hP hQ => qbase c x hge (by omega) (xferZ (by omega) hP) hQ)
    (fun c t hge hlt hP hQ => by
      have := (List.all_eq_true.mp bkOKZ_t) c.pc (List.mem_range.mpr (P2Z_idx hP))
      rw [hP] at this; simp at this
      have h2 : c.pc = 51 ∧ t = 49 := by
        rcases this with h | h
        · omega
        · exact h
      exact qbk c t h2.1 h2.2 hQ)
    (fun c c'' id t hge hlt hq' hP hQ hpc hr hm hk => qcall c c'' (bl_atZ hP) hQ hpc hr hm)
    (hC_Z (s0Z z) q hsz)
    itemsR hL (autoDL q) hD.1 hD.2 (by simp [s0Z]) (encode (some 0)) s'
    ⟨by rw [he]; exact hpath, by rw [he]; exact hpc, hr, hstk⟩ (f0Z z) ?_ rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩


end SirZBody

#print axioms SirZBody.loop_exampleZ7
