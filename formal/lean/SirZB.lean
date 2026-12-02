import SirZAsm
import SirZHeap
open SirZAsm SirZH
namespace SirZH

/-! ## 段 B(器の長さの積を足す再帰)の呼ばれ側 `g : s n ? …` と、直に呼ぶ契約 `b_call_ok`

器の引数 `s`(ptr・len)と深さ `n` を取る関数 `g` の枠 `fnFrame bPre (bBodyAll sh)` の中身(`brGuard`・`bBase`・`bBodyC`)を、
`b_call_ok` まで証明する。呼び元(`hCodeB`/`hCallerB_ok`)は続く節。 -/


def pre0 (a b a' b' : Nat) : Array I3 := #[bb (I.ldr 0 a), bb (I.ldr 1 b), bb (I.str 0 a'), bb (I.str 1 b')]

def m0p (M0 : Nat → W) (a' b' : Nat) (va vb : W) : Nat → W := fun k => if k = a' then va else if k = b' then vb else M0 k

theorem intCallP_ok (sh scur cap : Nat) (Fr Tmp S : Nat → Prop) (M0 : Nat → W) (Env Env' : Array I3 → Nat → Prop)
    (Pr : Nat → Prop) (a b a' b' n arg : Nat) (ha : S a) (hb : S b) (hn : S n) (hna : n ≠ arg) (hSa : ¬ S arg) (hTa : Tmp arg)
    (hsa : scur ≠ arg) (hca : cap ≠ arg) (hn1 : n ≠ a') (hn2 : n ≠ b') (ha1 : arg ≠ a') (ha2 : arg ≠ b') (hab : a' ≠ b')
    (hsa' : scur ≠ a') (hsb' : scur ≠ b') (hca' : cap ≠ a') (hcb' : cap ≠ b') (hSa1 : ¬ S a') (hSb1 : ¬ S b')
    (inner : Array I3) (r : Nat) (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8))
    (hEnv : ∀ P b0, Env P b0 → (∀ k z, (pre0 a b a' b' ++ intCall n arg inner)[k]? = some z → P[b0 + k]? = some z) → Env' P (b0 + 4 + 11))
    (hskip : intArg (m0p M0 a' b' (M0 a) (M0 b) n) = NICHE → r = 0)
    (hcont : intArg (m0p M0 a' b' (M0 a) (M0 b) n) ≠ NICHE → CallOkT sh scur cap Fr (fun j => (Tmp j ∨ j = a' ∨ j = b') ∧ j ≠ arg) (fun k => (S k ∨ k = a' ∨ k = b') ∨ k = arg)
      (fun k => if k = arg then intArg (m0p M0 a' b' (M0 a) (M0 b) n) else m0p M0 a' b' (M0 a) (M0 b) k) Env' Pr (BIt.call inner r ob sr)) :
    CallOkT sh scur cap Fr (fun j => Tmp j ∨ j = a' ∨ j = b') S M0 Env Pr (BIt.call (pre0 a b a' b' ++ intCall n arg inner) r ob sr) := by
  intro P b0 hE hP x hpc hPr hsr hr hob hS
  have hp4 : (pre0 a b a' b').size = 4 := by simp [pre0]
  obtain ⟨hP4, hPi⟩ := hP_split hP
  obtain ⟨x1, hx1⟩ : ∃ y, y = step3 (bb (I.ldr 0 a)) x := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ y, y = step3 (bb (I.ldr 1 b)) x1 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ y, y = step3 (bb (I.str 0 a')) x2 := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ y, y = step3 (bb (I.str 1 b')) x3 := ⟨_, rfl⟩
  have q0 : P[b0]? = some (bb (I.ldr 0 a)) := by simpa [pre0] using hP4 0 _ (by simp [pre0])
  have q1 : P[b0 + 1]? = some (bb (I.ldr 1 b)) := hP4 1 _ (by simp [pre0])
  have q2 : P[b0 + 2]? = some (bb (I.str 0 a')) := hP4 2 _ (by simp [pre0])
  have q3 : P[b0 + 3]? = some (bb (I.str 1 b')) := hP4 3 _ (by simp [pre0])
  have p1 : x1.s.pc = b0 + 1 := by simp [hx1, bb, step3, step2, step, hpc]
  have p2 : x2.s.pc = b0 + 2 := by simp [hx2, bb, step3, step2, step, p1]
  have p3 : x3.s.pc = b0 + 3 := by simp [hx3, bb, step3, step2, step, p2]
  have p4 : x4.s.pc = b0 + 4 := by simp [hx4, bb, step3, step2, step, p3]
  have g4 : Steps3 P x x4 := by
    have a1 : Steps3 P x x1 := by rw [hx1]; exact go1 _ _ hpc (by simpa using q0)
    have a2 : Steps3 P x1 x2 := by rw [hx2]; exact go1 _ _ p1 q1
    have a3 : Steps3 P x2 x3 := by rw [hx3]; exact go1 _ _ p2 q2
    have a4 : Steps3 P x3 x4 := by rw [hx4]; exact go1 _ _ p3 q3
    exact a1.trans (a2.trans (a3.trans a4))
  have xa : x.s.m a = M0 a := hS a ha
  have xb : x.s.m b = M0 b := hS b hb
  have m4 : ∀ k, x4.s.m k = if k = b' then M0 b else if k = a' then M0 a else x.s.m k := by
    intro k
    simp [hx4, hx3, hx2, hx1, bb, step3, step2, step, St.set, xa, xb]
  have fu : x4.hb = x.hb ∧ x4.h = x.h ∧ x4.sp = x.sp ∧ x4.s.stk = x.s.stk := by
    simp [hx4, hx3, hx2, hx1, bb, step3, step2, step, St.set]
  have mm : ∀ k, x4.s.m k = x.s.m k ∨ k = a' ∨ k = b' := by
    intro k; rw [m4]; by_cases h1 : k = b' <;> by_cases h2 : k = a' <;> simp [h1, h2]
  have mS : ∀ k, (S k ∨ k = a' ∨ k = b') → x4.s.m k = m0p M0 a' b' (M0 a) (M0 b) k := by
    intro k hk
    rw [m4]; unfold m0p
    by_cases h1 : k = b'
    · subst h1; simp [hab.symm]
    · by_cases h2 : k = a'
      · subst h2; simp [h1]
      · simp [h1, h2]
        rcases hk with hk | hk | hk
        · exact hS k hk
        · exact absurd hk h2
        · exact absurd hk h1
  have xsc : x4.s.m scur = x.s.m scur := by rw [m4]; simp [hsa', hsb']
  have xcap : x4.s.m cap = x.s.m cap := by rw [m4]; simp [hca', hcb']
  have hPi' : ∀ k z, (intCall n arg inner)[k]? = some z → P[b0 + 4 + k]? = some z := by
    intro k z hk; have := hPi k z hk; simpa [hp4] using this
  have hmain := intCall_ok sh scur cap Fr (fun j => Tmp j ∨ j = a' ∨ j = b') (fun k => S k ∨ k = a' ∨ k = b') (m0p M0 a' b' (M0 a) (M0 b))
    (fun P' b'' => P' = P ∧ Env P b0 ∧ b'' = b0 + 4) Env' Pr n arg (Or.inl hn) hna
    (by rintro (h | h | h); exact hSa h; exact ha1 h; exact ha2 h) (Or.inl hTa) hsa hca inner r ob sr
    (by rintro P' b'' ⟨rfl, hE', rfl⟩ hI; exact hEnv P' b0 hE' (by
          intro k z hk
          by_cases hk4 : k < 4
          · have : (pre0 a b a' b').size = 4 := hp4
            rw [Array.getElem?_append_left (by omega)] at hk
            exact hP4 k z hk
          · rw [Array.getElem?_append_right (by omega)] at hk
            have := hI (k - 4) z (by simpa [hp4] using hk)
            have e : b0 + 4 + (k - 4) = b0 + k := by omega
            rw [e] at this; exact this)) hskip hcont
  obtain ⟨y, gy, py, r1, ob1, fr1, tm1, h1, sp1, k1⟩ := hmain P (b0 + 4) ⟨rfl, hE, rfl⟩ hPi' x4 p4
    (by rw [xsc]; exact hPr) (by rw [fu.1]; exact hsr) (by rw [xcap]; exact hr) hob mS
  refine ⟨y, g4.trans gy, ?_, r1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [py]; simp [Array.size_append, hp4]; omega
  · intro j hj; rw [← xsc]; exact ob1 j hj
  · intro k hk hnk
    have := fr1 k (by rw [xsc]; exact hk) hnk
    rw [this, fu.1]
  · intro j hj
    rw [tm1 j (by intro h; exact hj h)]
    rw [m4]; simp at hj; simp [hj.2.1, hj.2.2]
  · rw [h1, fu.2.1]
  · rw [sp1, fu.2.2.1]
  · rw [k1, fu.2.2.2]



theorem callFnQ3_ok (sh scur cap : Nat) (Fr : Nat → Prop) (Pr : Nat → Prop) (Tmp : Nat → Prop) (SC : Nat → Prop) (MC : Nat → W) (hTs : ¬ Tmp scur) (hTc : ¬ Tmp cap) (EnvIn : Array I3 → Nat → Prop) (RQ : W → W → W → Prop) (args pre body : Array I3) (t : Int) (g : Nat)
    (r : Nat) (ob : List (BitVec 8)) (sr : Nat → Option (BitVec 8)) (sdest slim : Nat) (Good : HSt → Prop)
    (hargs : ∀ (P : Array I3) (b : Nat), (∀ k z, args[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, SC k → x.s.m k = MC k) → ∃ x' : HSt, Steps3 P x x' ∧ x'.s.pc = b + args.size ∧ (∀ j, ¬ Tmp j → x'.s.m j = x.s.m j) ∧
        x'.h = x.h ∧ x'.hb = x.hb ∧ x'.sp = x.sp ∧ x'.s.stk = x.s.stk ∧ RQ (x'.s.r 0) (x'.s.r 1) (x'.s.r 2))
    (hpre : ∀ (P : Array I3), (∀ k z, pre[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → RQ (x1.s.r 0) (x1.s.r 1) (x1.s.r 2) → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat → ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + pre.size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2)
    (hEI : ∀ P b, FnEnv args pre body scur cap t g P b → EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size))
    (hbody : ∀ (P : Array I3), EnvOn EnvIn P (g + 1 + pre.size) (g + 1 + pre.size + body.size) → (∀ k z, body[k]? = some z → P[g + 1 + pre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + pre.size → Good x2 → (∀ k v, sr k = some v → x2.hb k = v) →
        r ≤ (x2.s.m slim).toNat → ob.length = r * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + pre.size + body.size ∧ (y.s.r 1).toNat = r ∧
          (∀ j, j < r * 2 ^ sh → ob[j]? = some (y.hb ((x2.s.m sdest).toNat + j))) ∧
          (∀ k, (∀ j, j < r * 2 ^ sh → k ≠ (x2.s.m sdest).toNat + j) → ¬ Fr k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk) :
    CallOkT sh scur cap Fr Tmp SC MC (FnEnv args pre body scur cap t g) Pr (BIt.call (callSite args scur cap t) r ob sr) := by
  intro P b hEnv hcl x hpc hPrx hsr hr hob hSx
  obtain ⟨hG, hbl⟩ := hEnv
  have hcl' : ∀ k z, (args ++ #[bb (I.ldr 8 scur), bb (I.ldr 15 cap), I3.base (I2.bl t)])[k]? = some z → P[b + k]? = some z := hcl
  obtain ⟨hA, hT⟩ := hP_split hcl'
  obtain ⟨hE, hG2⟩ := hP_split hG
  obtain ⟨hPre, hG3⟩ := hP_split hG2
  obtain ⟨hBody, hG4⟩ := hP_split hG3
  have hg : (Int.ofNat (b + args.size + 2) + t).toNat = g := hbl hcl
  obtain ⟨x1, g1, p1, m1, h1, hb1, sp1, k1, hq1⟩ := hargs P b hA x hpc hSx
  obtain ⟨x2, hx2⟩ : ∃ v, v = step3 (bb (I.ldr 8 scur)) x1 := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ v, v = step3 (bb (I.ldr 15 cap)) x2 := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ v, v = step3 (I3.base (I2.bl t)) x3 := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ v, v = step3 (I3.base I2.enter) x4 := ⟨_, rfl⟩
  have p2 : x2.s.pc = b + args.size + 1 := by simp [hx2, bb, step3, step2, step, p1]
  have p3 : x3.s.pc = b + args.size + 2 := by simp [hx3, bb, step3, step2, step, p2]
  have p4 : x4.s.pc = g := by
    rw [← hg]; simp [hx4, step3, step2, p3]
  have p5 : x5.s.pc = g + 1 := by simp [hx5, step3, step2, p4]
  have gA : Steps3 P x x4 := by
    have a1 : Steps3 P x1 x2 := by rw [hx2]; exact go1 _ _ p1 (at_pc (hT 0 _ (by simp)) (by omega))
    have a2 : Steps3 P x2 x3 := by rw [hx3]; exact go1 _ _ p2 (at_pc (hT 1 _ (by simp)) (by omega))
    have a3 : Steps3 P x3 x4 := by rw [hx4]; exact go1 _ _ p3 (at_pc (hT 2 _ (by simp)) (by omega))
    exact g1.trans (a1.trans (a2.trans a3))
  have g45 : Steps3 P x4 x5 := by rw [hx5]; exact go1 _ _ p4 (at_pc (hE 0 _ (by simp)) (by omega))
  -- 値
  have r8 : x3.s.r 8 = x.s.m scur := by have := m1 scur hTs; simp [hx3, hx2, bb, step3, step2, step, St.set, this]
  have r15 : x3.s.r 15 = x.s.m cap := by have := m1 cap hTc; simp [hx3, hx2, bb, step3, step2, step, St.set, this]
  have f3 : x3.s.m = x1.s.m ∧ x3.h = x.h ∧ x3.hb = x.hb ∧ x3.sp = x.sp ∧ x3.s.stk = x.s.stk := by
    simp [hx3, hx2, bb, step3, step2, step, h1, hb1, sp1, k1]
  have r01 : x3.s.r 0 = x1.s.r 0 ∧ x3.s.r 1 = x1.s.r 1 ∧ x3.s.r 2 = x1.s.r 2 := by
    simp [hx3, hx2, bb, step3, step2, step, St.set]
  have r01' : x4.s.r 0 = x1.s.r 0 ∧ x4.s.r 1 = x1.s.r 1 ∧ x4.s.r 2 = x1.s.r 2 := by
    simp [hx4, step3, step2, r01]
  have f4 : x4.s.m = x1.s.m ∧ x4.h = x.h ∧ x4.hb = x.hb ∧ x4.sp = x.sp ∧ x4.s.stk = x.s.stk ∧ x4.s.r 8 = x.s.m scur ∧
      x4.s.r 15 = x.s.m cap ∧ x4.s.lr = b + args.size + 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx4, step3, step2, f3, r8, r15, p3] <;> omega
  have f5 : x5.s.m = (fun _ => 0) ∧ x5.h = x.h ∧ x5.hb = x.hb ∧ x5.sp = x.sp ∧ x5.s.stk = (x1.s.m, b + args.size + 3) :: x.s.stk ∧
      x5.s.r 8 = x.s.m scur ∧ x5.s.r 15 = x.s.m cap ∧ x5.s.r 0 = x1.s.r 0 ∧ x5.s.r 1 = x1.s.r 1 ∧ x5.s.r 2 = x1.s.r 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx5, step3, step2, f4, r01']
  obtain ⟨x6, g56, p6, d6, s6, hb6, h6, sp6, k6, good⟩ := hpre P (fun k z hk => at_pc (hPre k z hk) (by simp <;> omega)) x5 p5 f5.1
    (by rw [f5.2.2.2.2.2.2.2.1, f5.2.2.2.2.2.2.2.2.1, f5.2.2.2.2.2.2.2.2.2]; exact hq1)
    (by rw [f5.2.2.2.2.2.1]; exact hPrx) (by rw [f5.2.2.2.2.2.2.1]; exact hr)
  have hsr' : ∀ k v, sr k = some v → x6.hb k = v := fun k v hv => by rw [hb6, f5.2.2.1]; exact hsr k v hv
  have hr' : r ≤ (x6.s.m slim).toNat := by rw [s6, f5.2.2.2.2.2.2.1]; exact hr
  obtain ⟨y, gy, py, r1, ob1, fr1, h7, sp7, k7⟩ := hbody P (hEI P b ⟨hG, hbl⟩) (fun k z hk => at_pc (hBody k z hk) (by simp <;> omega)) x6 p6 good hsr' hr' hob
  obtain ⟨x7, hx7⟩ : ∃ v, v = step3 (I3.base I2.leave) y := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = step3 (I3.base I2.ret) x7 := ⟨_, rfl⟩
  have hk7 : y.s.stk = (x1.s.m, b + args.size + 3) :: x.s.stk := by rw [k7, k6, f5.2.2.2.2.1]
  have p7 : x7.s.pc = g + 1 + pre.size + body.size + 1 := by simp [hx7, step3, step2, hk7, py]
  have f7 : x7.s.lr = b + args.size + 3 ∧ x7.s.m = x1.s.m ∧ x7.s.stk = x.s.stk ∧ x7.h = y.h ∧ x7.hb = y.hb ∧ x7.sp = y.sp ∧
      x7.s.r = y.s.r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx7, step3, step2, hk7]
  have gz : Steps3 P y x8 := by
    have a1 : Steps3 P y x7 := by rw [hx7]; exact go1 _ _ py (at_pc (hG4 0 _ (by simp)) (by simp <;> omega))
    have a2 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (at_pc (hG4 1 _ (by simp)) (by simp <;> omega))
    exact a1.trans a2
  refine ⟨x8, gA.trans (g45.trans (g56.trans (gy.trans gz))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx8, step3, step2, f7.1, callSite]; omega
  · simp [hx8, step3, step2, f7.2.2.2.2.2.2, r1]
  · intro j hj
    have := ob1 j hj
    rw [d6, f5.2.2.2.2.2.1] at this
    simpa [hx8, step3, step2, f7.2.2.2.2.1] using this
  · intro k hk hFk
    have := fr1 k (by intro j hj; rw [d6, f5.2.2.2.2.2.1]; exact hk j hj) hFk
    simp [hx8, step3, step2, f7.2.2.2.2.1, this, hb6, f5.2.2.1]
  · intro j hj; simp [hx8, step3, step2, f7.2.1, m1 j hj]
  · simp [hx8, step3, step2, f7.2.2.2.1, h7, h6, f5.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2.1, sp7, sp6, f5.2.2.2.1]
  · simp [hx8, step3, step2, f7.2.2.1]





/-- 仮引数が 3 つの呼び先の前処理(`str x0,[a]; str x1,[b]; str x2,[c]; str x8,[sdest]; str x15,[slim]`)。`preMem1_ok` の 3 引数版 -/
theorem preMem3_ok (a b c sdest slim : Nat) (V0 V1 V2 : W) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ sdest) (has : a ≠ slim) (hbd : b ≠ sdest) (hbs : b ≠ slim) (hcd : c ≠ sdest) (hcs : c ≠ slim)
    (hsl : sdest ≠ slim) (Pr : Nat → Prop) (r : Nat) (Good : HSt → Prop)
    (hgood : ∀ x2 : HSt, Pr (x2.s.m sdest).toNat → r ≤ (x2.s.m slim).toNat → x2.s.m a = V0 → x2.s.m b = V1 → x2.s.m c = V2 → Good x2) (g : Nat) :
    ∀ (P : Array I3), (∀ k z, (#[bb (I.str 0 a), bb (I.str 1 b), bb (I.str 2 c)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)])[k]? = some z → P[g + 1 + k]? = some z) →
      ∀ x1 : HSt, x1.s.pc = g + 1 → x1.s.m = (fun _ => 0) → x1.s.r 0 = V0 → x1.s.r 1 = V1 → x1.s.r 2 = V2 → Pr (x1.s.r 8).toNat → r ≤ (x1.s.r 15).toNat →
      ∃ x2 : HSt, Steps3 P x1 x2 ∧ x2.s.pc = g + 1 + (#[bb (I.str 0 a), bb (I.str 1 b), bb (I.str 2 c)] ++ #[bb (I.str 8 sdest), bb (I.str 15 slim)]).size ∧
        x2.s.m sdest = x1.s.r 8 ∧ x2.s.m slim = x1.s.r 15 ∧ x2.hb = x1.hb ∧ x2.h = x1.h ∧ x2.sp = x1.sp ∧
        x2.s.stk = x1.s.stk ∧ Good x2 := by
  intro P hP x1 hpc _ h0 h1 h2 hPr hr
  have q0 : P[g + 1 + 0]? = some (bb (I.str 0 a)) := hP 0 _ (by simp)
  have q1 : P[g + 1 + 1]? = some (bb (I.str 1 b)) := hP 1 _ (by simp)
  have q2 : P[g + 1 + 2]? = some (bb (I.str 2 c)) := hP 2 _ (by simp)
  have q3 : P[g + 1 + 3]? = some (bb (I.str 8 sdest)) := hP 3 _ (by simp)
  have q4 : P[g + 1 + 4]? = some (bb (I.str 15 slim)) := hP 4 _ (by simp)
  obtain ⟨u1, hu1⟩ : ∃ v, v = step3 (bb (I.str 0 a)) x1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ v, v = step3 (bb (I.str 1 b)) u1 := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ v, v = step3 (bb (I.str 2 c)) u2 := ⟨_, rfl⟩
  obtain ⟨u4, hu4⟩ : ∃ v, v = step3 (bb (I.str 8 sdest)) u3 := ⟨_, rfl⟩
  obtain ⟨u5, hu5⟩ : ∃ v, v = step3 (bb (I.str 15 slim)) u4 := ⟨_, rfl⟩
  have pu1 : u1.s.pc = g + 1 + 1 := by simp [hu1, bb, step3, step2, step, hpc]
  have pu2 : u2.s.pc = g + 1 + 2 := by simp [hu2, bb, step3, step2, step, pu1]
  have pu3 : u3.s.pc = g + 1 + 3 := by simp [hu3, bb, step3, step2, step, pu2]
  have pu4 : u4.s.pc = g + 1 + 4 := by simp [hu4, bb, step3, step2, step, pu3]
  have pu5 : u5.s.pc = g + 1 + 5 := by simp [hu5, bb, step3, step2, step, pu4]
  have gu : Steps3 P x1 u5 := by
    have a1 : Steps3 P x1 u1 := by rw [hu1]; exact go1 _ _ hpc (by simpa using q0)
    have a2 : Steps3 P u1 u2 := by rw [hu2]; exact go1 _ _ pu1 q1
    have a3 : Steps3 P u2 u3 := by rw [hu3]; exact go1 _ _ pu2 q2
    have a4 : Steps3 P u3 u4 := by rw [hu4]; exact go1 _ _ pu3 q3
    have a5 : Steps3 P u4 u5 := by rw [hu5]; exact go1 _ _ pu4 q4
    exact a1.trans (a2.trans (a3.trans (a4.trans a5)))
  have m1 : u5.s.m sdest = x1.s.r 8 := by
    simp [hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, hsl]
  have m2 : u5.s.m slim = x1.s.r 15 := by
    simp [hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set]
  have ma : u5.s.m a = V0 := by
    simp [hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, had, has, hab, hac, h0, hcd.symm, hbd.symm, hcs.symm, hbs.symm]
  have mb : u5.s.m b = V1 := by
    simp [hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, hbd, hbs, hbc, hab.symm, h1]
  have mc : u5.s.m c = V2 := by
    simp [hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step, St.set, hcd, hcs, hac.symm, hbc.symm, h2]
  have fu : u5.hb = x1.hb ∧ u5.h = x1.h ∧ u5.sp = x1.sp ∧ u5.s.stk = x1.s.stk := by
    simp [hu5, hu4, hu3, hu2, hu1, bb, step3, step2, step]
  refine ⟨u5, gu, by rw [pu5]; simp, m1, m2, fu.1, fu.2.1, fu.2.2.1, fu.2.2.2, hgood u5 ?_ ?_ ma mb mc⟩
  · rw [m1]; exact hPr
  · rw [m2]; exact hr


/-! ### 段 B: 文字列の仮引数 `s` を持つ再帰 `g : s n ? n < 1 : s / (g s (n - 1)) s` の呼びの契約 -/

def bSv : Nat := 16
def bLv : Nat := 24
def bN : Nat := 32
def bSd : Nat := 40
def bSl : Nat := 48
def bSc : Nat := 56
def bTot : Nat := 64
def bCap : Nat := 72
def bA1 : Nat := 80
def bA2 : Nat := 88
def bArg : Nat := 96
def bLd : Array I3 := #[bb (I.ldr 11 bSv), bb (I.ldr 12 bLv)]
def bStr (SV LV : W) : BIt := BIt.str bLd SV LV
def bSr (sh : Nat) (SV LV : W) (hS : Nat → BitVec 8) : Nat → Option (BitVec 8) := fun k => if SV.toNat ≤ k ∧ k < SV.toNat + LV.toNat * 2 ^ sh then some (hS k) else none
def bArgs : Array I3 := #[bb (I.ldr 0 bA1), bb (I.ldr 1 bA2), bb (I.ldr 2 bArg)]
def bInner (t : Int) : Array I3 := callSite bArgs bSc bCap t
def bCall (t : Int) : Array I3 := pre0 bSv bLv bA1 bA2 ++ intCall bN bArg (bInner t)
def bItems (t : Int) (sh : Nat) (SV LV : W) (hS : Nat → BitVec 8) (r : Nat) (ob : List (BitVec 8)) : List BIt := [BIt.call (bCall t) r ob (bSr sh SV LV hS), bStr SV LV]
def bPre : Array I3 := #[bb (I.str 0 bSv), bb (I.str 1 bLv), bb (I.str 2 bN)] ++ #[bb (I.str 8 bSd), bb (I.str 15 bSl)]
def bBase (sh : Nat) : Array I3 := buildCode sh bTot bSc bSd bSl bCap [bStr 0 0]
def bOff (sh : Nat) : Nat := 1 + bPre.size + 4 + (bBase sh).size + 1 + 15
def bT (sh : Nat) : Int := -((bOff sh : Int) + 20)
def bBodyC (sh : Nat) : Array I3 := buildCode sh bTot bSc bSd bSl bCap (bItems (bT sh) sh 0 0 (fun _ => 0) 0 [])
def bBodyAll (sh : Nat) : Array I3 := brGuard bN (bBase sh).size ++ (bBase sh ++ (#[bb (I.b ((bBodyC sh).size + 1))] ++ bBodyC sh))

theorem bFrame_eq_sizes (sh : Nat) : (fnFrame bPre (bBodyAll sh)).size = (bBase sh).size + (bBodyC sh).size + 11 + 2 := by
  simp [fnFrame, bBodyAll, brGuard, bPre, Array.size_append]; omega

def bEnvW (sh g : Nat) : Array I3 → Nat → Prop := fun P b =>
  (∀ k z, (fnFrame bPre (bBodyAll sh))[k]? = some z → P[g + k]? = some z) ∧
  ((∀ k z, (bCall (bT sh))[k]? = some z → P[b + k]? = some z) → (Int.ofNat (b + 4 + 11 + bArgs.size + 2) + bT sh).toNat = g)
def bEnvF (sh g : Nat) : Array I3 → Nat → Prop := FnEnv bArgs bPre (bBodyAll sh) bSc bCap (bT sh) g

theorem bCall_size (sh : Nat) : (bCall (bT sh)).size = 24 := by
  simp [bCall, pre0, intCall_size, bInner, callSite, bArgs]

theorem bUniq (sh : Nat) (hsh : sh = 0 ∨ sh = 2) : ∀ j, j < (fnFrame bPre (bBodyAll sh)).size →
    (∀ k, k < 24 → j + k < (fnFrame bPre (bBodyAll sh)).size → (fnFrame bPre (bBodyAll sh))[j + k]? = (bCall (bT sh))[k]?) → 6 ≤ j → j = bOff sh := by
  rcases hsh with rfl | rfl <;> decide +kernel


def bS : Nat → Prop := fun k => k = bSv ∨ k = bLv ∨ k = bN
def bM0 (SV LV V : W) : Nat → W := fun k => if k = bSv then SV else if k = bLv then LV else if k = bN then V else 0

theorem LdOkQ_bStr (SV LV V : W) : LdOkQ bS (bM0 SV LV V) (bStr SV LV) := by
  intro P b hP x hpc hS
  have q0 : P[b]? = some (bb (I.ldr 11 bSv)) := by simpa [bLd] using hP 0 _ (by simp [bLd])
  have q1 : P[b + 1]? = some (bb (I.ldr 12 bLv)) := hP 1 _ (by simp [bLd])
  obtain ⟨y1, hy1⟩ : ∃ y, y = step3 (bb (I.ldr 11 bSv)) x := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = step3 (bb (I.ldr 12 bLv)) y1 := ⟨_, rfl⟩
  have p1 : y1.s.pc = b + 1 := by simp [hy1, bb, step3, step2, step, hpc]
  have p2 : y2.s.pc = b + 2 := by simp [hy2, bb, step3, step2, step, p1]
  have hs1 : x.s.m bSv = SV := by have := hS bSv (Or.inl rfl); simpa [bM0] using this
  have hs2 : x.s.m bLv = LV := by have := hS bLv (Or.inr (Or.inl rfl)); simpa [bM0, bLv, bSv] using this
  have g2 : Steps3 P x y2 := by
    have a1 : Steps3 P x y1 := by rw [hy1]; exact go1 _ _ hpc (by simpa using q0)
    have a2 : Steps3 P y1 y2 := by rw [hy2]; exact go1 _ _ p1 q1
    exact a1.trans a2
  refine ⟨y2, g2, by rw [p2]; simp [bLd], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hy2, hy1, bb, step3, step2, step, St.set, hs1]
  · simp [hy2, hy1, bb, step3, step2, step, St.set, hs2]
  · simp [hy2, hy1, bb, step3, step2, step, St.set]
  · simp [hy2, hy1, bb, step3, step2, step]
  · simp [hy2, hy1, bb, step3, step2, step]
  · simp [hy2, hy1, bb, step3, step2, step]
  · simp [hy2, hy1, bb, step3, step2, step]
  · simp [hy2, hy1, bb, step3, step2, step]

theorem bFrame_size (sh : Nat) : (fnFrame bPre (bBodyAll sh)).size = (bBase sh).size + (bBodyC sh).size + 13 := by
  simp [fnFrame, bBodyAll, brGuard, bPre, Array.size_append]; omega

theorem bEnv_on' (sh g : Nat) (hsh : sh = 0 ∨ sh = 2) (P : Array I3)
    (hF1 : ∀ k z, (fnFrame bPre (bBodyAll sh))[k]? = some z → P[g + k]? = some z) :
    EnvOn (bEnvW sh g) P (g + 1 + bPre.size) (g + 1 + bPre.size + (bBodyAll sh).size) := by
  intro b' hlo hhi
  refine ⟨hF1, fun hP => ?_⟩
  have hsz := bFrame_size sh
  have hps : bPre.size = 5 := by decide
  have hcs := bCall_size sh
  have hbs : (bBodyAll sh).size = (bBase sh).size + (bBodyC sh).size + 5 := by
    simp [bBodyAll, brGuard, Array.size_append]; omega
  have hu := bUniq sh hsh (b' - g) (by rw [hsz]; omega) (by
    intro k hk hjk
    have h1 : (bCall (bT sh))[k]? = some ((bCall (bT sh))[k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have h2 : (fnFrame bPre (bBodyAll sh))[b' - g + k]? = some ((fnFrame bPre (bBodyAll sh))[b' - g + k]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have h3 := hP k _ h1
    have h4 := hF1 (b' - g + k) _ h2
    have h5 : g + (b' - g + k) = b' + k := by omega
    rw [h5, h3] at h4
    rw [h1, h2]
    have := Option.some.inj h4
    rw [this]) (by omega)
  have hb' : b' = g + bOff sh := by omega
  rw [hb']
  have e1 : bArgs.size = 3 := by decide
  simp only [bT, e1, Int.ofNat_eq_coe]
  omega


def bR (sh : Nat) (SV LV : W) (hS : Nat → BitVec 8) : Nat → Nat × List (BitVec 8)
  | 0 => (tw [bStr SV LV], outB sh hS [bStr SV LV])
  | v + 1 => (tw (bItems (bT sh) sh SV LV hS (bR sh SV LV hS v).1 (bR sh SV LV hS v).2), outB sh hS (bItems (bT sh) sh SV LV hS (bR sh SV LV hS v).1 (bR sh SV LV hS v).2))
def bPr (sh : Nat) (SV LV : W) (hS : Nat → BitVec 8) : Nat → Nat → Prop
  | 0 => NestPr sh (fun _ => False) (fun _ => True) [bStr SV LV]
  | v + 1 => NestPr sh (fun _ => False) (bPr sh SV LV hS v) (bItems (bT sh) sh SV LV hS (bR sh SV LV hS v).1 (bR sh SV LV hS v).2)

theorem bSS : ∀ k, bS k → k ≠ bTot ∧ k ≠ bSc ∧ k ≠ bSd ∧ k ≠ bSl ∧ k ≠ bCap := by
  rintro k (rfl | rfl | rfl) <;> decide

theorem bTmp_ok : ∀ j, (j = bArg ∨ j = bA1 ∨ j = bA2) → j ≠ bTot ∧ j ≠ bSc ∧ j ≠ bSd ∧ j ≠ bSl ∧ j ≠ bCap ∧ (∀ k, bS k → j ≠ k) := by
  rintro j (rfl | rfl | rfl)
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩; rintro k (rfl | rfl | rfl) <;> decide
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩; rintro k (rfl | rfl | rfl) <;> decide
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩; rintro k (rfl | rfl | rfl) <;> decide

theorem bBuildBase (sh : Nat) (hsh : sh = 0 ∨ sh = 2) (Env : Array I3 → Nat → Prop) (SV LV V : W) (hS : Nat → BitVec 8) :
    ∀ (P : Array I3) (b : Nat), EnvOn Env P b (b + (bBase sh).size) →
      (∀ k z, (bBase sh)[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, bS k → x.s.m k = bM0 SV LV V k) → BuildGood sh bSd bSl (fun _ => False) (fun _ => True) [bStr SV LV] x →
        (∀ k v, bSr sh SV LV hS k = some v → x.hb k = v) →
        tw [bStr SV LV] ≤ (x.s.m bSl).toNat → (outB sh hS [bStr SV LV]).length = tw [bStr SV LV] * 2 ^ sh →
        ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (bBase sh).size ∧ (y.s.r 1).toNat = tw [bStr SV LV] ∧
          (∀ j, j < tw [bStr SV LV] * 2 ^ sh → (outB sh hS [bStr SV LV])[j]? = some (y.hb ((x.s.m bSd).toNat + j))) ∧
          (∀ k, (∀ j, j < tw [bStr SV LV] * 2 ^ sh → k ≠ (x.s.m bSd).toNat + j) → ¬ (IntBuf [bStr SV LV] k ∨ False) → y.hb k = x.hb k) ∧
          y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.r 0 = x.s.m bSd := by
  intro P b hE hP x hpc hV hG hsr hle hob
  have hBase : bBase sh = buildCode sh bTot bSc bSd bSl bCap [bStr SV LV] := by
    simp [bBase, bStr, buildCode, cntCode, wrCode, capBlk, cntBlk, wrBlk, hasCall]
  rw [hBase] at hE hP ⊢
  refine buildBody_okQ bS (bM0 SV LV V) sh bTot bSc bSd bSl bCap (fun _ => False) Env (fun _ => True) (fun j => j = bArg ∨ j = bA1 ∨ j = bA2) hsh [bStr SV LV]
    ?hL ?hSS ?hTmb ?hcell ?hcc ?hcapc ?hcapcc ?hcapi ?hCO ?hob ?hFs ?hFi ?hnd ?hit ?his ?hil ?hid ?hen ?hdj ?hsb (outB sh hS [bStr SV LV]) (bSr sh SV LV hS) ?hobsr
    P b hE hP x hpc hV hG hsr hle hob
  case hL => intro it hit; simp at hit; subst hit; exact LdOkQ_bStr SV LV V
  case hSS => intro k hk; obtain ⟨a1, a2, a3, a4, a5⟩ := bSS k hk; exact ⟨a1, a2, a3, a4, a5, by simp [bStr], by simp [bStr]⟩
  case hTmb =>
    intro j hj; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := bTmp_ok j hj
    exact ⟨a1, a2, a3, a4, a5, by simp [bStr], by simp [bStr], a6⟩
  case hcell => decide
  case hcc => intro ld cc c h; simp [bStr] at h
  case hcapc => decide
  case hcapcc => intro ld cc c h; simp [bStr] at h
  case hcapi => intro ld c0 c1 en n h; simp [bStr] at h
  case hCO => intro it hit; simp at hit; subst hit; simp only [bStr, CallOkT]
  case hob => intro cl r ob sr h; simp [bStr] at h
  case hFs => intro ld s l h j hj; simp
  case hFi => intro ld c0 c1 en n h; simp [bStr] at h
  case hnd => simp [ccs, bStr]
  case hit => intro ld c0 c1 en n h; simp [bStr] at h
  case his => intro ld c0 c1 en n h; simp [bStr] at h
  case hil => intro ld c0 c1 en n h; simp [bStr] at h
  case hid => intro ld c0 c1 en n h; simp [bStr] at h
  case hen => intro ld c0 c1 en n h; simp [bStr] at h
  case hdj => simp [IntDisj, bStr]
  case hsb => intro ld s l h ld' c0 c1 en n h'; simp [bStr] at h'
  case hobsr =>
    intro hb hh
    simp only [outB, unitBytes, bStr, List.append_nil]
    apply List.map_congr_left
    intro j hj
    have hj' : j < LV.toNat * 2 ^ sh := List.mem_range.mp hj
    have := hh (SV.toNat + j) (hS (SV.toNat + j)) (by simp [bSr]; omega)
    simp [this]


theorem bBodyC_eq (sh : Nat) (SV LV : W) (hS : Nat → BitVec 8) (r : Nat) (ob : List (BitVec 8)) :
    bBodyC sh = buildCode sh bTot bSc bSd bSl bCap (bItems (bT sh) sh SV LV hS r ob) := by
  simp [bBodyC, bItems, bStr, buildCode, cntCode, wrCode, capBlk, cntBlk, wrBlk, hasCall]

theorem bBuildRec (sh : Nat) (hsh : sh = 0 ∨ sh = 2) (Env : Array I3 → Nat → Prop) (Prin : Nat → Prop) (SV LV V : W) (hS : Nat → BitVec 8) (r : Nat) (ob : List (BitVec 8))
    (hobl : ob.length = r * 2 ^ sh)
    (hcall : CallOkT sh bSc bCap (fun _ => False) (fun j => j = bArg ∨ j = bA1 ∨ j = bA2) bS (bM0 SV LV V) Env Prin (BIt.call (bCall (bT sh)) r ob (bSr sh SV LV hS))) :
    ∀ (P : Array I3) (b : Nat), EnvOn Env P b (b + (bBodyC sh).size) →
      (∀ k z, (bBodyC sh)[k]? = some z → P[b + k]? = some z) →
      ∀ x : HSt, x.s.pc = b → (∀ k, bS k → x.s.m k = bM0 SV LV V k) → BuildGood sh bSd bSl (fun _ => False) Prin (bItems (bT sh) sh SV LV hS r ob) x → (∀ k v, bSr sh SV LV hS k = some v → x.hb k = v) →
        tw (bItems (bT sh) sh SV LV hS r ob) ≤ (x.s.m bSl).toNat → (outB sh hS (bItems (bT sh) sh SV LV hS r ob)).length = tw (bItems (bT sh) sh SV LV hS r ob) * 2 ^ sh →
        ∃ y : HSt, Steps3 P x y ∧ y.s.pc = b + (bBodyC sh).size ∧ (y.s.r 1).toNat = tw (bItems (bT sh) sh SV LV hS r ob) ∧
          (∀ j, j < tw (bItems (bT sh) sh SV LV hS r ob) * 2 ^ sh → (outB sh hS (bItems (bT sh) sh SV LV hS r ob))[j]? = some (y.hb ((x.s.m bSd).toNat + j))) ∧
          (∀ k, (∀ j, j < tw (bItems (bT sh) sh SV LV hS r ob) * 2 ^ sh → k ≠ (x.s.m bSd).toNat + j) → ¬ (IntBuf (bItems (bT sh) sh SV LV hS r ob) k ∨ False) → y.hb k = x.hb k) ∧
          y.h = x.h ∧ y.sp = x.sp ∧ y.s.stk = x.s.stk ∧ y.s.r 0 = x.s.m bSd := by
  intro P b hE hP x hpc hV hG hsr hle hob
  rw [bBodyC_eq sh SV LV hS r ob] at hE hP ⊢
  refine buildBody_okQ bS (bM0 SV LV V) sh bTot bSc bSd bSl bCap (fun _ => False) Env Prin (fun j => j = bArg ∨ j = bA1 ∨ j = bA2) hsh (bItems (bT sh) sh SV LV hS r ob)
    ?hL ?hSS ?hTmb ?hcell ?hcc ?hcapc ?hcapcc ?hcapi ?hCO ?hob ?hFs ?hFi ?hnd ?hit ?his ?hil ?hid ?hen ?hdj ?hsb (outB sh hS (bItems (bT sh) sh SV LV hS r ob)) (bSr sh SV LV hS) ?hobsr
    P b hE hP x hpc hV hG hsr hle hob
  case hL =>
    intro it hit
    simp [bItems] at hit
    rcases hit with rfl | rfl
    · trivial
    · exact LdOkQ_bStr SV LV V
  case hSS => intro k hk; obtain ⟨a1, a2, a3, a4, a5⟩ := bSS k hk; exact ⟨a1, a2, a3, a4, a5, by simp [bItems, bStr], by simp [bItems, bStr]⟩
  case hTmb => intro j hj; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := bTmp_ok j hj; exact ⟨a1, a2, a3, a4, a5, by simp [bItems, bStr], by simp [bItems, bStr], a6⟩
  case hcell => decide
  case hcc => intro ld cc c h; simp [bItems, bStr] at h
  case hcapc => decide
  case hcapcc => intro ld cc c h; simp [bItems, bStr] at h
  case hcapi => intro ld c0 c1 en n h; simp [bItems, bStr] at h
  case hCO =>
    intro it hit
    simp [bItems] at hit
    rcases hit with rfl | rfl
    · exact hcall
    · simp only [bStr, CallOkT]
  case hob => intro cl r' ob' sr' h; simp [bItems, bStr] at h; obtain ⟨-, rfl, rfl, -⟩ := h; exact hobl
  case hFs => intro ld s l h j hj; simp
  case hFi => intro ld c0 c1 en n h; simp [bItems, bStr] at h
  case hnd => simp [ccs, bItems, bStr]
  case hit => intro ld c0 c1 en n h; simp [bItems, bStr] at h
  case his => intro ld c0 c1 en n h; simp [bItems, bStr] at h
  case hil => intro ld c0 c1 en n h; simp [bItems, bStr] at h
  case hid => intro ld c0 c1 en n h; simp [bItems, bStr] at h
  case hen => intro ld c0 c1 en n h; simp [bItems, bStr] at h
  case hdj => simp [IntDisj, bItems, bStr]
  case hsb => intro ld s l h ld' c0 c1 en n h'; simp [bItems, bStr] at h'
  case hobsr =>
    intro hb hh
    simp only [outB, unitBytes, bItems, bStr, List.append_nil]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j < LV.toNat * 2 ^ sh := List.mem_range.mp hj
    have := hh (SV.toNat + j) (hS (SV.toNat + j)) (by simp [bSr]; omega)
    simp [this]


theorem bBodyBase (sh g : Nat) (hsh : sh = 0 ∨ sh = 2) (SV LV V : W) (hS : Nat → BitVec 8) (hV : V.toInt < 1) :
    ∀ (P : Array I3), EnvOn (bEnvW sh g) P (g + 1 + bPre.size) (g + 1 + bPre.size + (bBodyAll sh).size) →
      (∀ k z, (bBodyAll sh)[k]? = some z → P[g + 1 + bPre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + bPre.size → (bPr sh SV LV hS 0 (x2.s.m bSd).toNat ∧ (∀ k, bS k → x2.s.m k = bM0 SV LV V k)) → (∀ k v, bSr sh SV LV hS k = some v → x2.hb k = v) →
        (bR sh SV LV hS 0).1 ≤ (x2.s.m bSl).toNat → (bR sh SV LV hS 0).2.length = (bR sh SV LV hS 0).1 * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + bPre.size + (bBodyAll sh).size ∧ (y.s.r 1).toNat = (bR sh SV LV hS 0).1 ∧
          (∀ j, j < (bR sh SV LV hS 0).1 * 2 ^ sh → (bR sh SV LV hS 0).2[j]? = some (y.hb ((x2.s.m bSd).toNat + j))) ∧
          (∀ k, (∀ j, j < (bR sh SV LV hS 0).1 * 2 ^ sh → k ≠ (x2.s.m bSd).toNat + j) → ¬ (fun _ => False) k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk := by
  intro P hEnv hP x2 hpc ⟨hN, hV2⟩ hsr hle hob
  have hall : ∀ k z, (brGuard bN (bBase sh).size ++ (bBase sh ++ (#[bb (I.b ((bBodyC sh).size + 1))] ++ bBodyC sh)))[k]? = some z → P[g + 1 + bPre.size + k]? = some z := hP
  obtain ⟨hG, hrest⟩ := hP_split hall
  obtain ⟨hB, hrest2⟩ := hP_split hrest
  obtain ⟨hJ, hC⟩ := hP_split hrest2
  have hgs : (brGuard bN (bBase sh).size).size = 4 := by simp [brGuard]
  obtain ⟨x4, g4, p4, m4, h4, hb4, sp4, k4, -⟩ := guard_ok P (g + 1 + bPre.size) bN (bBase sh).size x2 hG hpc
  have hN2 : x2.s.m bN = V := by have := hV2 bN (Or.inr (Or.inr rfl)); simpa [bM0, bN, bSv, bLv] using this
  have hlt : ¬ (1 ≤ (x2.s.m bN).toInt) := by rw [hN2]; omega
  rw [if_neg hlt] at p4
  have hx4 : ∀ k, bS k → x4.s.m k = bM0 SV LV V k := by rw [m4]; exact hV2
  have hEB : EnvOn (bEnvW sh g) P (g + 1 + bPre.size + 4) (g + 1 + bPre.size + 4 + (bBase sh).size) :=
    EnvOn_mono _ _ _ _ _ _ hEnv (by omega) (by simp [bBodyAll, brGuard, Array.size_append]; omega)
  have hG0 : BuildGood sh bSd bSl (fun _ => False) (fun _ => True) [bStr SV LV] x4 := by
    obtain ⟨n2, n3, n5, d6, d7, d8⟩ := hN
    unfold BuildGood
    rw [m4]
    refine ⟨?_, n2, n3, ?_, n5, d6, d7, d8⟩
    · intro cl r ob sr h; simp [bStr] at h
    · intro cl r ob sr h; simp [bStr] at h
  have hb0 : (bBase sh)[0]? = (bBase sh)[0]? := rfl
  obtain ⟨y, gy, py, r1, ob1, fr1, h1, sp1, k1, -⟩ := bBuildBase sh hsh (bEnvW sh g) SV LV V hS P (g + 1 + bPre.size + 4) hEB
    (fun k z hk => by have := hB k z hk; simpa [hgs, Nat.add_assoc] using this) x4 (by rw [p4]) hx4 hG0
    (by rw [hb4]; exact hsr) (by rw [m4]; exact hle) (by simpa [bR] using hob)
  obtain ⟨z, hz⟩ : ∃ z, z = step3 (bb (I.b ((bBodyC sh).size + 1))) y := ⟨_, rfl⟩
  have hjp : P[g + 1 + bPre.size + 4 + (bBase sh).size]? = some (bb (I.b ((bBodyC sh).size + 1))) := by
    have := hJ 0 (bb (I.b ((bBodyC sh).size + 1))) (by simp)
    simpa [hgs, Nat.add_assoc] using this
  have gz : Steps3 P y z := by rw [hz]; exact go1 _ _ py (by simpa using hjp)
  have ez : z = { y with s := { y.s with pc := y.s.pc + ((bBodyC sh).size + 1) } } := by rw [hz]; simp [bb, step3, step2, step]
  have hbs : (bBodyAll sh).size = (bBase sh).size + (bBodyC sh).size + 5 := by
    simp [bBodyAll, brGuard, Array.size_append]; omega
  refine ⟨z, (g4.trans gy).trans gz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ez]; simp [py, hbs]; omega
  · rw [ez]; simpa [bR] using r1
  · intro j hj
    rw [ez]; simp only
    have := ob1 j (by simpa [bR] using hj)
    simpa [bR, m4] using this
  · intro k hk hnk
    rw [ez]; simp only
    have := fr1 k (by intro j hj; have := hk j (by simpa [bR] using hj); rw [m4] at *; simpa using this)
      (gNoInt _ (by simp [bStr]) k)
    rw [this, hb4]
  · rw [ez]; simp only; rw [h1, h4]
  · rw [ez]; simp only; rw [sp1, sp4]
  · rw [ez]; simp only; rw [k1, k4]


theorem bBodyRec (sh g : Nat) (hsh : sh = 0 ∨ sh = 2) (SV LV V : W) (hS : Nat → BitVec 8) (hV : 1 ≤ V.toInt) (Prin : Nat → Prop) (r : Nat) (ob : List (BitVec 8))
    (hobl : ob.length = r * 2 ^ sh)
    (hcall : CallOkT sh bSc bCap (fun _ => False) (fun j => j = bArg ∨ j = bA1 ∨ j = bA2) bS (bM0 SV LV V) (bEnvW sh g) Prin (BIt.call (bCall (bT sh)) r ob (bSr sh SV LV hS))) :
    ∀ (P : Array I3), EnvOn (bEnvW sh g) P (g + 1 + bPre.size) (g + 1 + bPre.size + (bBodyAll sh).size) →
      (∀ k z, (bBodyAll sh)[k]? = some z → P[g + 1 + bPre.size + k]? = some z) →
      ∀ x2 : HSt, x2.s.pc = g + 1 + bPre.size → (NestPr sh (fun _ => False) Prin (bItems (bT sh) sh SV LV hS r ob) (x2.s.m bSd).toNat ∧ (∀ k, bS k → x2.s.m k = bM0 SV LV V k)) → (∀ k v, bSr sh SV LV hS k = some v → x2.hb k = v) →
        tw (bItems (bT sh) sh SV LV hS r ob) ≤ (x2.s.m bSl).toNat → (outB sh hS (bItems (bT sh) sh SV LV hS r ob)).length = tw (bItems (bT sh) sh SV LV hS r ob) * 2 ^ sh →
        ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + bPre.size + (bBodyAll sh).size ∧ (y.s.r 1).toNat = tw (bItems (bT sh) sh SV LV hS r ob) ∧
          (∀ j, j < tw (bItems (bT sh) sh SV LV hS r ob) * 2 ^ sh → (outB sh hS (bItems (bT sh) sh SV LV hS r ob))[j]? = some (y.hb ((x2.s.m bSd).toNat + j))) ∧
          (∀ k, (∀ j, j < tw (bItems (bT sh) sh SV LV hS r ob) * 2 ^ sh → k ≠ (x2.s.m bSd).toNat + j) → ¬ (fun _ => False) k → y.hb k = x2.hb k) ∧
          y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk := by
  intro P hEnv hP x2 hpc ⟨hN, hV2⟩ hsr hle hob
  have hall : ∀ k z, (brGuard bN (bBase sh).size ++ (bBase sh ++ (#[bb (I.b ((bBodyC sh).size + 1))] ++ bBodyC sh)))[k]? = some z → P[g + 1 + bPre.size + k]? = some z := hP
  obtain ⟨hG, hrest⟩ := hP_split hall
  obtain ⟨hB, hrest2⟩ := hP_split hrest
  obtain ⟨hJ, hC⟩ := hP_split hrest2
  have hgs : (brGuard bN (bBase sh).size).size = 4 := by simp [brGuard]
  obtain ⟨x4, g4, p4, m4, h4, hb4, sp4, k4, -⟩ := guard_ok P (g + 1 + bPre.size) bN (bBase sh).size x2 hG hpc
  have hN2 : x2.s.m bN = V := by have := hV2 bN (Or.inr (Or.inr rfl)); simpa [bM0, bN, bSv, bLv] using this
  have hge : 1 ≤ (x2.s.m bN).toInt := by rw [hN2]; exact hV
  rw [if_pos hge] at p4
  have hx4 : ∀ k, bS k → x4.s.m k = bM0 SV LV V k := by rw [m4]; exact hV2
  have hbs : (bBodyAll sh).size = (bBase sh).size + (bBodyC sh).size + 5 := by
    simp [bBodyAll, brGuard, Array.size_append]; omega
  have hEB : EnvOn (bEnvW sh g) P (g + 1 + bPre.size + 5 + (bBase sh).size) (g + 1 + bPre.size + 5 + (bBase sh).size + (bBodyC sh).size) :=
    EnvOn_mono _ _ _ _ _ _ hEnv (by omega) (by omega)
  obtain ⟨n2, n3, n5, d6, d7, d8⟩ := hN
  have hG0 : BuildGood sh bSd bSl (fun _ => False) Prin (bItems (bT sh) sh SV LV hS r ob) x4 := by
    unfold BuildGood
    rw [m4]
    refine ⟨?_, n2, n3, ?_, n5, d6, d7, d8⟩
    · intro cl r' ob' sr' hm
      have := call_r_le (bItems (bT sh) sh SV LV hS r ob) cl r' ob' sr' hm
      omega
    · intro cl r' ob' sr' hm k v hv
      rw [hbUpd_other]
      · rw [hb4]
        simp [bItems, bStr] at hm
        obtain ⟨-, -, -, rfl⟩ := hm
        exact hsr k v hv
      · intro ld c0 c1 en n hmi; simp [bItems, bStr] at hmi
  obtain ⟨y, gy, py, r1, ob1, fr1, h1, sp1, k1, -⟩ := bBuildRec sh hsh (bEnvW sh g) Prin SV LV V hS r ob hobl hcall P (g + 1 + bPre.size + 5 + (bBase sh).size) hEB
    (fun k z hk => by
      have := hC k z hk
      simp only [hgs, Array.size_singleton] at this
      have e : g + 1 + bPre.size + 4 + (bBase sh).size + 1 + k = g + 1 + bPre.size + 5 + (bBase sh).size + k := by omega
      rw [← e]; exact this) x4 p4 hx4 hG0
    (by rw [hb4]; exact hsr) (by rw [m4]; exact hle) hob
  refine ⟨y, g4.trans gy, ?_, r1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [py, hbs]; omega
  · intro j hj; have := ob1 j hj; rwa [m4] at this
  · intro k hk hnk
    have := fr1 k (by intro j hj; have := hk j hj; rw [m4] at *; simpa using this)
      (gNoInt _ (by simp [bItems, bStr]) k)
    rw [this, hb4]
  · rw [h1, h4]
  · rw [sp1, sp4]
  · rw [k1, k4]


theorem CallOkT_Smono (sh scur cap : Nat) (Fr Tmp : Nat → Prop) (S1 S2 : Nat → Prop) (M01 M02 : Nat → W)
    (Env : Array I3 → Nat → Prop) (Pr : Nat → Prop) (hS : ∀ k, S1 k → S2 k) (hM : ∀ k, S1 k → M01 k = M02 k) :
    ∀ it, CallOkT sh scur cap Fr Tmp S1 M01 Env Pr it → CallOkT sh scur cap Fr Tmp S2 M02 Env Pr it
  | .call cl r ob sr, h => by
    intro P b hEn hcl x hpc hPr hsr hr hob hSx
    exact h P b hEn hcl x hpc hPr hsr hr hob (fun k hk => by rw [hM k hk]; exact hSx k (hS k hk))
  | .str .., _ => by simp only [CallOkT]
  | .chr .., _ => by simp only [CallOkT]
  | .int .., _ => by simp only [CallOkT]

theorem bR_fst (sh : Nat) (SV LV : W) (hS : Nat → BitVec 8) : ∀ v, (bR sh SV LV hS v).1 = (v + 1) * LV.toNat
  | 0 => by simp [bR, tw, bStr]
  | v + 1 => by
      have := bR_fst sh SV LV hS v
      simp [bR, tw, bItems, bStr, this, Nat.add_mul]

theorem bR_len (sh : Nat) (SV LV : W) (hS : Nat → BitVec 8) : ∀ w, (bR sh SV LV hS w).2.length = (bR sh SV LV hS w).1 * 2 ^ sh
  | 0 => by
      simp only [bR]
      exact outB_len sh hS [bStr SV LV] (by simp [bStr])
  | w + 1 => by
      simp only [bR]
      refine outB_len sh hS _ ?_
      intro cl r ob sr h
      simp [bItems, bStr] at h
      obtain ⟨-, rfl, rfl, -⟩ := h
      exact bR_len sh SV LV hS w

def bKS : Nat → Prop := fun k => k = bA1 ∨ k = bA2 ∨ k = bArg
def bMK (SV LV : W) (v : Nat) : Nat → W := fun k => if k = bA1 then SV else if k = bA2 then LV else if k = bArg then BitVec.ofNat 64 v else 0

def bKC (sh g : Nat) (SV LV : W) (hS : Nat → BitVec 8) (v : Nat) : Prop :=
  CallOkT sh bSc bCap (fun _ => False) (fun _ => False) bKS (bMK SV LV v) (bEnvF sh g) (bPr sh SV LV hS v)
    (BIt.call (bInner (bT sh)) (bR sh SV LV hS v).1 (bR sh SV LV hS v).2 (bSr sh SV LV hS))

def bHB (sh g : Nat) (SV LV : W) (hS : Nat → BitVec 8) (v : Nat) : Prop :=
  ∀ (P : Array I3), EnvOn (bEnvW sh g) P (g + 1 + bPre.size) (g + 1 + bPre.size + (bBodyAll sh).size) →
    (∀ k z, (bBodyAll sh)[k]? = some z → P[g + 1 + bPre.size + k]? = some z) →
    ∀ x2 : HSt, x2.s.pc = g + 1 + bPre.size → (bPr sh SV LV hS v (x2.s.m bSd).toNat ∧ (∀ k, bS k → x2.s.m k = bM0 SV LV (BitVec.ofNat 64 v) k)) →
      (∀ k v', bSr sh SV LV hS k = some v' → x2.hb k = v') →
      (bR sh SV LV hS v).1 ≤ (x2.s.m bSl).toNat → (bR sh SV LV hS v).2.length = (bR sh SV LV hS v).1 * 2 ^ sh →
      ∃ y : HSt, Steps3 P x2 y ∧ y.s.pc = g + 1 + bPre.size + (bBodyAll sh).size ∧ (y.s.r 1).toNat = (bR sh SV LV hS v).1 ∧
        (∀ j, j < (bR sh SV LV hS v).1 * 2 ^ sh → (bR sh SV LV hS v).2[j]? = some (y.hb ((x2.s.m bSd).toNat + j))) ∧
        (∀ k, (∀ j, j < (bR sh SV LV hS v).1 * 2 ^ sh → k ≠ (x2.s.m bSd).toNat + j) → ¬ (fun _ => False) k → y.hb k = x2.hb k) ∧
        y.h = x2.h ∧ y.sp = x2.sp ∧ y.s.stk = x2.s.stk

theorem bKC_of_HB (sh g : Nat) (SV LV : W) (hS : Nat → BitVec 8) (v : Nat) (hsh : sh = 0 ∨ sh = 2) (hv : v + 1 < 2 ^ 62)
    (hB : bHB sh g SV LV hS v) : bKC sh g SV LV hS v := by
  unfold bKC
  refine callFnQ3_ok sh bSc bCap (fun _ => False) (bPr sh SV LV hS v) (fun _ => False) bKS (bMK SV LV v) (by simp) (by simp) (bEnvW sh g)
    (fun v0 v1 v2 => v0 = SV ∧ v1 = LV ∧ v2 = BitVec.ofNat 64 v) bArgs bPre (bBodyAll sh) (bT sh) g (bR sh SV LV hS v).1 (bR sh SV LV hS v).2 (bSr sh SV LV hS) bSd bSl
    (fun x2 => bPr sh SV LV hS v (x2.s.m bSd).toNat ∧ (∀ k, bS k → x2.s.m k = bM0 SV LV (BitVec.ofNat 64 v) k)) ?hargs ?hpre ?hEI ?hbody
  case hargs =>
    intro P b hP x hpc hSx
    have p0 : P[b]? = some (bb (I.ldr 0 bA1)) := by simpa [bArgs] using hP 0 _ (by simp [bArgs])
    have p1 : P[b + 1]? = some (bb (I.ldr 1 bA2)) := hP 1 _ (by simp [bArgs])
    have p2 : P[b + 2]? = some (bb (I.ldr 2 bArg)) := hP 2 _ (by simp [bArgs])
    have h1 := hSx bA1 (Or.inl rfl)
    have h2 := hSx bA2 (Or.inr (Or.inl rfl))
    have h3 := hSx bArg (Or.inr (Or.inr rfl))
    simp only [bMK, bA1, bA2, bArg] at h1 h2 h3
    simp at h1 h2 h3
    obtain ⟨y1, hy1⟩ : ∃ y, y = step3 (bb (I.ldr 0 bA1)) x := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y, y = step3 (bb (I.ldr 1 bA2)) y1 := ⟨_, rfl⟩
    obtain ⟨y3, hy3⟩ : ∃ y, y = step3 (bb (I.ldr 2 bArg)) y2 := ⟨_, rfl⟩
    have e1 : y1.s.pc = b + 1 := by simp [hy1, bb, step3, step2, step, hpc]
    have e2 : y2.s.pc = b + 2 := by simp [hy2, bb, step3, step2, step, e1]
    have e3 : y3.s.pc = b + 3 := by simp [hy3, bb, step3, step2, step, e2]
    have g3 : Steps3 P x y3 := by
      have a1 : Steps3 P x y1 := by rw [hy1]; exact go1 _ _ hpc (by simpa using p0)
      have a2 : Steps3 P y1 y2 := by rw [hy2]; exact go1 _ _ e1 p1
      have a3 : Steps3 P y2 y3 := by rw [hy3]; exact go1 _ _ e2 p2
      exact a1.trans (a2.trans a3)
    refine ⟨y3, g3, by rw [e3]; simp [bArgs], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; simp [hy3, hy2, hy1, bb, step3, step2, step, St.set]
    · simp [hy3, hy2, hy1, bb, step3, step2, step]
    · simp [hy3, hy2, hy1, bb, step3, step2, step]
    · simp [hy3, hy2, hy1, bb, step3, step2, step]
    · simp [hy3, hy2, hy1, bb, step3, step2, step]
    · refine ⟨?_, ?_, ?_⟩
      · simp [hy3, hy2, hy1, bb, step3, step2, step, St.set, bA1, bA2, bArg, h1]
      · simp [hy3, hy2, hy1, bb, step3, step2, step, St.set, bA1, bA2, bArg, h2]
      · simp [hy3, hy2, hy1, bb, step3, step2, step, St.set, bA1, bA2, bArg, h3]
  case hpre =>
    intro P hP x1 hpc hm hRQ hPr hr
    obtain ⟨h0, h1, h2⟩ := hRQ
    exact preMem3_ok bSv bLv bN bSd bSl SV LV (BitVec.ofNat 64 v) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (bPr sh SV LV hS v) (bR sh SV LV hS v).1
      (fun x2 => bPr sh SV LV hS v (x2.s.m bSd).toNat ∧ (∀ k, bS k → x2.s.m k = bM0 SV LV (BitVec.ofNat 64 v) k))
      (fun x2 hP' _ ha hb hc => ⟨hP', by
        rintro k (rfl | rfl | rfl)
        · simpa [bM0] using ha
        · simpa [bM0, bSv, bLv] using hb
        · simpa [bM0, bSv, bLv, bN] using hc⟩) g P hP x1 hpc hm h0 h1 h2 hPr hr
  case hEI => intro P b hF; exact bEnv_on' sh g hsh P hF.1
  case hbody => exact hB

theorem bCallOk (sh g : Nat) (SV LV : W) (hS : Nat → BitVec 8) (w : Nat) (hw : w + 1 < 2 ^ 62) (hK : bKC sh g SV LV hS w) :
    CallOkT sh bSc bCap (fun _ => False) (fun j => j = bArg ∨ j = bA1 ∨ j = bA2) bS (bM0 SV LV (BitVec.ofNat 64 (w + 1))) (bEnvW sh g) (bPr sh SV LV hS w)
      (BIt.call (bCall (bT sh)) (bR sh SV LV hS w).1 (bR sh SV LV hS w).2 (bSr sh SV LV hS)) := by
  have e : intArg (BitVec.ofNat 64 (w + 1)) = BitVec.ofNat 64 w := intArg_ofNat w hw
  refine intCallP_ok sh bSc bCap (fun _ => False) (fun j => j = bArg) bS (bM0 SV LV (BitVec.ofNat 64 (w + 1))) (bEnvW sh g) (bEnvF sh g) (bPr sh SV LV hS w)
    bSv bLv bA1 bA2 bN bArg (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) (by simp [bS, bSv, bLv, bN, bArg]) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [bS, bSv, bLv, bN, bA1]) (by simp [bS, bSv, bLv, bN, bA2]) (bInner (bT sh)) _ _ _ ?hEnv ?hskip ?hcont
  case hEnv =>
    intro P b0 hW hP
    exact ⟨hW.1, fun _ => hW.2 hP⟩
  case hskip =>
    intro h
    exfalso
    have hm : m0p (bM0 SV LV (BitVec.ofNat 64 (w + 1))) bA1 bA2 (bM0 SV LV (BitVec.ofNat 64 (w + 1)) bSv) (bM0 SV LV (BitVec.ofNat 64 (w + 1)) bLv) bN
        = BitVec.ofNat 64 (w + 1) := by
      simp [m0p, bM0, bA1, bA2, bN, bSv, bLv]
    rw [hm, e] at h
    have h2 := congrArg BitVec.toNat h
    simp [NICHE, BitVec.toNat_ofNat] at h2
    omega
  case hcont =>
    intro _
    refine CallOkT_Smono sh bSc bCap _ _ bKS _ (bMK SV LV w) _ _ _ ?_ ?_ _ (CallOkT_tmp sh bSc bCap _ _ _ _ _ _ _ (fun j hj => hj.elim) _ hK)
    · intro k hk; rcases hk with rfl | rfl | rfl <;> simp [bS, bA1, bA2, bArg]
    · intro k hk
      have hm : m0p (bM0 SV LV (BitVec.ofNat 64 (w + 1))) bA1 bA2 (bM0 SV LV (BitVec.ofNat 64 (w + 1)) bSv) (bM0 SV LV (BitVec.ofNat 64 (w + 1)) bLv) bN
          = BitVec.ofNat 64 (w + 1) := by
        simp [m0p, bM0, bA1, bA2, bN, bSv, bLv]
      rcases hk with rfl | rfl | rfl
      · simp [bMK, m0p, bM0, bA1, bA2, bSv, bLv, bN, bArg]
      · simp [bMK, m0p, bM0, bA1, bA2, bSv, bLv, bN, bArg]
      · simp [bMK, m0p, bM0, bA1, bA2, bSv, bLv, bN, bArg, e]

theorem bHB_zero (sh g : Nat) (SV LV : W) (hS : Nat → BitVec 8) (hsh : sh = 0 ∨ sh = 2) : bHB sh g SV LV hS 0 := by
  intro P hE hP x2 hpc hg hsr hle hob
  exact bBodyBase sh g hsh SV LV (BitVec.ofNat 64 0) hS (by decide) P hE hP x2 hpc hg hsr hle hob

theorem bHB_succ (sh g : Nat) (SV LV : W) (hS : Nat → BitVec 8) (w : Nat) (hsh : sh = 0 ∨ sh = 2) (hw : w + 1 + 1 < 2 ^ 62)
    (hK : bKC sh g SV LV hS w) : bHB sh g SV LV hS (w + 1) := by
  intro P hE hP x2 hpc hg hsr hle hob
  have hV : 1 ≤ (BitVec.ofNat 64 (w + 1)).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
  exact bBodyRec sh g hsh SV LV (BitVec.ofNat 64 (w + 1)) hS hV (bPr sh SV LV hS w) (bR sh SV LV hS w).1 (bR sh SV LV hS w).2 (bR_len sh SV LV hS w)
    (bCallOk sh g SV LV hS w (by omega) hK) P hE hP x2 hpc hg hsr hle hob

/-- 再帰する関数 `g : s n ? …`(深さ `v` = 引数 `n` の値、文字列 `s` は任意の長さ)の、自分への呼びの契約は、任意の深さで成り立つ -/
theorem bK_all (sh g : Nat) (SV LV : W) (hS : Nat → BitVec 8) (hsh : sh = 0 ∨ sh = 2) : ∀ v, v + 1 < 2 ^ 62 → bHB sh g SV LV hS v ∧ bKC sh g SV LV hS v := by
  intro v
  induction v with
  | zero => intro hv; exact ⟨bHB_zero sh g SV LV hS hsh, bKC_of_HB sh g SV LV hS 0 hsh hv (bHB_zero sh g SV LV hS hsh)⟩
  | succ w ih =>
    intro hv
    have hK := (ih (by omega)).2
    have hB := bHB_succ sh g SV LV hS w hsh hv hK
    exact ⟨hB, bKC_of_HB sh g SV LV hS (w + 1) hsh hv hB⟩

#print axioms bK_all


theorem bnd1 (v c a : Nat) (hca : c ≤ a) : (v + 2) * c ≤ (2 * v + 5) * a := Nat.mul_le_mul (by omega) hca

theorem bnd2 (v c u a : Nat) (h : c + u = a) : (v + 2) * c + u ≤ (v + 3) * (v + 3) * a := by
  have h1 : (v + 2) * c + u ≤ (v + 2) * (c + u) := by
    rw [Nat.mul_add]
    have : u ≤ (v + 2) * u := Nat.le_mul_of_pos_left u (by omega)
    omega
  have h2 : (v + 2) * (c + u) ≤ (v + 3) * (v + 3) * (c + u) :=
    Nat.mul_le_mul_right _ (by have := Nat.le_mul_self (v + 3); omega)
  rw [h] at h1 h2
  omega

theorem bPr_of (sh : Nat) (SV LV : W) (hS : Nat → BitVec 8) : ∀ v D, SV.toNat + LV.toNat * 2 ^ sh ≤ D →
    D + (v + 2) * (v + 2) * ((LV.toNat + 1) * 2 ^ sh) < 2 ^ 64 → bPr sh SV LV hS v D
  | 0, D, h1, h2 => by
      simp only [bPr]
      have hw : 0 < 2 ^ sh := Nat.two_pow_pos sh
      have hc : LV.toNat * 2 ^ sh + 2 ^ sh = (LV.toNat + 1) * 2 ^ sh := by rw [Nat.add_mul]; omega
      have hq : (LV.toNat + 1) * 2 ^ sh ≤ (0 + 2) * (0 + 2) * ((LV.toNat + 1) * 2 ^ sh) := Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨fun j _ => id, ?_, ?_, ?_, ?_, ?_⟩
      · intro cl r ob sr h; simp [bStr] at h
      · intro D' _ _; trivial
      · simp [tw, bStr]; omega
      · intro ld s l h
        simp [bStr] at h
        obtain ⟨-, hs, hl⟩ := h
        subst hs; subst hl
        simp [tw, bStr]
        refine ⟨by omega, by omega⟩
      · intro ld c0 c1 en n h; simp [bStr] at h
  | v + 1, D, h1, h2 => by
      simp only [bPr]
      have hw : 0 < 2 ^ sh := Nat.two_pow_pos sh
      have ht : tw (bItems (bT sh) sh SV LV hS (bR sh SV LV hS v).1 (bR sh SV LV hS v).2) = (v + 2) * LV.toNat := by
        simp [tw, bItems, bStr, bR_fst, Nat.add_mul]; omega
      have hc : LV.toNat * 2 ^ sh + 2 ^ sh = (LV.toNat + 1) * 2 ^ sh := by rw [Nat.add_mul]; omega
      have htu : (v + 2) * LV.toNat * 2 ^ sh = (v + 2) * (LV.toNat * 2 ^ sh) := Nat.mul_assoc _ _ _
      have b1 := bnd1 v (LV.toNat * 2 ^ sh) ((LV.toNat + 1) * 2 ^ sh) (by omega)
      have b2 := bnd2 v (LV.toNat * 2 ^ sh) (2 ^ sh) ((LV.toNat + 1) * 2 ^ sh) hc
      have hq : (v + 1 + 2) * (v + 1 + 2) * ((LV.toNat + 1) * 2 ^ sh) = (v + 2) * (v + 2) * ((LV.toNat + 1) * 2 ^ sh) + (2 * v + 5) * ((LV.toNat + 1) * 2 ^ sh) := by
        have : (v + 1 + 2) * (v + 1 + 2) = (v + 2) * (v + 2) + (2 * v + 5) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [this, Nat.add_mul]
      refine ⟨fun j _ => id, ?_, ?_, ?_, ?_, ?_⟩
      · intro cl r ob sr h k v' hk
        simp [bItems, bStr] at h
        obtain ⟨-, -, -, rfl⟩ := h
        simp [bSr] at hk
        obtain ⟨⟨hk1, hk2⟩, -⟩ := hk
        refine ⟨id, fun j _ => by omega⟩
      · intro D' hD1 hD2
        rw [ht, htu] at hD2
        apply bPr_of sh SV LV hS v D' (by omega)
        omega
      · rw [ht]
        have e : ((v + 2) * LV.toNat + 1) * 2 ^ sh = (v + 2) * (LV.toNat * 2 ^ sh) + 2 ^ sh := by
          rw [Nat.add_mul, htu]; omega
        have b3 : (v + 2) * (LV.toNat * 2 ^ sh) + 2 ^ sh ≤ (v + 3) * (v + 3) * ((LV.toNat + 1) * 2 ^ sh) := bnd2 v _ _ _ hc
        have b4 : (v + 3) * (v + 3) * ((LV.toNat + 1) * 2 ^ sh) = (v + 1 + 2) * (v + 1 + 2) * ((LV.toNat + 1) * 2 ^ sh) := rfl
        omega
      · intro ld s l h
        simp [bItems, bStr] at h
        obtain ⟨-, hs, hl⟩ := h
        subst hs; subst hl
        rw [ht]
        simp
        refine ⟨by omega, by omega⟩
      · intro ld c0 c1 en n h; simp [bItems, bStr] at h


/-- `g`(段 B)を `bl` から直に呼ぶ契約(`x0` = 文字列の ptr、`x1` = その長さ、`x2` = 深さ、`x8` = 置き場、`x15` = 入る個数) -/
theorem b_call_ok (sh g v : Nat) (SV LV : W) (hS : Nat → BitVec 8) (hsh : sh = 0 ∨ sh = 2) (hv : v + 1 < 2 ^ 62) (hB : bHB sh g SV LV hS v)
    (t : Int) (P : Array I3) (pcb : Nat)
    (hG : ∀ k z, (fnFrame bPre (bBodyAll sh))[k]? = some z → P[g + k]? = some z)
    (hbl : P[pcb]? = some (I3.base (I2.bl t))) (hg : (Int.ofNat pcb + t).toNat = g)
    (x : HSt) (hpc : x.s.pc = pcb) (hr0 : x.s.r 0 = SV) (hr1 : x.s.r 1 = LV) (hr2 : x.s.r 2 = BitVec.ofNat 64 v)
    (hPr : bPr sh SV LV hS v (x.s.r 8).toNat) (hsr : ∀ k v', bSr sh SV LV hS k = some v' → x.hb k = v')
    (hlim : (bR sh SV LV hS v).1 ≤ (x.s.r 15).toNat) :
    ∃ z : HSt, Steps3 P x z ∧ z.s.pc = pcb + 1 ∧ (z.s.r 1).toNat = (bR sh SV LV hS v).1 ∧ z.s.m = x.s.m ∧
      z.h = x.h ∧ z.sp = x.sp ∧ z.s.stk = x.s.stk := by
  obtain ⟨hE, hG2⟩ := hP_split hG
  obtain ⟨hPre, hG3⟩ := hP_split hG2
  obtain ⟨hBody, hG4⟩ := hP_split hG3
  obtain ⟨x4, hx4⟩ : ∃ v, v = step3 (I3.base (I2.bl t)) x := ⟨_, rfl⟩
  obtain ⟨x5, hx5⟩ : ∃ v, v = step3 (I3.base I2.enter) x4 := ⟨_, rfl⟩
  have p4 : x4.s.pc = g := by rw [← hg]; simp [hx4, step3, step2, hpc]
  have p5 : x5.s.pc = g + 1 := by simp [hx5, step3, step2, p4]
  have g4 : Steps3 P x x4 := by rw [hx4]; exact go1 _ _ hpc hbl
  have g45 : Steps3 P x4 x5 := by rw [hx5]; exact go1 _ _ p4 (at_pc (hE 0 _ (by simp)) (by omega))
  have f4 : x4.s.m = x.s.m ∧ x4.h = x.h ∧ x4.hb = x.hb ∧ x4.sp = x.sp ∧ x4.s.stk = x.s.stk ∧ x4.s.r 8 = x.s.r 8 ∧
      x4.s.r 15 = x.s.r 15 ∧ x4.s.r 0 = x.s.r 0 ∧ x4.s.lr = pcb + 1 ∧ x4.s.r 1 = x.s.r 1 ∧ x4.s.r 2 = x.s.r 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx4, step3, step2, hpc]
  have f5 : x5.s.m = (fun _ => 0) ∧ x5.h = x.h ∧ x5.hb = x.hb ∧ x5.sp = x.sp ∧ x5.s.stk = (x.s.m, pcb + 1) :: x.s.stk ∧
      x5.s.r 8 = x.s.r 8 ∧ x5.s.r 15 = x.s.r 15 ∧ x5.s.r 0 = x.s.r 0 ∧ x5.s.r 1 = x.s.r 1 ∧ x5.s.r 2 = x.s.r 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx5, step3, step2, f4]
  obtain ⟨x6, g56, p6, d6, s6, hb6, h6, sp6, k6, good⟩ :=
    preMem3_ok bSv bLv bN bSd bSl SV LV (BitVec.ofNat 64 v) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (bPr sh SV LV hS v) (bR sh SV LV hS v).1
      (fun x2 => bPr sh SV LV hS v (x2.s.m bSd).toNat ∧ (∀ k, bS k → x2.s.m k = bM0 SV LV (BitVec.ofNat 64 v) k))
      (fun x2 hP' _ ha hb hc => ⟨hP', by
        rintro k (rfl | rfl | rfl)
        · simpa [bM0] using ha
        · simpa [bM0, bSv, bLv] using hb
        · simpa [bM0, bSv, bLv, bN] using hc⟩) g P (fun k z hk => at_pc (hPre k z hk) (by simp <;> omega)) x5 p5 f5.1
      (by rw [f5.2.2.2.2.2.2.2.1]; exact hr0) (by rw [f5.2.2.2.2.2.2.2.2.1]; exact hr1) (by rw [f5.2.2.2.2.2.2.2.2.2]; exact hr2)
      (by rw [f5.2.2.2.2.2.1]; exact hPr) (by rw [f5.2.2.2.2.2.2.1]; exact hlim)
  have hsr' : ∀ k v', bSr sh SV LV hS k = some v' → x6.hb k = v' := fun k v' hv' => by rw [hb6, f5.2.2.1]; exact hsr k v' hv'
  have hr' : (bR sh SV LV hS v).1 ≤ (x6.s.m bSl).toNat := by rw [s6, f5.2.2.2.2.2.2.1]; exact hlim
  obtain ⟨y, gy, py, r1, -, -, h7, sp7, k7⟩ := hB P (bEnv_on' sh g hsh P hG)
    (fun k z hk => at_pc (hBody k z hk) (by simp <;> omega)) x6 p6 good hsr' hr' (bR_len sh SV LV hS v)
  obtain ⟨x7, hx7⟩ : ∃ v, v = step3 (I3.base I2.leave) y := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = step3 (I3.base I2.ret) x7 := ⟨_, rfl⟩
  have hk7 : y.s.stk = (x.s.m, pcb + 1) :: x.s.stk := by rw [k7, k6, f5.2.2.2.2.1]
  have p7 : x7.s.pc = g + 1 + bPre.size + (bBodyAll sh).size + 1 := by simp [hx7, step3, step2, hk7, py]
  have f7 : x7.s.lr = pcb + 1 ∧ x7.s.m = x.s.m ∧ x7.s.stk = x.s.stk ∧ x7.h = y.h ∧ x7.sp = y.sp ∧
      x7.s.r = y.s.r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hx7, step3, step2, hk7]
  have gz : Steps3 P y x8 := by
    have a1 : Steps3 P y x7 := by rw [hx7]; exact go1 _ _ py (at_pc (hG4 0 _ (by simp)) (by simp <;> omega))
    have a2 : Steps3 P x7 x8 := by rw [hx8]; exact go1 _ _ p7 (at_pc (hG4 1 _ (by simp)) (by simp <;> omega))
    exact a1.trans a2
  refine ⟨x8, g4.trans (g45.trans (g56.trans (gy.trans gz))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx8, step3, step2, f7.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.2, r1]
  · simp [hx8, step3, step2, f7.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.1, h7, h6, f5.2.1]
  · simp [hx8, step3, step2, f7.2.2.2.2.1, sp7, sp6, f5.2.2.2.1]
  · simp [hx8, step3, step2, f7.2.2.1]


/-- 段 B の `g` の枠は、`recframeB` の行が実 asm と照合している `gFrame`(枝の判定 + 底の枝 + 本体)と同じ形 -/
theorem bFrame_gFrame (sh : Nat) : fnFrame bPre (bBodyAll sh) ++ #[] = gFrame bN bPre (bBase sh) (bBodyC sh) := by
  simp [fnFrame, gFrame, bBodyAll, Array.append_assoc]

end SirZH
