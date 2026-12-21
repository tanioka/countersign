import SirZCallG
open SirZT SirZF SirZStkArg SirZBody

/-!
# 呼び先 `fcode` の走りは自分の範囲の中だけ(最初に着く道 `Path` にするための土台)

`Steps2` は「着く」だけなので、呼び先の走りが本体の終わり `p.size` を途中で踏まないことは言えない。
`RunIn P lo hi s t`: `s` から `t` への走りで、`t` の手前の状態の `pc` はすべて `[lo, hi)` の中。
範囲の外の番地 `n` については `Path P n`(最初に着く道)になる。
-/
namespace SirZBody

inductive RunIn (P : Array I2) (lo hi : Nat) : St → St → Prop
  | refl (s) : RunIn P lo hi s s
  | step (s t) (h1 : lo ≤ s.pc) (h2 : s.pc < hi) (hlt : s.pc < P.size) :
      RunIn P lo hi (step2 P[s.pc] s) t → RunIn P lo hi s t

theorem RunIn.trans {P : Array I2} {lo hi : Nat} {a b c : St} (h1 : RunIn P lo hi a b) (h2 : RunIn P lo hi b c) :
    RunIn P lo hi a c := by
  induction h1 with
  | refl s => exact h2
  | step s t h1 h2' hlt _ ih => exact RunIn.step s c h1 h2' hlt (ih h2)

theorem RunIn.mono {P : Array I2} {lo hi lo' hi' : Nat} (hl : lo' ≤ lo) (hh : hi ≤ hi') {a b : St}
    (h : RunIn P lo hi a b) : RunIn P lo' hi' a b := by
  induction h with
  | refl s => exact RunIn.refl s
  | step s t h1 h2 hlt _ ih => exact RunIn.step s t (by omega) (by omega) hlt ih

theorem RunIn.toSteps2 {P : Array I2} {lo hi : Nat} {a b : St} (h : RunIn P lo hi a b) : Steps2 P a b := by
  induction h with
  | refl s => exact Steps2.refl s
  | step s t _ _ hlt _ ih => exact Steps2.step s t hlt ih

theorem RunIn.toPath {P : Array I2} {lo hi n : Nat} (hn : n < lo ∨ hi ≤ n) {a b : St} (h : RunIn P lo hi a b) :
    Path P n a b := by
  induction h with
  | refl s => exact Path.here s
  | step s t h1 h2 hlt _ ih => exact Path.go s t (by omega) hlt ih

theorem RunIn.go' {P : Array I2} {lo hi : Nat} {s s2 : St} (i : I2) (k : Nat) (hk : s.pc = k) (h : P[k]? = some i)
    (hl : lo ≤ k) (hh : k < hi) (h2 : RunIn P lo hi (step2 i s) s2) : RunIn P lo hi s s2 := by
  have hlt : k < P.size := by
    cases Nat.lt_or_ge k P.size with
    | inl h => exact h
    | inr h' => simp [Array.getElem?_eq_none h'] at h
  subst hk
  have hi : P[s.pc] = i := by simpa [Array.getElem?_eq_getElem hlt] using h
  exact RunIn.step s s2 hl hh hlt (by rw [hi]; exact h2)

theorem RunIn.embed {q : Array I} {a b : St} (h : Steps q a b) (P : Array I2) (k : Nat)
    (hP : ∀ i (hi : i < q.size), ∃ h : k + i < P.size, P[k + i] = I2.base q[i]) :
    RunIn P k (k + q.size) { a with pc := a.pc + k } { b with pc := b.pc + k } := by
  induction h with
  | refl s => exact RunIn.refl _
  | step s s2 h _ ih =>
      obtain ⟨hk, he⟩ := hP s.pc h
      refine RunIn.step _ _ (by simp) (by simp; omega) (by simpa [Nat.add_comm] using hk) ?_
      have e : P[s.pc + k]'(by simpa [Nat.add_comm] using hk) = I2.base q[s.pc] := by
        have : s.pc + k = k + s.pc := Nat.add_comm _ _
        simp only [this]; exact he
      simp only [e, step2]
      rw [step_shift]
      exact ih


/-- `fcode_ok_at` の走りが、範囲 `[a, a + |fcode|)` の中だけ(最後の `ret` の手前まで)であること -/
theorem fcode_runIn (nov : AOp → SirZT.E → SirZT.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (e : SirZT.E)
    (hl : e.lits) (hv : e.maxVar ≤ n) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcode nov n e)[k]? = some x → P[a + k]? = some x)
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (ρ k)) :
    ∃ s', RunIn P a (a + (fcode nov n e).size) s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (sem ρ e) ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  have hsz := fc_size nov n e
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
  have e1r : s1.r = s.r := by simp [hs1, step2]
  have e1k : s1.stk = (s.m, s.lr) :: s.stk := by simp [hs1, step2]
  have g1 : RunIn P a (a + (fcode nov n e).size) s s1 := by
    rw [hs1]; exact RunIn.go' I2.enter a hs (by simpa using hG 0 _ (fc_enter nov n e)) (Nat.le_refl _) (by omega) (RunIn.refl _)
  obtain ⟨t, ht, pt, rt, mt1, mt2, lt1, kt1⟩ := pstore_nostr_m n { s1 with pc := 0 } rfl
  have hst := RunIn.embed ht P (a + 1) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fc_stores nov n e i hi)
    simpa [Nat.add_assoc] using this))
  have hs1eq : ({ s1 with pc := 0 + (a + 1) } : St) = s1 := by cases s1; simp_all
  have hst' : RunIn P a (a + (fcode nov n e).size) s1 { t with pc := t.pc + (a + 1) } := by
    have := hst; simp only [hs1eq] at this ⊢
    exact this.mono (by omega) (by rw [pstore_size]; omega)
  obtain ⟨u, hu, pu, ru, mu, iu⟩ := compileS_ok nov ρ (fun o l r h => hnov o l r h ρ) hρ hvs n e 0 { t with pc := 0 } hl hv rfl (by
    intro k hk
    show t.m k = _
    rw [mt1 k hk]; show s1.r k = _; rw [e1r]; exact hr k hk)
  have hbd := RunIn.embed hu P (a + (1 + n)) (emb_hP _ _ _ (fun i hi => by
    have := hG _ _ (fc_body nov n e i hi)
    simpa [Nat.add_assoc] using this))
  have htt : ({ { t with pc := 0 } with pc := 0 + (a + (1 + n)) } : St) = { t with pc := t.pc + (a + 1) } := by
    simp [pt]; omega
  have hbd' : RunIn P a (a + (fcode nov n e).size) { t with pc := t.pc + (a + 1) } { u with pc := u.pc + (a + (1 + n)) } := by
    have := hbd; simp only [htt] at this ⊢
    exact this.mono (by omega) (by omega)
  obtain ⟨ul, uk⟩ := Steps.ls_eq hu
  let u1 : St := { u with pc := u.pc + (a + (1 + n)) }
  have hu1pc : u1.pc = a + ((1 + n) + (compileS nov n 0 e).size) := by simp [u1, pu]; omega
  have hstk : u1.stk = (s.m, s.lr) :: s.stk := by simp [u1, uk, kt1, e1k]
  let u2 := step2 I2.leave u1
  have hu2 : u2 = { u1 with pc := u1.pc + 1, m := s.m, lr := s.lr, stk := s.stk } := by
    simp [u2, step2, hstk]
  have g3 : RunIn P a (a + (fcode nov n e).size) u1 u2 :=
    RunIn.go' I2.leave _ hu1pc (hG _ _ (fc_leave nov n e)) (by omega) (by omega) (RunIn.refl _)
  have hu2pc : u2.pc = a + ((1 + n) + (compileS nov n 0 e).size + 1) := by simp [hu2, hu1pc]; omega
  have g4 : RunIn P a (a + (fcode nov n e).size) u2 (step2 I2.ret u2) :=
    RunIn.go' I2.ret _ hu2pc (hG _ _ (fc_ret nov n e)) (by omega) (by omega) (RunIn.refl _)
  refine ⟨step2 I2.ret u2, g1.trans (hst'.trans (hbd'.trans (g3.trans g4))), ?_, ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2, u1, ru]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]


/-- 呼び先が `fcode`(`tgt` 番に置かれる)なら、その走りは本体の終わり `n`(`fcode` の範囲の外)を踏まない最初に着く道 -/
theorem fcode_path (nov : AOp → SirZT.E → SirZT.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (ρ : Nat → Option Int) (hρ : ∀ k, InR (ρ k)) (hvs : ∀ k, ∃ z, ρ k = some z) (n : Nat) (e : SirZT.E)
    (hl : e.lits) (hv : e.maxVar ≤ n) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcode nov n e)[k]? = some x → P[a + k]? = some x) (nn : Nat)
    (hout : nn < a ∨ a + (fcode nov n e).size ≤ nn)
    (s : St) (hs : s.pc = a) (hr : ∀ k < n, s.r k = encode (ρ k)) :
    ∃ s', Path P nn s s' ∧ s'.pc = s.lr ∧ s'.r 0 = encode (sem ρ e) ∧ s'.m = s.m ∧
      s'.lr = s.lr ∧ s'.stk = s.stk := by
  obtain ⟨s', h, h2⟩ := fcode_runIn nov hnov ρ hρ hvs n e hl hv P a hG s hs hr
  exact ⟨s', h.toPath hout, h2⟩

/-- `callContract_reach` の「`Path` で受ける」版: 呼び先の契約を、最初に着く道の形で受ける -/
theorem callContract_reach_path (Φ : Nat → List (Option Int) → Option Int) (ar : Nat → Nat)
    (P2 : Array I2) (p : Array IC) (s0 : St)
    (hsite : ∀ j (h : j < p.size) id t, p[j] = .call id → P2[j]? = some (.bl t) →
      ∃ vs : List (Option Int), vs.length = ar id ∧ (∀ v ∈ vs, InR v) ∧
        (∃ sa, Steps2 P2 s0 sa ∧ sa.pc = j ∧ ∀ k, k < ar id → sa.r k = encode (vs.getD k none)) ∧
        StableR P2 j (ar id) ∧
        ∀ s : St, s.pc = j → (∀ k, k < ar id → s.r k = encode (vs.getD k none)) →
          ∃ s'', Path P2 p.size (step2 (.bl t) s) s'' ∧ s''.pc = j + 1 ∧ s''.r 0 = encode (Φ id vs) ∧
            s''.m = s.m) :
    CallContract (fun c => Steps2 P2 s0 c) (kapPhi Φ ar) P2 p := by
  intro j h id t hx ht s hI hpc
  obtain ⟨vs, hlen, hR, hargs, hSt, hcal⟩ := hsite j h id t hx ht
  have hv := reach_args_at_site (vals := fun k => encode (vs.getD k none)) hargs hSt s hI hpc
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
