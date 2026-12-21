import SirZCallJ
open SirZT SirZF SirZStkArg SirZBody

/-! ## ⚠ 空虚な形(使わない)
このファイルの `hP : ∀ f …` の形の補題は、前提 `hP : ∀ f …`(全ての関数番号 `f` で本体が `tgt f` 番地にある)と `tgt` の単射性を併せると、有限の `P2` では同時に満たせず、**結論が空虚**になる(2026-12-08 に発見)。
修理済みの形は `SirZCallV`・`SirZCallY`(`f < nf` に限る)と、その実例 `SirZCallW5`〜`W10`(`fact_bridge_all`・`rec_real_chk`・`rec_real_chk2`)。
この定理を新しい橋の証明に使わないこと(個々の段の補題は正しく、使ってよい)。`DESIGN_OPT_PROOF.md` の「欠陥の発見(2026-12-08)」を参照。 -/

/-!
# `compileS` の出力の分岐はすべて前向き(呼び先の走りがごみに依らず範囲の中で戻る土台)

`FwdI q`: `q` の分岐(`bc`/`b`)は、飛び先が `1 ≤ t` かつ `j + t ≤ |q|`(自分より先、`q` の終わりまで)。
-/
namespace SirZBody

def isBr : I → Bool
  | .bc _ _ => true
  | .b _ => true
  | .bvsC => true
  | _ => false

/-- 位置 `j`、列の長さ `n` で、命令 `x` の分岐が前向き -/
def okAt (x : I) (j n : Nat) : Prop :=
  match x with
  | .bc _ t => 1 ≤ t ∧ j + t ≤ n
  | .b t => 1 ≤ t ∧ j + t ≤ n
  | .bvsC => j + 2 ≤ n
  | _ => True

theorem okAt_nb {x : I} (h : isBr x = false) (j n : Nat) : okAt x j n := by
  cases x <;> simp_all [isBr, okAt]

theorem okAt_mono {x : I} {j n n' : Nat} (h : okAt x j n) (hn : n ≤ n') : okAt x j n' := by
  cases x <;> simp_all [okAt] <;> omega

def FwdI (q : Array I) : Prop := ∀ j, j < q.size → ∀ x, q[j]? = some x → okAt x j q.size

theorem FwdI.single (x : I) (hx : isBr x = false) : FwdI #[x] := by
  intro j hj y hy
  have : j = 0 := by simpa using hj
  subst this
  simp at hy
  subst hy
  exact okAt_nb hx _ _

theorem FwdI.append {q1 q2 : Array I} (h1 : FwdI q1) (h2 : FwdI q2) : FwdI (q1 ++ q2) := by
  intro j hj x hx
  simp only [Array.size_append] at hj ⊢
  by_cases hl : j < q1.size
  · rw [Array.getElem?_append_left hl] at hx
    exact okAt_mono (h1 j hl x hx) (by omega)
  · have hl' : q1.size ≤ j := by omega
    rw [Array.getElem?_append_right hl'] at hx
    have := h2 (j - q1.size) (by omega) x hx
    cases x <;> simp only [okAt] at this ⊢ <;> (try omega)

def fwdb (q : Array I) : Bool :=
  (List.range q.size).all fun j => match q[j]? with
    | some (.bc _ t) => decide (1 ≤ t ∧ j + t ≤ q.size)
    | some (.b t) => decide (1 ≤ t ∧ j + t ≤ q.size)
    | some .bvsC => decide (j + 2 ≤ q.size)
    | _ => true

theorem fwdb_sound {q : Array I} (h : fwdb q = true) : FwdI q := by
  intro j hj x hx
  unfold fwdb at h
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  rw [hx] at this
  cases x <;> simp_all [okAt]

theorem fwd_negTail (m : Bool) : FwdI (negTail m) := by
  apply fwdb_sound; cases m <;> decide

theorem fwd_tplW (o : AOp) (ml mr nz : Bool) : FwdI (tplW o ml mr nz) := by
  apply fwdb_sound; cases o <;> cases ml <;> cases mr <;> cases nz <;> decide

theorem fwd_cmpTail (c : CmpOp) (ml mr : Bool) (vi : I) (hvi : isBr vi = false) : FwdI (cmpTail c ml mr vi) := by
  cases c <;> cases ml <;> cases mr <;>
    (intro j hj x hx
     simp [cmpTail] at hj hx
     have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
     rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       first
       | (exfalso; omega)
       | (simp [cmpTail] at hx; subst hx; first | exact okAt_nb hvi _ _ | simp [okAt, cmpTail, invCond]))


theorem isBr_rldD (d : Nat) (e : SirZT.E) : isBr (rldD d e) = false := by
  cases e with
  | neg e => cases e <;> simp [rldD, isBr]
  | _ => simp [rldD, isBr]

theorem isBr_ldOp (e : SirZT.E) (dst slot : Nat) : isBr (ldOp e dst slot) = false := by
  unfold ldOp; split
  · exact isBr_rldD _ _
  · simp [isBr]

theorem fwd_opB (simple : Bool) (code : Array I) (slot : Nat) (h : FwdI code) : FwdI (opB simple code slot) := by
  unfold opB
  split
  · exact fwdb_sound (by decide)
  · exact h.append (FwdI.single _ (by simp [isBr]))

theorem fwd_compileS (nov : AOp → SirZT.E → SirZT.E → Bool) (base : Nat) :
    ∀ (e : SirZT.E) (d : Nat), FwdI (compileS nov base d e) := by
  intro e
  induction e with
  | lit n => intro d; exact FwdI.single _ (by simp [isBr])
  | var k => intro d; exact FwdI.single _ (by simp [isBr])
  | call1 f a _ => intro d; simp only [compileS]; exact fwdb_sound (by decide)
  | call2 f a b _ _ => intro d; simp only [compileS]; exact fwdb_sound (by decide)
  | anil => first | (intro hh; exact hh.elim) | (intro d; simp only [compileS]; exact fwdb_sound (by decide))
  | acons x1 x2 _ _ => first | (intro hh; exact hh.elim) | (intro d; simp only [compileS]; exact fwdb_sound (by decide))
  | callN f1 x1 _ => first | (intro hh; exact hh.elim) | (intro d; simp only [compileS]; exact fwdb_sound (by decide))
  | neg e ih =>
      intro d
      cases e with
      | lit n => exact FwdI.single _ (by simp [isBr])
      | _ =>
          simp only [compileS]
          exact (ih d).append (fwd_negTail _)
  | op o l r ihl ihr =>
      intro d
      simp only [compileS]
      split
      · exact (((ihl d).append (FwdI.single _ (by simp [isBr]))).append (FwdI.single _ (by simp [rld, isBr_rldD]))).append (fwd_tplW _ _ _ _)
      · exact ((((ihl d).append (FwdI.single _ (by simp [isBr]))).append (ihr (d + 1))).append
          ((FwdI.single _ (by simp [isBr])).append (FwdI.single _ (by simp [isBr])))).append (fwd_tplW _ _ _ _)
  | cmp c l r ihl ihr =>
      intro d
      simp only [compileS]
      exact ((((fwd_opB _ _ _ (ihl d)).append (fwd_opB _ _ _ (ihr _))).append
        ((FwdI.single _ (isBr_ldOp _ _ _)).append (FwdI.single _ (isBr_ldOp _ _ _)))).append (fwd_cmpTail _ _ _ _ (isBr_ldOp _ _ _)))


/-- 前向きの列は、どの状態から入っても(ごみのレジスタ・旗でも)終わり `|q|` に着く -/
theorem fwd_runs {q : Array I} (h : FwdI q) :
    ∀ k (s : St), q.size - s.pc ≤ k → s.pc ≤ q.size → ∃ s', Steps q s s' ∧ s'.pc = q.size := by
  intro k
  induction k with
  | zero => intro s hk hle; exact ⟨s, Steps.refl s, by omega⟩
  | succ k ih =>
    intro s hk hle
    by_cases hs : s.pc < q.size
    · have hq : q[s.pc]? = some q[s.pc] := by simp [hs]
      have hok := h s.pc hs _ hq
      have hpc := step_pc_fwd (s := s) q[s.pc] q.size (by cases hx : q[s.pc] <;> simp_all [okAt]) hs
      obtain ⟨s', h1, h2⟩ := ih (step q[s.pc] s) (by omega) (by omega)
      exact ⟨s', Steps.step s s' hs h1, h2⟩
    · exact ⟨s, Steps.refl s, by omega⟩


/-- **ごみに依らない呼び先の走り**: `fcode` の入口 `a` に、どんな状態(レジスタ・旗・枠が何でも)で入っても、
走りは範囲 `[a, a+|fcode|)` の中で、`ret` で戻り先 `lr` に着く(値は何も言わない。位置と `lr`・`m`・`stk` だけ) -/
theorem fcode_runIn_any (nov : AOp → SirZT.E → SirZT.E → Bool) (n : Nat) (e : SirZT.E) (P : Array I2) (a : Nat)
    (hG : ∀ k x, (fcode nov n e)[k]? = some x → P[a + k]? = some x)
    (s : St) (hs : s.pc = a) :
    ∃ s', RunIn P a (a + (fcode nov n e).size) s s' ∧ s'.pc = s.lr ∧ s'.lr = s.lr ∧ s'.m = s.m ∧ s'.stk = s.stk := by
  have hsz := fc_size nov n e
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = step2 I2.enter s := ⟨_, rfl⟩
  have e1 : s1.pc = a + 1 := by simp [hs1, step2, hs]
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
  obtain ⟨u, hu, pu⟩ := fwd_runs (fwd_compileS nov n e 0) _ { t with pc := 0 } (Nat.le_refl _) (by simp)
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
  refine ⟨step2 I2.ret u2, g1.trans (hst'.trans (hbd'.trans (g3.trans g4))), ?_, ?_, ?_, ?_⟩
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]
  · simp [step2, hu2]


theorem hIB_path (P2 : Array I2) (p : Array IC) (hE : Embed P2 p) (s0 : St) :
    ∀ (c : St) x, c.pc < p.size → p[c.pc]? = some (IC.base x) → Path P2 p.size s0 c → Path P2 p.size s0 (step x c) := by
  intro c x hlt hq hI
  have hEj := hE c.pc hlt
  have hx : p[c.pc] = IC.base x := (Array.getElem?_eq_some_iff.mp hq).2
  rw [hx] at hEj
  simp only at hEj
  have hsz : c.pc < P2.size := (Array.getElem?_eq_some_iff.mp hEj).1
  have hg : P2[c.pc] = .base x := (Array.getElem?_eq_some_iff.mp hEj).2
  have := Path.step_here (P := P2) (n := p.size) (c := c) (by omega) hsz
  rw [hg] at this
  exact hI.trans (by omega) this

/-- 呼び先がすべて `fcode`(葉)で本体の後ろに置かれていれば、`no_back` の呼びの仮定 `hX` が(ごみに依らず)成り立つ -/
theorem hX_leaf (nov : AOp → SirZT.E → SirZT.E → Bool) (body : Nat → SirZT.E) (ar tgt : Nat → Nat)
    (P2 : Array I2) (p : Array IC) (s0 : St)
    (hP : ∀ f k x, (fcode nov (ar f) (body f))[k]? = some x → P2[tgt f + k]? = some x)
    (hgt : ∀ f, p.size < tgt f)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id) :
    ∀ c : St, Path P2 p.size s0 c → ∀ id t, c.pc < p.size → p[c.pc]? = some (IC.call id) → P2[c.pc]? = some (I2.bl t) →
      ∃ s'', RunIn P2 (p.size + 1) P2.size (step2 (.bl t) c) s'' ∧ s''.pc = c.pc + 1 ∧ Path P2 p.size s0 s'' := by
  intro c hI id t hlt hq ht
  have hsz : c.pc < P2.size := (Array.getElem?_eq_some_iff.mp ht).1
  have hg : P2[c.pc] = .bl t := (Array.getElem?_eq_some_iff.mp ht).2
  have h1pc : (step2 (.bl t) c).pc = tgt id := by
    show (Int.ofNat c.pc + t).toNat = tgt id
    exact hmap c.pc id t hq ht
  obtain ⟨s'', hR, hpc, hl, hm, hk⟩ := fcode_runIn_any nov (ar id) (body id) P2 (tgt id) (hP id) (step2 (.bl t) c) h1pc
  have hlr : (step2 (.bl t) c).lr = c.pc + 1 := rfl
  have hend : tgt id + (fcode nov (ar id) (body id)).size ≤ P2.size := by
    have h := hP id ((fcode nov (ar id) (body id)).size - 1) _ (by
      have := fc_ret nov (ar id) (body id)
      have hs := fc_size nov (ar id) (body id)
      have e : (1 + ar id) + (compileS nov (ar id) 0 (body id)).size + 1 = (fcode nov (ar id) (body id)).size - 1 := by omega
      rw [← e]; exact this)
    have := (Array.getElem?_eq_some_iff.mp h).1
    have hs := fc_size nov (ar id) (body id)
    omega
  have hR' : RunIn P2 (p.size + 1) P2.size (step2 (.bl t) c) s'' :=
    hR.mono (by have := hgt id; omega) hend
  refine ⟨s'', hR', by rw [hpc, hlr], ?_⟩
  have hpath : Path P2 p.size c s'' := by
    have h2 : Path P2 p.size (step2 P2[c.pc] c) s'' := by
      rw [hg]; exact hR.toPath (Or.inl (hgt id))
    exact Path.go c s'' (by omega) hsz h2
  exact hI.trans (by omega) hpath


/-- 呼び先がすべて `fcode`(葉)で本体の後ろに置かれた本体では、`callContract_pathreach` の `hnb`(後戻りしない)が成り立つ -/
theorem hnb_leaf (nov : AOp → SirZT.E → SirZT.E → Bool) (body : Nat → SirZT.E) (ar tgt : Nat → Nat)
    (P2 : Array I2) (p : Array IC) (s0 : St) (hE : Embed P2 p) (hF : Fwd p)
    (hP : ∀ f k x, (fcode nov (ar f) (body f))[k]? = some x → P2[tgt f + k]? = some x)
    (hgt : ∀ f, p.size < tgt f)
    (hmap : ∀ j id t, p[j]? = some (IC.call id) → P2[j]? = some (I2.bl t) → (Int.ofNat j + t).toNat = tgt id) :
    ∀ a b : St, Path P2 p.size s0 a → a.pc < p.size → Path P2 p.size a b → b.pc < p.size →
      a.pc ≤ b.pc ∧ (a.pc = b.pc → a = b) := by
  intro a b ha hlt hab hb
  exact no_back (Inv := fun c => Path P2 p.size s0 c) P2 p P2.size hE hF
    (fun c hc id t hlt hq ht => hX_leaf nov body ar tgt P2 p s0 hP hgt hmap c hc id t hlt hq ht)
    (hIB_path P2 p hE s0) p.size a (by omega) ha hlt b hab hb

end SirZBody
