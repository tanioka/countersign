import SirZBr
open SirZAsm SirZF

/-!
# デッドな枠スロットへの保存の除去(M4 の dce の一部)

関数のどこでも読まれない枠スロット `k`(`ldr xd, [x29,#k]` が 1 つも無い)への `str xa, [x29,#k]` を取り除いても、
レジスタ・旗・世界(`m WORLD`)・停止性は変わらない。違うのは枠のスロット `k` の中身だけ。
(枠は関数が戻れば無くなる。番地を取る関数、呼びが枠を読む模型は対象外 — `DESIGN_OPT_PROOF.md`。)
-/
set_option backward.match.sparseCases false
namespace SirZF

/-- スロット `k` 以外のメモリと、レジスタ・旗が等しい(pc は見ない) -/
def DEqM (k : Nat) (f g : FSt) : Prop :=
  f.r = g.r ∧ (∀ j, j ≠ k → f.m j = g.m j) ∧ f.n = g.n ∧ f.z = g.z ∧ f.c = g.c ∧ f.v = g.v

def FI.rdSlot (k : Nat) : FI → Bool
  | .ldr _ k' => k' == k
  | _ => false

def Item.rdSlot (k : Nat) : Item → Bool
  | .ins i => i.rdSlot k
  | _ => false

theorem step_deqM (i : FI) (k : Nat) (hk : k ≠ WORLD) (hr : i.rdSlot k = false) (f g : FSt) (h : DEqM k f g) :
    DEqM k (fstep i f) (fstep i g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hW : f.m WORLD = g.m WORLD := h2 WORLD (Ne.symm hk)
  have hc : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  have hcm : ∀ id, callmix id f = callmix id g := by intro id; simp only [callmix, h1, hW]
  cases i <;> simp [fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, DEqM, h1, hW, h3, h4, h5, h6, hc, hcm]
  all_goals (try exact h2)
  all_goals (try (intro j hj; split <;> first | rfl | exact h2 j hj))
  case ldr d k' =>
    have hne : k' ≠ k := by simpa [FI.rdSlot] using hr
    refine ⟨?_, h2⟩
    funext i; split
    · exact h2 k' hne
    · rfl
  all_goals (try (split <;> simp [DEqM, h1, h2, h3, h4, h5, h6, hc]))
  all_goals (try exact h2)

def RM (k p : Nat) (f g : FSt) : Prop := g.pc = psiB p f.pc ∧ DEqM k f g

def OD (pre post : List Item) (a k : Nat) : List Item := pre ++ (Item.ins (FI.str a k) :: post)
def ND (pre post : List Item) : List Item := pre ++ post

theorem lidx_del (pre post : List Item) (a k m : Nat) :
    psiB pre.length (lidx (OD pre post a k) m) = lidx (ND pre post) m := by
  unfold OD ND
  by_cases h : ∃ x ∈ pre, x.isLab m = true
  · rw [lidx_append_left _ _ _ h, lidx_append_left _ _ _ h]
    have : lidx pre m < pre.length := by unfold lidx; rw [List.findIdx_lt_length]; exact h
    unfold psiB; split <;> omega
  · have h' : ∀ x ∈ pre, x.isLab m = false := by
      intro x hx; cases e : x.isLab m
      · rfl
      · exact absurd ⟨x, hx, e⟩ h
    rw [lidx_append_right _ _ _ h', lidx_append_right _ _ _ h']
    have : lidx (Item.ins (FI.str a k) :: post) m = lidx post m + 1 := by
      unfold lidx; simp [List.findIdx_cons, Item.isLab]
    rw [this]; unfold psiB; split <;> omega

theorem od_len (pre post : List Item) (a k : Nat) : (OD pre post a k).length = (ND pre post).length + 1 := by
  simp [OD, ND]; omega

theorem od_get_p (pre post : List Item) (a k : Nat) : (OD pre post a k)[pre.length]? = some (Item.ins (FI.str a k)) := by
  unfold OD; rw [List.getElem?_append_right (by omega)]; simp

theorem rm_item (pre post : List Item) (a k : Nat) (hwf : ∀ it ∈ pre ++ post, it.wf = true) (f g : FSt)
    (p : Nat) (hp : p = pre.length) (hg : g.pc = psiB p f.pc)
    (hlt : f.pc < (OD pre post a k).length) (hne : f.pc ≠ pre.length) :
    ∃ it, (OD pre post a k)[f.pc]? = some it ∧ (ND pre post)[g.pc]? = some it ∧ it ∈ pre ++ post := by
  subst hp
  unfold OD ND at *
  by_cases hp : f.pc < pre.length
  · have e : g.pc = f.pc := by rw [hg]; unfold psiB; simp; omega
    have hl : pre[f.pc]? = some pre[f.pc] := List.getElem?_eq_getElem hp
    refine ⟨pre[f.pc], ?_, ?_, List.mem_append_left _ (List.getElem_mem hp)⟩
    · rw [List.getElem?_append_left hp]; exact hl
    · rw [e, List.getElem?_append_left hp]; exact hl
  · have e : g.pc = f.pc - 1 := by rw [hg]; unfold psiB; split <;> omega
    have hlt' : f.pc - 1 - pre.length < post.length := by simp at hlt; omega
    have hl : f.pc - pre.length = (f.pc - 1 - pre.length) + 1 := by omega
    refine ⟨post[f.pc - 1 - pre.length], ?_, ?_, List.mem_append_right _ (List.getElem_mem hlt')⟩
    · rw [List.getElem?_append_right (by omega), hl, List.getElem?_cons_succ, List.getElem?_eq_getElem hlt']
    · rw [e, List.getElem?_append_right (by omega), List.getElem?_eq_getElem hlt']

theorem rm_step (pre post : List Item) (a k : Nat) (hk : k ≠ WORLD) (hwf : ∀ it ∈ pre ++ post, it.wf = true)
    (hrd : ∀ it ∈ pre ++ post, it.rdSlot k = false) (f g : FSt)
    (hR : RM k pre.length f g) (hlt : f.pc < (OD pre post a k).length) (hne : f.pc ≠ pre.length) :
    RM k pre.length (lstep (OD pre post a k) f) (lstep (ND pre post) g) := by
  obtain ⟨it, hO, hN, hmem⟩ := rm_item pre post a k hwf f g pre.length rfl hR.1 hlt hne
  have hw := hwf it hmem
  have hg := hR.1
  have hR2 := hR.2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR.2
  have hnx : psiB pre.length (f.pc + 1) = g.pc + 1 := by
    rw [hg]; unfold psiB; split <;> split <;> omega
  have hc : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  cases it with
  | ins i =>
    have hnb : i.nb = true := hw
    have hr : i.rdSlot k = false := hrd _ hmem
    simp only [lstep, hO, hN]
    refine ⟨?_, step_deqM i k hk hr f g hR.2⟩
    rw [fstep_pc_nb i f hnb, fstep_pc_nb i g hnb]; exact hnx.symm
  | lab m =>
    simp only [lstep, hO, hN]
    exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | bcL c m =>
    simp only [lstep, hO, hN, ← hc c]
    by_cases hh : c.holds f = true
    · simp only [hh, ite_true]
      exact ⟨(lidx_del pre post a k m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | bL m =>
    simp only [lstep, hO, hN]
    exact ⟨(lidx_del pre post a k m).symm, h1, h2, h3, h4, h5, h6⟩
  | tbzL nz r b m =>
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : (f.r r).getLsbD b = nz
    · simp only [hh, ite_true]
      exact ⟨(lidx_del pre post a k m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | cbzL nz r m =>
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : decide (f.r r = 0) = !nz
    · simp only [hh, ite_true]
      exact ⟨(lidx_del pre post a k m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩

theorem rm_stutter (pre post : List Item) (a k : Nat) (f g : FSt)
    (hR : RM k pre.length f g) (hp : f.pc = pre.length) :
    lstep (OD pre post a k) f = fstep (FI.str a k) f ∧ RM k pre.length (fstep (FI.str a k) f) g := by
  have e : lstep (OD pre post a k) f = fstep (FI.str a k) f := by
    unfold lstep; rw [hp, od_get_p]
  refine ⟨e, ?_, ?_⟩
  · have hg := hR.1
    show g.pc = psiB pre.length (f.pc + 1)
    rw [hg, hp]; unfold psiB; simp
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR.2
    refine ⟨h1, ?_, h3, h4, h5, h6⟩
    intro j hj
    show (if j = k then f.r a else f.m j) = g.m j
    rw [if_neg hj]; exact h2 j hj

theorem str_pc (a k : Nat) (f : FSt) : (fstep (FI.str a k) f).pc = f.pc + 1 := fstep_pc_nb (FI.str a k) f rfl

theorem ds_fwd_aux (pre post : List Item) (a k : Nat) (hk : k ≠ WORLD) (hwf : ∀ it ∈ pre ++ post, it.wf = true)
    (hrd : ∀ it ∈ pre ++ post, it.rdSlot k = false) :
    ∀ n f g, RM k pre.length f g → (OD pre post a k).length ≤ (lrun (OD pre post a k) n f).pc →
      ∃ n', (ND pre post).length ≤ (lrun (ND pre post) n' g).pc ∧
        DEqM k (lrun (OD pre post a k) n f) (lrun (ND pre post) n' g) := by
  have hlen := od_len pre post a k
  intro n
  induction n with
  | zero =>
    intro f g hR hend
    simp only [lrun] at hend
    refine ⟨0, ?_, hR.2⟩
    simp only [lrun]
    have : pre.length < f.pc := by simp [OD] at hend; omega
    rw [hR.1]; unfold psiB; split <;> omega
  | succ n ih =>
    intro f g hR hend
    by_cases hlt : f.pc < (OD pre post a k).length
    · have e1 : lrun (OD pre post a k) (n + 1) f = lrun (OD pre post a k) n (lstep (OD pre post a k) f) := by
        simp [lrun, hlt]
      rw [e1] at hend ⊢
      by_cases hp : f.pc = pre.length
      · obtain ⟨e, hR2⟩ := rm_stutter pre post a k f g hR hp
        rw [e] at hend ⊢
        exact ih _ g hR2 hend
      · have hR2 := rm_step pre post a k hk hwf hrd f g hR hlt hp
        have hg : g.pc < (ND pre post).length := by
          have := hR.1; unfold psiB at this; split at this <;> simp [OD, ND] at hlt ⊢ <;> omega
        obtain ⟨n', h1, h2⟩ := ih _ _ hR2 hend
        refine ⟨n' + 1, ?_, ?_⟩
        · simp only [lrun, hg, ite_true]; exact h1
        · simp only [lrun, hg, ite_true]; exact h2
    · have e1 := lrun_stop (OD pre post a k) f (by omega) (n + 1)
      rw [e1] at hend ⊢
      refine ⟨0, ?_, hR.2⟩
      simp only [lrun]
      rw [hR.1]; unfold psiB; split <;> omega

theorem rm_adv (pre post : List Item) (a k : Nat) (hk : k ≠ WORLD) (hwf : ∀ it ∈ pre ++ post, it.wf = true)
    (hrd : ∀ it ∈ pre ++ post, it.rdSlot k = false) (f g : FSt) (hR : RM k pre.length f g)
    (hg : g.pc < (ND pre post).length) :
    ∃ n0 f2, (n0 = 1 ∨ n0 = 2) ∧ (∀ n, lrun (OD pre post a k) (n + n0) f = lrun (OD pre post a k) n f2) ∧
      RM k pre.length f2 (lstep (ND pre post) g) := by
  have hlen := od_len pre post a k
  have hf : f.pc < (OD pre post a k).length := by
    have := hR.1; unfold psiB at this; split at this <;> omega
  by_cases hp : f.pc = pre.length
  · obtain ⟨e, hR2⟩ := rm_stutter pre post a k f g hR hp
    have hpc := str_pc a k f
    have hgp : g.pc = pre.length := by rw [hR.1, hp]; unfold psiB; simp
    have hf1 : (fstep (FI.str a k) f).pc < (OD pre post a k).length := by
      rw [hpc, hp]; simp [OD, ND] at hg ⊢; omega
    have hne : (fstep (FI.str a k) f).pc ≠ pre.length := by rw [hpc]; omega
    refine ⟨2, _, Or.inr rfl, ?_, rm_step pre post a k hk hwf hrd _ g hR2 hf1 hne⟩
    intro n
    show lrun _ ((n + 1) + 1) f = _
    simp only [lrun, hf, ite_true, e]
    simp only [lrun, hf1, ite_true]
  · refine ⟨1, _, Or.inl rfl, ?_, rm_step pre post a k hk hwf hrd f g hR hf hp⟩
    intro n
    simp only [lrun, hf, ite_true]

theorem ds_rev_aux (pre post : List Item) (a k : Nat) (hpost : 0 < post.length) (hk : k ≠ WORLD) (hwf : ∀ it ∈ pre ++ post, it.wf = true)
    (hrd : ∀ it ∈ pre ++ post, it.rdSlot k = false) :
    ∀ n' f g, RM k pre.length f g → (ND pre post).length ≤ (lrun (ND pre post) n' g).pc →
      ∃ n, (OD pre post a k).length ≤ (lrun (OD pre post a k) n f).pc ∧
        DEqM k (lrun (OD pre post a k) n f) (lrun (ND pre post) n' g) := by
  have hlen := od_len pre post a k
  intro n'
  induction n' with
  | zero =>
    intro f g hR hend
    simp only [lrun] at hend
    refine ⟨0, ?_, hR.2⟩
    simp only [lrun]
    have h := hR.1; unfold psiB at h; split at h <;> simp [ND, OD] at hend hlen ⊢ <;> omega
  | succ n' ih =>
    intro f g hR hend
    by_cases hg : g.pc < (ND pre post).length
    · have e1 : lrun (ND pre post) (n' + 1) g = lrun (ND pre post) n' (lstep (ND pre post) g) := by
        simp [lrun, hg]
      rw [e1] at hend ⊢
      obtain ⟨n0, f2, _, hk2, hR2⟩ := rm_adv pre post a k hk hwf hrd f g hR hg
      obtain ⟨n, h1, h2⟩ := ih f2 _ hR2 hend
      refine ⟨n + n0, ?_, ?_⟩
      · rw [hk2]; exact h1
      · rw [hk2]; exact h2
    · have e1 := lrun_stop (ND pre post) g (by omega) (n' + 1)
      rw [e1] at hend ⊢
      refine ⟨0, ?_, hR.2⟩
      simp only [lrun]
      have h := hR.1; unfold psiB at h; split at h <;> simp [ND, OD] at hg hlen ⊢ <;> omega

def dsOK (pre post : List Item) (k : Nat) : Bool :=
  decide (k ≠ WORLD) && decide (0 < post.length) && (pre ++ post).all (fun x => x.wf && !x.rdSlot k)

theorem dsOK_valid (pre post : List Item) (a k : Nat) (h : dsOK pre post k = true) :
    (∀ n f, f.pc = 0 → (OD pre post a k).length ≤ (lrun (OD pre post a k) n f).pc →
      ∃ n', (ND pre post).length ≤ (lrun (ND pre post) n' f).pc ∧
        DEqM k (lrun (OD pre post a k) n f) (lrun (ND pre post) n' f)) ∧
    (∀ n' f, f.pc = 0 → (ND pre post).length ≤ (lrun (ND pre post) n' f).pc →
      ∃ n, (OD pre post a k).length ≤ (lrun (OD pre post a k) n f).pc ∧
        DEqM k (lrun (OD pre post a k) n f) (lrun (ND pre post) n' f)) := by
  unfold dsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨hk, hpost⟩, h1⟩ := h
  have hwf : ∀ it ∈ pre ++ post, it.wf = true := fun it hit => (h1 it hit).1
  have hrd : ∀ it ∈ pre ++ post, it.rdSlot k = false := fun it hit => (h1 it hit).2
  have hR : ∀ f : FSt, f.pc = 0 → RM k pre.length f f := by
    intro f h; refine ⟨?_, ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩; rw [h]; unfold psiB; simp
  exact ⟨fun n f h => ds_fwd_aux pre post a k hk hwf hrd n f f (hR f h),
         fun n' f h => ds_rev_aux pre post a k hpost hk hwf hrd n' f f (hR f h)⟩

end SirZF
