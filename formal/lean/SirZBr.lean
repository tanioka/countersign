import SirZCert
open SirZAsm SirZF

/-!
# 分岐を含む窓その 1: `b L; L:` の除去(M3 の続き)

`pre ++ [b L, L:] ++ post'` から `b L` を取り除いた `pre ++ [L:] ++ post'` への置き換えが、
停止性と出力(全レジスタ・メモリ・旗)を両方向で保つことを証明する。
(`L` のラベルは `pre` に無い、つまり `b L` の行き先は直後の `L:`。)
-/
set_option backward.match.sparseCases false
namespace SirZF

/-- 旧の pc → 新の pc: `b L` の位置は新の `L:` に、それより後ろは 1 つ前に -/
def psiB (p k : Nat) : Nat := if k ≤ p then k else k - 1

def RB (p : Nat) (f g : FSt) : Prop := g.pc = psiB p f.pc ∧ DEq f g

def OB (pre post' : List Item) (l : Nat) : List Item := pre ++ (Item.bL l :: Item.lab l :: post')
def NB (pre post' : List Item) (l : Nat) : List Item := pre ++ (Item.lab l :: post')

theorem lidx_bElim (pre post' : List Item) (l : Nat) (_hpre : ∀ x ∈ pre, x.isLab l = false) (m : Nat) :
    psiB pre.length (lidx (OB pre post' l) m) = lidx (NB pre post' l) m := by
  unfold OB NB
  by_cases h : ∃ x ∈ pre, x.isLab m = true
  · rw [lidx_append_left _ _ _ h, lidx_append_left _ _ _ h]
    have : lidx pre m < pre.length := by unfold lidx; rw [List.findIdx_lt_length]; exact h
    unfold psiB; split <;> omega
  · have h' : ∀ x ∈ pre, x.isLab m = false := by
      intro x hx; cases e : x.isLab m
      · rfl
      · exact absurd ⟨x, hx, e⟩ h
    rw [lidx_append_right _ _ _ h', lidx_append_right _ _ _ h']
    have : lidx (Item.bL l :: Item.lab l :: post') m = lidx (Item.lab l :: post') m + 1 := by
      unfold lidx; simp [List.findIdx_cons, Item.isLab]
    rw [this]; unfold psiB; split <;> omega

theorem lidx_bElim_l (pre post' : List Item) (l : Nat) (hpre : ∀ x ∈ pre, x.isLab l = false) :
    lidx (OB pre post' l) l = pre.length + 1 := by
  unfold OB
  rw [lidx_append_right _ _ _ hpre]
  unfold lidx; simp [List.findIdx_cons, Item.isLab]

theorem rb_item (pre post' : List Item) (l : Nat) (hwf : ∀ it ∈ pre ++ post', it.wf = true) (f g : FSt)
    (hR : RB pre.length f g) (hlt : f.pc < (OB pre post' l).length) (hne : f.pc ≠ pre.length) :
    ∃ it, (OB pre post' l)[f.pc]? = some it ∧ (NB pre post' l)[g.pc]? = some it ∧ it.wf = true := by
  have hg := hR.1
  unfold OB NB at *
  by_cases hp : f.pc < pre.length
  · have e : g.pc = f.pc := by rw [hg]; unfold psiB; simp; omega
    have hl : pre[f.pc]? = some pre[f.pc] := List.getElem?_eq_getElem hp
    refine ⟨pre[f.pc], ?_, ?_, hwf _ (List.mem_append_left _ (List.getElem_mem hp))⟩
    · rw [List.getElem?_append_left hp]; exact hl
    · rw [e, List.getElem?_append_left hp]; exact hl
  · have e : g.pc = f.pc - 1 := by rw [hg]; unfold psiB; split <;> omega
    have hgt : pre.length + 1 ≤ f.pc := by omega
    have hl : f.pc - pre.length = (f.pc - 1 - pre.length) + 1 := by omega
    have hlt' : f.pc - 1 - pre.length < (Item.lab l :: post').length := by
      simp at hlt ⊢; omega
    refine ⟨(Item.lab l :: post')[f.pc - 1 - pre.length], ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), hl, List.getElem?_cons_succ, List.getElem?_eq_getElem hlt']
    · rw [e, List.getElem?_append_right (by omega), List.getElem?_eq_getElem hlt']
    · have hm := List.getElem_mem hlt'
      simp only [List.mem_cons] at hm
      rcases hm with h | h
      · rw [h]; rfl
      · exact hwf _ (List.mem_append_right _ h)

theorem rb_step (pre post' : List Item) (l : Nat) (hpre : ∀ x ∈ pre, x.isLab l = false)
    (hwf : ∀ it ∈ pre ++ post', it.wf = true) (f g : FSt)
    (hR : RB pre.length f g) (hlt : f.pc < (OB pre post' l).length) (hne : f.pc ≠ pre.length) :
    RB pre.length (lstep (OB pre post' l) f) (lstep (NB pre post' l) g) := by
  obtain ⟨it, hO, hN, hw⟩ := rb_item pre post' l hwf f g hR hlt hne
  have hg := hR.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR.2
  have hnx : psiB pre.length (f.pc + 1) = g.pc + 1 := by
    rw [hg]; unfold psiB; split <;> split <;> omega
  have hc : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  cases it with
  | ins i =>
    have hnb : i.nb = true := hw
    simp only [lstep, hO, hN]
    refine ⟨?_, step_deq i f g ⟨h1, h2, h3, h4, h5, h6⟩⟩
    rw [fstep_pc_nb i f hnb, fstep_pc_nb i g hnb]; exact hnx.symm ▸ rfl
  | lab m =>
    simp only [lstep, hO, hN]
    exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | bcL c m =>
    simp only [lstep, hO, hN, ← hc c]
    by_cases hh : c.holds f = true
    · simp only [hh, ite_true]
      exact ⟨(lidx_bElim pre post' l hpre m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh, ite_false]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | bL m =>
    simp only [lstep, hO, hN]
    exact ⟨(lidx_bElim pre post' l hpre m).symm, h1, h2, h3, h4, h5, h6⟩
  | tbzL nz r b m =>
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : (f.r r).getLsbD b = nz
    · simp only [hh, ite_true]
      exact ⟨(lidx_bElim pre post' l hpre m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh, ite_false]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | cbzL nz r m =>
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : decide (f.r r = 0) = !nz
    · simp only [hh, ite_true]
      exact ⟨(lidx_bElim pre post' l hpre m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh, ite_false]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩

theorem ob_len (pre post' : List Item) (l : Nat) : (OB pre post' l).length = (NB pre post' l).length + 1 := by
  simp [OB, NB]; omega

theorem ob_get_p (pre post' : List Item) (l : Nat) : (OB pre post' l)[pre.length]? = some (Item.bL l) := by
  unfold OB; rw [List.getElem?_append_right (by omega)]; simp

theorem rb_stutter (pre post' : List Item) (l : Nat) (hpre : ∀ x ∈ pre, x.isLab l = false) (f g : FSt)
    (hR : RB pre.length f g) (hp : f.pc = pre.length) :
    lstep (OB pre post' l) f = { f with pc := pre.length + 1 } ∧ RB pre.length { f with pc := pre.length + 1 } g := by
  have hO := ob_get_p pre post' l
  have e : lstep (OB pre post' l) f = { f with pc := pre.length + 1 } := by
    unfold lstep; rw [hp, hO]; simp only []; rw [lidx_bElim_l pre post' l hpre]
  refine ⟨e, ?_, hR.2⟩
  rw [hR.1, hp]; unfold psiB; simp

theorem bElim_fwd_aux (pre post' : List Item) (l : Nat) (hpre : ∀ x ∈ pre, x.isLab l = false)
    (hwf : ∀ it ∈ pre ++ post', it.wf = true) :
    ∀ n f g, RB pre.length f g → (OB pre post' l).length ≤ (lrun (OB pre post' l) n f).pc →
      ∃ n', (NB pre post' l).length ≤ (lrun (NB pre post' l) n' g).pc ∧
        DEq (lrun (OB pre post' l) n f) (lrun (NB pre post' l) n' g) := by
  have hlen := ob_len pre post' l
  intro n
  induction n with
  | zero =>
    intro f g hR hend
    simp only [lrun] at hend
    refine ⟨0, ?_, hR.2⟩
    simp only [lrun]
    have : pre.length < f.pc := by simp [OB] at hend; omega
    rw [hR.1]; unfold psiB; split <;> omega
  | succ n ih =>
    intro f g hR hend
    by_cases hlt : f.pc < (OB pre post' l).length
    · have e1 : lrun (OB pre post' l) (n + 1) f = lrun (OB pre post' l) n (lstep (OB pre post' l) f) := by
        simp [lrun, hlt]
      rw [e1] at hend ⊢
      by_cases hp : f.pc = pre.length
      · obtain ⟨e, hR2⟩ := rb_stutter pre post' l hpre f g hR hp
        rw [e] at hend ⊢
        exact ih _ g hR2 hend
      · have hR2 := rb_step pre post' l hpre hwf f g hR hlt hp
        have hg : g.pc < (NB pre post' l).length := by
          have := hR.1; unfold psiB at this; split at this <;> simp [OB, NB] at hlt ⊢ <;> omega
        obtain ⟨n', h1, h2⟩ := ih _ _ hR2 hend
        refine ⟨n' + 1, ?_, ?_⟩
        · simp only [lrun, hg, ite_true]; exact h1
        · simp only [lrun, hg, ite_true]; exact h2
    · have e1 := lrun_stop (OB pre post' l) f (by omega) (n + 1)
      rw [e1] at hend ⊢
      refine ⟨0, ?_, hR.2⟩
      simp only [lrun]
      rw [hR.1]; unfold psiB; split <;> omega

theorem rb_adv (pre post' : List Item) (l : Nat) (hpre : ∀ x ∈ pre, x.isLab l = false)
    (hwf : ∀ it ∈ pre ++ post', it.wf = true) (f g : FSt) (hR : RB pre.length f g)
    (hg : g.pc < (NB pre post' l).length) :
    ∃ k f2, (k = 1 ∨ k = 2) ∧ (∀ n, lrun (OB pre post' l) (n + k) f = lrun (OB pre post' l) n f2) ∧
      RB pre.length f2 (lstep (NB pre post' l) g) := by
  have hlen := ob_len pre post' l
  have hf : f.pc < (OB pre post' l).length := by
    have := hR.1; unfold psiB at this; split at this <;> omega
  by_cases hp : f.pc = pre.length
  · obtain ⟨e, hR2⟩ := rb_stutter pre post' l hpre f g hR hp
    have hf1 : (({ f with pc := pre.length + 1 }) : FSt).pc < (OB pre post' l).length := by
      show pre.length + 1 < _; simp [OB, NB] at hlen hg ⊢
    have hne : (({ f with pc := pre.length + 1 }) : FSt).pc ≠ pre.length := by
      show pre.length + 1 ≠ _; omega
    refine ⟨2, _, Or.inr rfl, ?_, rb_step pre post' l hpre hwf _ g hR2 hf1 hne⟩
    intro n
    show lrun _ ((n + 1) + 1) f = _
    simp only [lrun, hf, ite_true, e]
    simp only [lrun, hf1, ite_true]
  · refine ⟨1, _, Or.inl rfl, ?_, rb_step pre post' l hpre hwf f g hR hf hp⟩
    intro n
    simp only [lrun, hf, ite_true]

theorem bElim_rev_aux (pre post' : List Item) (l : Nat) (hpre : ∀ x ∈ pre, x.isLab l = false)
    (hwf : ∀ it ∈ pre ++ post', it.wf = true) :
    ∀ n' f g, RB pre.length f g → (NB pre post' l).length ≤ (lrun (NB pre post' l) n' g).pc →
      ∃ n, (OB pre post' l).length ≤ (lrun (OB pre post' l) n f).pc ∧
        DEq (lrun (OB pre post' l) n f) (lrun (NB pre post' l) n' g) := by
  have hlen := ob_len pre post' l
  intro n'
  induction n' with
  | zero =>
    intro f g hR hend
    simp only [lrun] at hend
    refine ⟨0, ?_, hR.2⟩
    simp only [lrun]
    have h := hR.1; unfold psiB at h; split at h <;> simp [NB, OB] at hend hlen ⊢ <;> omega
  | succ n' ih =>
    intro f g hR hend
    by_cases hg : g.pc < (NB pre post' l).length
    · have e1 : lrun (NB pre post' l) (n' + 1) g = lrun (NB pre post' l) n' (lstep (NB pre post' l) g) := by
        simp [lrun, hg]
      rw [e1] at hend ⊢
      obtain ⟨k, f2, _, hk, hR2⟩ := rb_adv pre post' l hpre hwf f g hR hg
      obtain ⟨n, h1, h2⟩ := ih f2 _ hR2 hend
      refine ⟨n + k, ?_, ?_⟩
      · rw [hk]; exact h1
      · rw [hk]; exact h2
    · have e1 := lrun_stop (NB pre post' l) g (by omega) (n' + 1)
      rw [e1] at hend ⊢
      refine ⟨0, ?_, hR.2⟩
      simp only [lrun]
      have h := hR.1; unfold psiB at h; split at h <;> simp [NB, OB] at hg hlen ⊢ <;> omega

theorem bElim_sound (pre post' : List Item) (l : Nat) (hpre : ∀ x ∈ pre, x.isLab l = false)
    (hwf : ∀ it ∈ pre ++ post', it.wf = true) :
    (∀ n f, f.pc = 0 → (OB pre post' l).length ≤ (lrun (OB pre post' l) n f).pc →
      ∃ n', (NB pre post' l).length ≤ (lrun (NB pre post' l) n' f).pc ∧
        DEq (lrun (OB pre post' l) n f) (lrun (NB pre post' l) n' f)) ∧
    (∀ n' f, f.pc = 0 → (NB pre post' l).length ≤ (lrun (NB pre post' l) n' f).pc →
      ∃ n, (OB pre post' l).length ≤ (lrun (OB pre post' l) n f).pc ∧
        DEq (lrun (OB pre post' l) n f) (lrun (NB pre post' l) n' f)) := by
  have hR : ∀ f : FSt, f.pc = 0 → RB pre.length f f := by
    intro f h; refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩; rw [h]; unfold psiB; simp
  exact ⟨fun n f h => bElim_fwd_aux pre post' l hpre hwf n f f (hR f h),
         fun n' f h => bElim_rev_aux pre post' l hpre hwf n' f f (hR f h)⟩

/-- 検査器: `pre` と `post'` の全項目が壊れておらず(wf)、`pre` に `L` のラベルが無い -/
def bElimOK (pre post' : List Item) (l : Nat) : Bool :=
  pre.all (fun x => x.wf && !x.isLab l) && post'.all (fun x => x.wf)

theorem bElimOK_valid (pre post' : List Item) (l : Nat) (h : bElimOK pre post' l = true) :
    (∀ n f, f.pc = 0 → (OB pre post' l).length ≤ (lrun (OB pre post' l) n f).pc →
      ∃ n', (NB pre post' l).length ≤ (lrun (NB pre post' l) n' f).pc ∧
        DEq (lrun (OB pre post' l) n f) (lrun (NB pre post' l) n' f)) ∧
    (∀ n' f, f.pc = 0 → (NB pre post' l).length ≤ (lrun (NB pre post' l) n' f).pc →
      ∃ n, (OB pre post' l).length ≤ (lrun (OB pre post' l) n f).pc ∧
        DEq (lrun (OB pre post' l) n f) (lrun (NB pre post' l) n' f)) := by
  unfold bElimOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  apply bElim_sound
  · intro x hx; exact (h1 x hx).2
  · intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact (h1 it h).1
    · exact h2 it h

end SirZF
