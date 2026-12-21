import SirZCert
open SirZT SirZF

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
  | ovL m =>
    have hv : f.v = g.v := by have := hc .vs; simpa [FCond.holds] using this
    simp only [lstep, hO, hN]
    by_cases hh : f.v = true
    · rw [if_pos hh, if_pos (hv ▸ hh)]
      exact ⟨(lidx_bElim pre post' l hpre m).symm, ov_deq f g ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · rw [if_neg hh, if_neg (hv ▸ hh)]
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
    intro f h; refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩; rw [h]; unfold psiB; simp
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

/-! ## 分岐を含む窓その 2: `mov xd, xs; cbz xd, L` → `mov xd, xs; cbz xs, L`(直後なので xd = xs)

`cbz` の直前が `mov` なら、cbz に着くのは `mov` の直後だけ(cbz はラベルではない)ので、そこでは xd = xs。
置き換え前後のプログラムは同じ長さで、実行は pc も含めて完全に一致する。
その後 `mov` を消す(xd が死んでいれば)のは既存の `peepOK` の仕事。 -/

def CP (A B : List Item) (r r' : Nat) (nz : Bool) (c l : Nat) : List Item :=
  A ++ (Item.ins (FI.mov r r') :: Item.cbzL nz c l :: B)

theorem cp_len (A B : List Item) (r r' : Nat) (nz : Bool) (c c' l : Nat) :
    (CP A B r r' nz c l).length = (CP A B r r' nz c' l).length := by simp [CP]

theorem lidx_cp (A B : List Item) (r r' : Nat) (nz : Bool) (c c' l m : Nat) :
    lidx (CP A B r r' nz c l) m = lidx (CP A B r r' nz c' l) m := by
  unfold lidx CP; simp only [List.findIdx_append, List.findIdx_cons, Item.isLab]; rfl

theorem lidx_cp_ne (A B : List Item) (r r' : Nat) (nz : Bool) (c l m : Nat) :
    lidx (CP A B r r' nz c l) m ≠ A.length + 1 := by
  unfold CP
  by_cases h : ∃ x ∈ A, x.isLab m = true
  · rw [lidx_append_left _ _ _ h]
    have : lidx A m < A.length := by unfold lidx; rw [List.findIdx_lt_length]; exact h
    omega
  · have h' : ∀ x ∈ A, x.isLab m = false := by
      intro x hx; cases e : x.isLab m
      · rfl
      · exact absurd ⟨x, hx, e⟩ h
    rw [lidx_append_right _ _ _ h']
    have : lidx (Item.ins (FI.mov r r') :: Item.cbzL nz c l :: B) m = lidx B m + 2 := by
      unfold lidx; simp [List.findIdx_cons, Item.isLab]
    omega

theorem lstep_pc_cases (P : List Item) (hwf : ∀ it ∈ P, it.wf = true) (f : FSt) (h : f.pc < P.length) :
    (lstep P f).pc = f.pc + 1 ∨ ∃ m, (lstep P f).pc = lidx P m := by
  obtain ⟨it, hit⟩ : ∃ it, P[f.pc]? = some it := ⟨_, List.getElem?_eq_getElem h⟩
  have hw := hwf it (List.mem_of_getElem? hit)
  cases it with
  | ins i => left; simp only [lstep, hit]; exact fstep_pc_nb i f hw
  | lab m => left; simp only [lstep, hit]
  | bcL c m => simp only [lstep, hit]; split <;> simp <;> exact Or.inr ⟨m, rfl⟩
  | bL m => right; simp only [lstep, hit]; exact ⟨m, rfl⟩
  | tbzL nz r b m => simp only [lstep, hit]; split <;> simp <;> exact Or.inr ⟨m, rfl⟩
  | cbzL nz r m => simp only [lstep, hit]; split <;> simp <;> exact Or.inr ⟨m, rfl⟩
  | ovL m => simp only [lstep, hit]; split <;> simp <;> exact Or.inr ⟨m, rfl⟩

theorem lstep_congr (P Q : List Item) (f : FSt) (hg : P[f.pc]? = Q[f.pc]?) (hl : ∀ m, lidx P m = lidx Q m) :
    lstep P f = lstep Q f := by
  unfold lstep; rw [hg]; simp only [hl]

theorem cp_get (A B : List Item) (r r' : Nat) (nz : Bool) (c c' l j : Nat) (hj : j ≠ A.length + 1) :
    (CP A B r r' nz c l)[j]? = (CP A B r r' nz c' l)[j]? := by
  unfold CP
  by_cases h : j < A.length
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, j - A.length = d := ⟨_, rfl⟩
    rw [hd]
    match d, hd with
    | 0, _ => rfl
    | 1, hd => omega
    | d + 2, _ => simp

theorem cbzSub_run (A B : List Item) (r r' : Nat) (nz : Bool) (l : Nat) (hwf : ∀ it ∈ A ++ B, it.wf = true) :
    ∀ n f, (f.pc = A.length + 1 → f.r r = f.r r') →
      lrun (CP A B r r' nz r l) n f = lrun (CP A B r r' nz r' l) n f := by
  have hlen := cp_len A B r r' nz r r' l
  have hwfP : ∀ it ∈ CP A B r r' nz r l, it.wf = true := by
    intro it hit
    unfold CP at hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with h | h | h | h
    · exact hwf it (List.mem_append_left _ h)
    · subst h; rfl
    · subst h; rfl
    · exact hwf it (List.mem_append_right _ h)
  have hget : (CP A B r r' nz r l)[A.length + 1]? = some (Item.cbzL nz r l) := by
    unfold CP; rw [List.getElem?_append_right (by omega)]; simp
  have hget' : (CP A B r r' nz r' l)[A.length + 1]? = some (Item.cbzL nz r' l) := by
    unfold CP; rw [List.getElem?_append_right (by omega)]; simp
  have hmov : (CP A B r r' nz r l)[A.length]? = some (Item.ins (FI.mov r r')) := by
    unfold CP; rw [List.getElem?_append_right (by omega)]; simp
  -- 1 歩が一致
  have hstep : ∀ f : FSt, (f.pc = A.length + 1 → f.r r = f.r r') →
      lstep (CP A B r r' nz r l) f = lstep (CP A B r r' nz r' l) f := by
    intro f hI
    by_cases hk : f.pc = A.length + 1
    · have e := hI hk
      unfold lstep; rw [hk, hget, hget']
      simp only [e, lidx_cp A B r r' nz r r' l]
    · exact lstep_congr _ _ f (cp_get A B r r' nz r r' l _ hk) (lidx_cp A B r r' nz r r' l)
  -- 不変量は保たれる
  have hpres : ∀ f : FSt, (f.pc = A.length + 1 → f.r r = f.r r') →
      ((lstep (CP A B r r' nz r l) f).pc = A.length + 1 → (lstep (CP A B r r' nz r l) f).r r = (lstep (CP A B r r' nz r l) f).r r') := by
    intro f hI h2
    by_cases hlt : f.pc < (CP A B r r' nz r l).length
    · rcases lstep_pc_cases _ hwfP f hlt with h | ⟨m, h⟩
      · have hf : f.pc = A.length := by omega
        have e : lstep (CP A B r r' nz r l) f = fstep (FI.mov r r') f := by
          unfold lstep; rw [hf, hmov]
        rw [e]; simp [fstep, FSt.set]
      · exact absurd (h ▸ h2) (lidx_cp_ne A B r r' nz r l m)
    · have e : lstep (CP A B r r' nz r l) f = f := by
        unfold lstep
        have : (CP A B r r' nz r l)[f.pc]? = none := List.getElem?_eq_none (by omega)
        rw [this]
      rw [e] at h2 ⊢; exact hI h2
  intro n
  induction n with
  | zero => intro f _; rfl
  | succ n ih =>
    intro f hI
    by_cases hlt : f.pc < (CP A B r r' nz r l).length
    · have hlt' : f.pc < (CP A B r r' nz r' l).length := by omega
      simp only [lrun, hlt, hlt', ite_true]
      rw [← hstep f hI]
      exact ih _ (hpres f hI)
    · have hlt' : ¬ f.pc < (CP A B r r' nz r' l).length := by omega
      simp [lrun, hlt, hlt']

def cbzSubOK (A B : List Item) : Bool := (A ++ B).all (fun x => x.wf)

theorem cbzSubOK_valid (A B : List Item) (r r' : Nat) (nz : Bool) (l : Nat) (h : cbzSubOK A B = true) :
    ∀ n f, f.pc = 0 → lrun (CP A B r r' nz r l) n f = lrun (CP A B r r' nz r' l) n f := by
  intro n f hf
  apply cbzSub_run
  · intro it hit; unfold cbzSubOK at h; exact List.all_eq_true.mp h it hit
  · intro h0; omega

/-! ## 分岐を含む窓その 3: 分岐の反転 `b.c L0; b L1; L0:` → `b.!c L1; L0:` -/

def FCond.neg : FCond → FCond
  | .eq => .ne | .ne => .eq | .cs => .cc | .cc => .cs | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt

theorem holds_neg (c : FCond) (s : FSt) : c.neg.holds s = !c.holds s := by
  cases c <;> simp [FCond.neg, FCond.holds] <;> cases s.n <;> cases s.v <;> simp

def OI (pre post' : List Item) (c : FCond) (l0 l1 : Nat) : List Item :=
  pre ++ (Item.bcL c l0 :: Item.bL l1 :: Item.lab l0 :: post')
def NI (pre post' : List Item) (c : FCond) (l0 l1 : Nat) : List Item :=
  pre ++ (Item.bcL c.neg l1 :: Item.lab l0 :: post')

theorem lidx_inv (pre post' : List Item) (c : FCond) (l0 l1 : Nat) (_hpre : ∀ x ∈ pre, x.isLab l0 = false) (m : Nat) :
    psiB pre.length (lidx (OI pre post' c l0 l1) m) = lidx (NI pre post' c l0 l1) m := by
  unfold OI NI
  by_cases h : ∃ x ∈ pre, x.isLab m = true
  · rw [lidx_append_left _ _ _ h, lidx_append_left _ _ _ h]
    have : lidx pre m < pre.length := by unfold lidx; rw [List.findIdx_lt_length]; exact h
    unfold psiB; split <;> omega
  · have h' : ∀ x ∈ pre, x.isLab m = false := by
      intro x hx; cases e : x.isLab m
      · rfl
      · exact absurd ⟨x, hx, e⟩ h
    rw [lidx_append_right _ _ _ h', lidx_append_right _ _ _ h']
    have e1 : lidx (Item.bcL c l0 :: Item.bL l1 :: Item.lab l0 :: post') m = lidx (Item.lab l0 :: post') m + 2 := by
      unfold lidx; simp [List.findIdx_cons, Item.isLab]
    have e2 : lidx (Item.bcL c.neg l1 :: Item.lab l0 :: post') m = lidx (Item.lab l0 :: post') m + 1 := by
      unfold lidx; simp [List.findIdx_cons, Item.isLab]
    rw [e1, e2]; unfold psiB; split <;> omega

theorem lidx_inv_l0 (pre post' : List Item) (c : FCond) (l0 l1 : Nat) (hpre : ∀ x ∈ pre, x.isLab l0 = false) :
    lidx (OI pre post' c l0 l1) l0 = pre.length + 2 := by
  unfold OI; rw [lidx_append_right _ _ _ hpre]; unfold lidx; simp [List.findIdx_cons, Item.isLab]

theorem lidx_inv_l0N (pre post' : List Item) (c : FCond) (l0 l1 : Nat) (hpre : ∀ x ∈ pre, x.isLab l0 = false) :
    lidx (NI pre post' c l0 l1) l0 = pre.length + 1 := by
  unfold NI; rw [lidx_append_right _ _ _ hpre]; unfold lidx; simp [List.findIdx_cons, Item.isLab]

theorem ri_item (pre post' : List Item) (c0 : FCond) (l0 l1 : Nat) (hwf : ∀ it ∈ pre ++ post', it.wf = true) (f g : FSt)
    (hR : RB pre.length f g) (hlt : f.pc < (OI pre post' c0 l0 l1).length) (hne : f.pc ≠ pre.length)
    (hne2 : f.pc ≠ pre.length + 1) :
    ∃ it, (OI pre post' c0 l0 l1)[f.pc]? = some it ∧ (NI pre post' c0 l0 l1)[g.pc]? = some it ∧ it.wf = true := by
  have hg := hR.1
  unfold OI NI at *
  by_cases hp : f.pc < pre.length
  · have e : g.pc = f.pc := by rw [hg]; unfold psiB; simp; omega
    have hl : pre[f.pc]? = some pre[f.pc] := List.getElem?_eq_getElem hp
    refine ⟨pre[f.pc], ?_, ?_, hwf _ (List.mem_append_left _ (List.getElem_mem hp))⟩
    · rw [List.getElem?_append_left hp]; exact hl
    · rw [e, List.getElem?_append_left hp]; exact hl
  · have e : g.pc = f.pc - 1 := by rw [hg]; unfold psiB; split <;> omega
    have hlt' : f.pc - 2 - pre.length < (Item.lab l0 :: post').length := by
      simp at hlt ⊢; omega
    have hl : f.pc - pre.length = (f.pc - 2 - pre.length) + 2 := by omega
    have hl2 : g.pc - pre.length = (f.pc - 2 - pre.length) + 1 := by omega
    refine ⟨(Item.lab l0 :: post')[f.pc - 2 - pre.length], ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), hl, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_eq_getElem hlt']
    · rw [List.getElem?_append_right (by omega), hl2, List.getElem?_cons_succ, List.getElem?_eq_getElem hlt']
    · have hm := List.getElem_mem hlt'
      simp only [List.mem_cons] at hm
      rcases hm with h | h
      · rw [h]; rfl
      · exact hwf _ (List.mem_append_right _ h)

theorem ri_step (pre post' : List Item) (c0 : FCond) (l0 l1 : Nat) (hpre : ∀ x ∈ pre, x.isLab l0 = false)
    (hwf : ∀ it ∈ pre ++ post', it.wf = true) (f g : FSt)
    (hR : RB pre.length f g) (hlt : f.pc < (OI pre post' c0 l0 l1).length) (hne : f.pc ≠ pre.length) (hne2 : f.pc ≠ pre.length + 1) :
    RB pre.length (lstep (OI pre post' c0 l0 l1) f) (lstep (NI pre post' c0 l0 l1) g) := by
  obtain ⟨it, hO, hN, hw⟩ := ri_item pre post' c0 l0 l1 hwf f g hR hlt hne hne2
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
      exact ⟨(lidx_inv pre post' c0 l0 l1 hpre m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh, ite_false]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | bL m =>
    simp only [lstep, hO, hN]
    exact ⟨(lidx_inv pre post' c0 l0 l1 hpre m).symm, h1, h2, h3, h4, h5, h6⟩
  | tbzL nz r b m =>
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : (f.r r).getLsbD b = nz
    · simp only [hh, ite_true]
      exact ⟨(lidx_inv pre post' c0 l0 l1 hpre m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh, ite_false]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | cbzL nz r m =>
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : decide (f.r r = 0) = !nz
    · simp only [hh, ite_true]
      exact ⟨(lidx_inv pre post' c0 l0 l1 hpre m).symm, h1, h2, h3, h4, h5, h6⟩
    · simp only [hh, ite_false]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩
  | ovL m =>
    have hv : f.v = g.v := by have := hc .vs; simpa [FCond.holds] using this
    simp only [lstep, hO, hN]
    by_cases hh : f.v = true
    · rw [if_pos hh, if_pos (hv ▸ hh)]
      exact ⟨(lidx_inv pre post' c0 l0 l1 hpre m).symm, ov_deq f g ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · rw [if_neg hh, if_neg (hv ▸ hh)]
      exact ⟨hnx.symm, h1, h2, h3, h4, h5, h6⟩


theorem oi_len (pre post' : List Item) (c : FCond) (l0 l1 : Nat) :
    (OI pre post' c l0 l1).length = (NI pre post' c l0 l1).length + 1 := by
  simp [OI, NI]; omega

theorem oi_get0 (pre post' : List Item) (c : FCond) (l0 l1 : Nat) :
    (OI pre post' c l0 l1)[pre.length]? = some (Item.bcL c l0) := by
  unfold OI; rw [List.getElem?_append_right (by omega)]; simp

theorem oi_get1 (pre post' : List Item) (c : FCond) (l0 l1 : Nat) :
    (OI pre post' c l0 l1)[pre.length + 1]? = some (Item.bL l1) := by
  unfold OI; rw [List.getElem?_append_right (by omega)]; simp

theorem ni_get0 (pre post' : List Item) (c : FCond) (l0 l1 : Nat) :
    (NI pre post' c l0 l1)[pre.length]? = some (Item.bcL c.neg l1) := by
  unfold NI; rw [List.getElem?_append_right (by omega)]; simp

theorem lidx_inv_ne (pre post' : List Item) (c : FCond) (l0 l1 : Nat) (m : Nat) :
    lidx (OI pre post' c l0 l1) m ≠ pre.length + 1 := by
  unfold OI
  by_cases h : ∃ x ∈ pre, x.isLab m = true
  · rw [lidx_append_left _ _ _ h]
    have : lidx pre m < pre.length := by unfold lidx; rw [List.findIdx_lt_length]; exact h
    omega
  · have h' : ∀ x ∈ pre, x.isLab m = false := by
      intro x hx; cases e : x.isLab m
      · rfl
      · exact absurd ⟨x, hx, e⟩ h
    rw [lidx_append_right _ _ _ h']
    have e1 : lidx (Item.bcL c l0 :: Item.bL l1 :: Item.lab l0 :: post') m = lidx (Item.lab l0 :: post') m + 2 := by
      unfold lidx; simp [List.findIdx_cons, Item.isLab]
    omega

theorem ri_head (pre post' : List Item) (c0 : FCond) (l0 l1 : Nat) (hpre : ∀ x ∈ pre, x.isLab l0 = false)
    (f g : FSt) (hR : RB pre.length f g) (hp : f.pc = pre.length) :
    (c0.holds f = true → lstep (OI pre post' c0 l0 l1) f = { f with pc := pre.length + 2 } ∧
        lstep (NI pre post' c0 l0 l1) g = { g with pc := pre.length + 1 } ∧
        RB pre.length { f with pc := pre.length + 2 } { g with pc := pre.length + 1 }) ∧
    (c0.holds f = false → lstep (OI pre post' c0 l0 l1) f = { f with pc := pre.length + 1 } ∧
        lstep (OI pre post' c0 l0 l1) { f with pc := pre.length + 1 } = { f with pc := lidx (OI pre post' c0 l0 l1) l1 } ∧
        lstep (NI pre post' c0 l0 l1) g = { g with pc := lidx (NI pre post' c0 l0 l1) l1 } ∧
        RB pre.length { f with pc := lidx (OI pre post' c0 l0 l1) l1 } { g with pc := lidx (NI pre post' c0 l0 l1) l1 }) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR.2
  have hg : g.pc = pre.length := by rw [hR.1, hp]; unfold psiB; simp
  have hc : c0.holds f = c0.holds g := by simp [FCond.holds, h3, h4, h5, h6]
  have hn : c0.neg.holds g = !c0.holds f := by rw [holds_neg, hc]
  constructor
  · intro hh
    have eN : lstep (NI pre post' c0 l0 l1) g = { g with pc := pre.length + 1 } := by
      unfold lstep; rw [hg, ni_get0]; simp only [hn, hh]; simp [hg]
    refine ⟨?_, eN, ?_, ?_⟩
    · unfold lstep; rw [hp, oi_get0]; simp only [hh, ite_true]; rw [lidx_inv_l0 pre post' c0 l0 l1 hpre]
    · show pre.length + 1 = psiB pre.length (pre.length + 2); unfold psiB; simp
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro hh
    have eN : lstep (NI pre post' c0 l0 l1) g = { g with pc := lidx (NI pre post' c0 l0 l1) l1 } := by
      unfold lstep; rw [hg, ni_get0]; simp only [hn, hh]; simp
    have e1 : lstep (OI pre post' c0 l0 l1) f = { f with pc := pre.length + 1 } := by
      unfold lstep; rw [hp, oi_get0]; simp only [hh]; simp [hp]
    refine ⟨e1, ?_, eN, ?_, ?_⟩
    · unfold lstep; simp only [oi_get1]
    · exact (lidx_inv pre post' c0 l0 l1 hpre l1).symm
    · exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem oi_wf (pre post' : List Item) (c : FCond) (l0 l1 : Nat) (hwf : ∀ it ∈ pre ++ post', it.wf = true) :
    ∀ it ∈ OI pre post' c l0 l1, it.wf = true := by
  intro it hit
  unfold OI at hit
  simp only [List.mem_append, List.mem_cons] at hit
  rcases hit with h | h | h | h | h
  · exact hwf it (List.mem_append_left _ h)
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl
  · exact hwf it (List.mem_append_right _ h)

/-- 旧の 1 歩のあと pc が `b L1` の位置にならない -/
theorem ri_ne (pre post' : List Item) (c0 : FCond) (l0 l1 : Nat) (hwf : ∀ it ∈ pre ++ post', it.wf = true)
    (f : FSt) (hlt : f.pc < (OI pre post' c0 l0 l1).length) (hne : f.pc ≠ pre.length) :
    (lstep (OI pre post' c0 l0 l1) f).pc ≠ pre.length + 1 := by
  rcases lstep_pc_cases _ (oi_wf pre post' c0 l0 l1 hwf) f hlt with h | ⟨m, h⟩
  · omega
  · rw [h]; exact lidx_inv_ne pre post' c0 l0 l1 m

theorem ri_fwd_aux (pre post' : List Item) (c0 : FCond) (l0 l1 : Nat) (hpre : ∀ x ∈ pre, x.isLab l0 = false)
    (hwf : ∀ it ∈ pre ++ post', it.wf = true) :
    ∀ n f g, RB pre.length f g → f.pc ≠ pre.length + 1 →
      (OI pre post' c0 l0 l1).length ≤ (lrun (OI pre post' c0 l0 l1) n f).pc →
      ∃ n', (NI pre post' c0 l0 l1).length ≤ (lrun (NI pre post' c0 l0 l1) n' g).pc ∧
        DEq (lrun (OI pre post' c0 l0 l1) n f) (lrun (NI pre post' c0 l0 l1) n' g) := by
  have hlen := oi_len pre post' c0 l0 l1
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro f g hR hn1 hend
    by_cases hlt : f.pc < (OI pre post' c0 l0 l1).length
    · obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := by
        cases n with
        | zero => simp only [lrun] at hend; omega
        | succ n0 => exact ⟨n0, rfl⟩
      have e1 : lrun (OI pre post' c0 l0 l1) (n0 + 1) f = lrun (OI pre post' c0 l0 l1) n0 (lstep (OI pre post' c0 l0 l1) f) := by
        simp [lrun, hlt]
      have hg : g.pc < (NI pre post' c0 l0 l1).length := by
        have := hR.1; unfold psiB at this; split at this <;> simp [OI, NI] at hlt ⊢ <;> omega
      by_cases hp : f.pc = pre.length
      · obtain ⟨hH1, hH2⟩ := ri_head pre post' c0 l0 l1 hpre f g hR hp
        by_cases hh : c0.holds f = true
        · obtain ⟨eO, eN, hR2⟩ := hH1 hh
          rw [e1, eO] at hend ⊢
          have hne : ({ f with pc := pre.length + 2 } : FSt).pc ≠ pre.length + 1 := by
            show pre.length + 2 ≠ _; omega
          obtain ⟨n', h1, h2⟩ := ih n0 (by omega) _ _ hR2 hne hend
          refine ⟨n' + 1, ?_, ?_⟩
          · simp only [lrun, hg, ite_true, eN]; exact h1
          · simp only [lrun, hg, ite_true, eN]; exact h2
        · have hh' : c0.holds f = false := by simpa using hh
          obtain ⟨eO, eO2, eN, hR2⟩ := hH2 hh'
          rw [e1, eO] at hend ⊢
          have hlt2 : ({ f with pc := pre.length + 1 } : FSt).pc < (OI pre post' c0 l0 l1).length := by
            show pre.length + 1 < _; simp [OI] at hlen ⊢
          cases n0 with
          | zero => simp only [lrun] at hend; simp [OI] at hend
          | succ n1 =>
            have e2 : lrun (OI pre post' c0 l0 l1) (n1 + 1) { f with pc := pre.length + 1 } =
                lrun (OI pre post' c0 l0 l1) n1 { f with pc := lidx (OI pre post' c0 l0 l1) l1 } := by
              simp only [lrun, hlt2, ite_true]; rw [eO2]
            rw [e2] at hend ⊢
            have hne := lidx_inv_ne pre post' c0 l0 l1 l1
            obtain ⟨n', h1, h2⟩ := ih n1 (by omega) _ _ hR2 hne hend
            refine ⟨n' + 1, ?_, ?_⟩
            · simp only [lrun, hg, ite_true, eN]; exact h1
            · simp only [lrun, hg, ite_true, eN]; exact h2
      · have hR2 := ri_step pre post' c0 l0 l1 hpre hwf f g hR hlt hp hn1
        have hne := ri_ne pre post' c0 l0 l1 hwf f hlt hp
        rw [e1] at hend ⊢
        obtain ⟨n', h1, h2⟩ := ih n0 (by omega) _ _ hR2 hne hend
        refine ⟨n' + 1, ?_, ?_⟩
        · simp only [lrun, hg, ite_true]; exact h1
        · simp only [lrun, hg, ite_true]; exact h2
    · have e1 := lrun_stop (OI pre post' c0 l0 l1) f (by omega) n
      rw [e1] at hend ⊢
      refine ⟨0, ?_, hR.2⟩
      simp only [lrun]
      rw [hR.1]; unfold psiB; split <;> omega

theorem ri_rev_aux (pre post' : List Item) (c0 : FCond) (l0 l1 : Nat) (hpre : ∀ x ∈ pre, x.isLab l0 = false)
    (hwf : ∀ it ∈ pre ++ post', it.wf = true) :
    ∀ n' f g, RB pre.length f g → f.pc ≠ pre.length + 1 →
      (NI pre post' c0 l0 l1).length ≤ (lrun (NI pre post' c0 l0 l1) n' g).pc →
      ∃ n, (OI pre post' c0 l0 l1).length ≤ (lrun (OI pre post' c0 l0 l1) n f).pc ∧
        DEq (lrun (OI pre post' c0 l0 l1) n f) (lrun (NI pre post' c0 l0 l1) n' g) := by
  have hlen := oi_len pre post' c0 l0 l1
  intro n'
  induction n' with
  | zero =>
    intro f g hR hn1 hend
    simp only [lrun] at hend
    refine ⟨0, ?_, hR.2⟩
    simp only [lrun]
    have h := hR.1; unfold psiB at h; split at h <;> simp [NI, OI] at hend hlen ⊢ <;> omega
  | succ n' ih =>
    intro f g hR hn1 hend
    by_cases hg : g.pc < (NI pre post' c0 l0 l1).length
    · have hlt : f.pc < (OI pre post' c0 l0 l1).length := by
        have := hR.1; unfold psiB at this; split at this <;> omega
      have e1 : lrun (NI pre post' c0 l0 l1) (n' + 1) g = lrun (NI pre post' c0 l0 l1) n' (lstep (NI pre post' c0 l0 l1) g) := by
        simp [lrun, hg]
      rw [e1] at hend ⊢
      by_cases hp : f.pc = pre.length
      · obtain ⟨hH1, hH2⟩ := ri_head pre post' c0 l0 l1 hpre f g hR hp
        by_cases hh : c0.holds f = true
        · obtain ⟨eO, eN, hR2⟩ := hH1 hh
          rw [eN] at hend ⊢
          have hne : ({ f with pc := pre.length + 2 } : FSt).pc ≠ pre.length + 1 := by
            show pre.length + 2 ≠ _; omega
          obtain ⟨n, h1, h2⟩ := ih _ _ hR2 hne hend
          refine ⟨n + 1, ?_, ?_⟩
          · simp only [lrun, hlt, ite_true, eO]; exact h1
          · simp only [lrun, hlt, ite_true, eO]; exact h2
        · have hh' : c0.holds f = false := by simpa using hh
          obtain ⟨eO, eO2, eN, hR2⟩ := hH2 hh'
          rw [eN] at hend ⊢
          have hlt2 : ({ f with pc := pre.length + 1 } : FSt).pc < (OI pre post' c0 l0 l1).length := by
            show pre.length + 1 < _; simp [OI] at hlen ⊢
          have hne := lidx_inv_ne pre post' c0 l0 l1 l1
          obtain ⟨n, h1, h2⟩ := ih _ _ hR2 hne hend
          have e2 : lrun (OI pre post' c0 l0 l1) (n + 2) f = lrun (OI pre post' c0 l0 l1) n { f with pc := lidx (OI pre post' c0 l0 l1) l1 } := by
            show lrun _ ((n + 1) + 1) f = _
            simp only [lrun, hlt, ite_true, eO]
            simp only [lrun, hlt2, ite_true, eO2]
          refine ⟨n + 2, ?_, ?_⟩
          · rw [e2]; exact h1
          · rw [e2]; exact h2
      · have hR2 := ri_step pre post' c0 l0 l1 hpre hwf f g hR hlt hp hn1
        have hne := ri_ne pre post' c0 l0 l1 hwf f hlt hp
        obtain ⟨n, h1, h2⟩ := ih _ _ hR2 hne hend
        refine ⟨n + 1, ?_, ?_⟩
        · simp only [lrun, hlt, ite_true]; exact h1
        · simp only [lrun, hlt, ite_true]; exact h2
    · have e1 := lrun_stop (NI pre post' c0 l0 l1) g (by omega) (n' + 1)
      rw [e1] at hend ⊢
      refine ⟨0, ?_, hR.2⟩
      simp only [lrun]
      have h := hR.1; unfold psiB at h; split at h <;> simp [NI, OI] at hg hlen ⊢ <;> omega

def invBrOK (pre post' : List Item) (l0 : Nat) : Bool :=
  pre.all (fun x => x.wf && !x.isLab l0) && post'.all (fun x => x.wf)

theorem invBrOK_valid (pre post' : List Item) (c0 : FCond) (l0 l1 : Nat) (h : invBrOK pre post' l0 = true) :
    (∀ n f, f.pc = 0 → (OI pre post' c0 l0 l1).length ≤ (lrun (OI pre post' c0 l0 l1) n f).pc →
      ∃ n', (NI pre post' c0 l0 l1).length ≤ (lrun (NI pre post' c0 l0 l1) n' f).pc ∧
        DEq (lrun (OI pre post' c0 l0 l1) n f) (lrun (NI pre post' c0 l0 l1) n' f)) ∧
    (∀ n' f, f.pc = 0 → (NI pre post' c0 l0 l1).length ≤ (lrun (NI pre post' c0 l0 l1) n' f).pc →
      ∃ n, (OI pre post' c0 l0 l1).length ≤ (lrun (OI pre post' c0 l0 l1) n f).pc ∧
        DEq (lrun (OI pre post' c0 l0 l1) n f) (lrun (NI pre post' c0 l0 l1) n' f)) := by
  unfold invBrOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hpre : ∀ x ∈ pre, x.isLab l0 = false := fun x hx => (h1 x hx).2
  have hwf : ∀ it ∈ pre ++ post', it.wf = true := by
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact (h1 it h).1
    · exact h2 it h
  have hR : ∀ f : FSt, f.pc = 0 → RB pre.length f f := by
    intro f h; refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩; rw [h]; unfold psiB; simp
  have hn : ∀ f : FSt, f.pc = 0 → f.pc ≠ pre.length + 1 := by intro f h; omega
  exact ⟨fun n f h => ri_fwd_aux pre post' c0 l0 l1 hpre hwf n f f (hR f h) (hn f h),
         fun n' f h => ri_rev_aux pre post' c0 l0 l1 hpre hwf n' f f (hR f h) (hn f h)⟩

/-! ## 分岐を含む窓その 4: 末尾に到達できない塊を足す(`.Ltrap: mov x16,#1; .Ltrap_halt: wfi; b .Ltrap_halt`)

旧 `O` は無条件分岐で終わり(素通りで塊に入らない)、足す塊 `E` のラベルは `O` のどの分岐の行き先でもない。
するとプログラムの外へ出る pc は `O.length` から `O.length + E.length` に変わるだけで、実行は 1 歩ずつ対応する。 -/

def Item.tg (m : Nat) : Item → Bool
  | .bcL _ l => l == m
  | .bL l => l == m
  | .tbzL _ _ _ l => l == m
  | .cbzL _ _ l => l == m
  | .ovL l => l == m
  | _ => false

def psiE (n e k : Nat) : Nat := if k < n then k else k + e

def RE (n e : Nat) (f g : FSt) : Prop := g.pc = psiE n e f.pc ∧ DEq f g

theorem lidx_ext (O E : List Item) (m : Nat) (hm : ∀ x ∈ E, x.isLab m = false) :
    psiE O.length E.length (lidx O m) = lidx (O ++ E) m := by
  by_cases h : ∃ x ∈ O, x.isLab m = true
  · rw [lidx_append_left _ _ _ h]
    have : lidx O m < O.length := by unfold lidx; rw [List.findIdx_lt_length]; exact h
    unfold psiE; simp [this]
  · have h' : ∀ x ∈ O, x.isLab m = false := by
      intro x hx; cases e : x.isLab m
      · rfl
      · exact absurd ⟨x, hx, e⟩ h
    rw [lidx_append_right _ _ _ h']
    have e1 : lidx O m = O.length := by
      unfold lidx; exact List.findIdx_eq_length.mpr (fun x hx => by rw [h' x hx])
    have e2 : lidx E m = E.length := by
      unfold lidx; exact List.findIdx_eq_length.mpr (fun x hx => by rw [hm x hx])
    rw [e1, e2]; unfold psiE; simp

theorem re_step (A E : List Item) (x : Nat) (hwf : ∀ it ∈ A ++ [Item.bL x], it.wf = true)
    (hE : ∀ it ∈ A ++ [Item.bL x], ∀ m, it.tg m = true → ∀ y ∈ E, y.isLab m = false)
    (f g : FSt) (hR : RE (A ++ [Item.bL x]).length E.length f g) (hlt : f.pc < (A ++ [Item.bL x]).length) :
    RE (A ++ [Item.bL x]).length E.length (lstep (A ++ [Item.bL x]) f) (lstep ((A ++ [Item.bL x]) ++ E) g) := by
  have hg : g.pc = f.pc := by rw [hR.1]; unfold psiE; rw [if_pos hlt]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR.2
  have hO : (A ++ [Item.bL x])[f.pc]? = some (A ++ [Item.bL x])[f.pc] := List.getElem?_eq_getElem hlt
  have hN : ((A ++ [Item.bL x]) ++ E)[g.pc]? = (A ++ [Item.bL x])[f.pc]? := by
    rw [hg, List.getElem?_append_left hlt]
  generalize (A ++ [Item.bL x])[f.pc] = it at hO
  have hmem := List.mem_of_getElem? hO
  have hw := hwf it hmem
  rw [hO] at hN
  -- 素通りの先は塊に入らない
  have hfall : (∃ y, it = Item.bL y) ∨ f.pc + 1 < (A ++ [Item.bL x]).length := by
    by_cases hl : f.pc + 1 < (A ++ [Item.bL x]).length
    · exact Or.inr hl
    · left
      have : f.pc = A.length := by simp at hlt hl; omega
      rw [this, List.getElem?_append_right (by omega)] at hO
      simp at hO
      exact ⟨x, hO.symm⟩
  have hnx : f.pc + 1 < (A ++ [Item.bL x]).length → g.pc + 1 = psiE (A ++ [Item.bL x]).length E.length (f.pc + 1) := by
    intro h; rw [hg]; unfold psiE; rw [if_pos h]
  have hc : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  have hj : ∀ m, it.tg m = true → lidx ((A ++ [Item.bL x]) ++ E) m =
      psiE (A ++ [Item.bL x]).length E.length (lidx (A ++ [Item.bL x]) m) := fun m hm => (lidx_ext _ _ m (hE it hmem m hm)).symm
  cases it with
  | ins i =>
    have hnb : i.nb = true := hw
    have hl : f.pc + 1 < (A ++ [Item.bL x]).length := by
      rcases hfall with ⟨y, hy⟩ | h
      · cases hy
      · exact h
    simp only [lstep, hO, hN]
    refine ⟨?_, step_deq i f g ⟨h1, h2, h3, h4, h5, h6⟩⟩
    rw [fstep_pc_nb i f hnb, fstep_pc_nb i g hnb]; exact hnx hl
  | lab m =>
    have hl : f.pc + 1 < (A ++ [Item.bL x]).length := by
      rcases hfall with ⟨y, hy⟩ | h
      · cases hy
      · exact h
    simp only [lstep, hO, hN]
    exact ⟨hnx hl, h1, h2, h3, h4, h5, h6⟩
  | bcL c m =>
    have hl : f.pc + 1 < (A ++ [Item.bL x]).length := by
      rcases hfall with ⟨y, hy⟩ | h
      · cases hy
      · exact h
    simp only [lstep, hO, hN, ← hc c]
    by_cases hh : c.holds f = true
    · simp only [hh, ite_true]
      exact ⟨hj m (by simp [Item.tg]), h1, h2, h3, h4, h5, h6⟩
    · simp only [hh]
      exact ⟨hnx hl, h1, h2, h3, h4, h5, h6⟩
  | bL m =>
    simp only [lstep, hO, hN]
    exact ⟨hj m (by simp [Item.tg]), h1, h2, h3, h4, h5, h6⟩
  | tbzL nz r b m =>
    have hl : f.pc + 1 < (A ++ [Item.bL x]).length := by
      rcases hfall with ⟨y, hy⟩ | h
      · cases hy
      · exact h
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : (f.r r).getLsbD b = nz
    · simp only [hh, ite_true]
      exact ⟨hj m (by simp [Item.tg]), h1, h2, h3, h4, h5, h6⟩
    · simp only [hh]
      exact ⟨hnx hl, h1, h2, h3, h4, h5, h6⟩
  | cbzL nz r m =>
    have hl : f.pc + 1 < (A ++ [Item.bL x]).length := by
      rcases hfall with ⟨y, hy⟩ | h
      · cases hy
      · exact h
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : decide (f.r r = 0) = !nz
    · simp only [hh, ite_true]
      exact ⟨hj m (by simp [Item.tg]), h1, h2, h3, h4, h5, h6⟩
    · simp only [hh]
      exact ⟨hnx hl, h1, h2, h3, h4, h5, h6⟩
  | ovL m =>
    have hl : f.pc + 1 < (A ++ [Item.bL x]).length := by
      rcases hfall with ⟨y, hy⟩ | h
      · cases hy
      · exact h
    have hv : f.v = g.v := by have := hc .vs; simpa [FCond.holds] using this
    simp only [lstep, hO, hN]
    by_cases hh : f.v = true
    · rw [if_pos hh, if_pos (hv ▸ hh)]
      exact ⟨hj m (by simp [Item.tg]), ov_deq f g ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · rw [if_neg hh, if_neg (hv ▸ hh)]
      exact ⟨hnx hl, h1, h2, h3, h4, h5, h6⟩

theorem re_fwd (A E : List Item) (x : Nat) (hwf : ∀ it ∈ A ++ [Item.bL x], it.wf = true)
    (hE : ∀ it ∈ A ++ [Item.bL x], ∀ m, it.tg m = true → ∀ y ∈ E, y.isLab m = false) :
    ∀ n f g, RE (A ++ [Item.bL x]).length E.length f g →
      (A ++ [Item.bL x]).length ≤ (lrun (A ++ [Item.bL x]) n f).pc →
      ∃ n', ((A ++ [Item.bL x]) ++ E).length ≤ (lrun ((A ++ [Item.bL x]) ++ E) n' g).pc ∧
        DEq (lrun (A ++ [Item.bL x]) n f) (lrun ((A ++ [Item.bL x]) ++ E) n' g) := by
  intro n
  induction n with
  | zero =>
    intro f g hR hend
    simp only [lrun] at hend
    refine ⟨0, ?_, hR.2⟩
    simp only [lrun]
    rw [hR.1]; unfold psiE; rw [if_neg (by omega)]; simp at hend ⊢; omega
  | succ n ih =>
    intro f g hR hend
    by_cases hlt : f.pc < (A ++ [Item.bL x]).length
    · have hg : g.pc < ((A ++ [Item.bL x]) ++ E).length := by
        rw [hR.1]; unfold psiE; rw [if_pos hlt]; simp at hlt ⊢; omega
      have e1 : lrun (A ++ [Item.bL x]) (n + 1) f = lrun (A ++ [Item.bL x]) n (lstep (A ++ [Item.bL x]) f) := by
        simp only [lrun, hlt, ite_true]
      rw [e1] at hend ⊢
      obtain ⟨n', h1, h2⟩ := ih _ _ (re_step A E x hwf hE f g hR hlt) hend
      refine ⟨n' + 1, ?_, ?_⟩
      · simp only [lrun, hg, ite_true]; exact h1
      · simp only [lrun, hg, ite_true]; exact h2
    · have e1 := lrun_stop (A ++ [Item.bL x]) f (by omega) (n + 1)
      rw [e1] at hend ⊢
      refine ⟨0, ?_, hR.2⟩
      simp only [lrun]
      rw [hR.1]; unfold psiE; rw [if_neg hlt]; simp at hlt ⊢; omega

theorem re_rev (A E : List Item) (x : Nat) (hwf : ∀ it ∈ A ++ [Item.bL x], it.wf = true)
    (hE : ∀ it ∈ A ++ [Item.bL x], ∀ m, it.tg m = true → ∀ y ∈ E, y.isLab m = false) :
    ∀ n' f g, RE (A ++ [Item.bL x]).length E.length f g →
      ((A ++ [Item.bL x]) ++ E).length ≤ (lrun ((A ++ [Item.bL x]) ++ E) n' g).pc →
      ∃ n, (A ++ [Item.bL x]).length ≤ (lrun (A ++ [Item.bL x]) n f).pc ∧
        DEq (lrun (A ++ [Item.bL x]) n f) (lrun ((A ++ [Item.bL x]) ++ E) n' g) := by
  intro n'
  induction n' with
  | zero =>
    intro f g hR hend
    simp only [lrun] at hend
    refine ⟨0, ?_, hR.2⟩
    simp only [lrun]
    refine Classical.byContradiction (fun hlt => ?_)
    have h := hR.1; unfold psiE at h
    rw [if_pos (by omega)] at h
    simp at hend hlt h ⊢; omega
  | succ n' ih =>
    intro f g hR hend
    by_cases hlt : f.pc < (A ++ [Item.bL x]).length
    · have hg : g.pc < ((A ++ [Item.bL x]) ++ E).length := by
        rw [hR.1]; unfold psiE; rw [if_pos hlt]; simp at hlt ⊢; omega
      have e1 : lrun ((A ++ [Item.bL x]) ++ E) (n' + 1) g = lrun ((A ++ [Item.bL x]) ++ E) n' (lstep ((A ++ [Item.bL x]) ++ E) g) := by
        simp only [lrun, hg, ite_true]
      rw [e1] at hend ⊢
      obtain ⟨n, h1, h2⟩ := ih _ _ (re_step A E x hwf hE f g hR hlt) hend
      refine ⟨n + 1, ?_, ?_⟩
      · simp only [lrun, hlt, ite_true]; exact h1
      · simp only [lrun, hlt, ite_true]; exact h2
    · have hg : ¬ g.pc < ((A ++ [Item.bL x]) ++ E).length := by
        rw [hR.1]; unfold psiE; rw [if_neg hlt]; simp at hlt ⊢; omega
      have e1 := lrun_stop ((A ++ [Item.bL x]) ++ E) g (by omega) (n' + 1)
      rw [e1] at hend ⊢
      refine ⟨0, by show _ ≤ f.pc; omega, hR.2⟩

def extOK (A : List Item) (x : Nat) (E : List Item) : Bool :=
  (A ++ [Item.bL x]).all (fun it => it.wf) &&
  E.all (fun y => match y with
    | .lab m => (A ++ [Item.bL x]).all (fun it => !it.tg m)
    | _ => true)

theorem extOK_valid (A : List Item) (x : Nat) (E : List Item) (h : extOK A x E = true) :
    (∀ n f, f.pc = 0 → (A ++ [Item.bL x]).length ≤ (lrun (A ++ [Item.bL x]) n f).pc →
      ∃ n', ((A ++ [Item.bL x]) ++ E).length ≤ (lrun ((A ++ [Item.bL x]) ++ E) n' f).pc ∧
        DEq (lrun (A ++ [Item.bL x]) n f) (lrun ((A ++ [Item.bL x]) ++ E) n' f)) ∧
    (∀ n' f, f.pc = 0 → ((A ++ [Item.bL x]) ++ E).length ≤ (lrun ((A ++ [Item.bL x]) ++ E) n' f).pc →
      ∃ n, (A ++ [Item.bL x]).length ≤ (lrun (A ++ [Item.bL x]) n f).pc ∧
        DEq (lrun (A ++ [Item.bL x]) n f) (lrun ((A ++ [Item.bL x]) ++ E) n' f)) := by
  unfold extOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hwf : ∀ it ∈ A ++ [Item.bL x], it.wf = true := h1
  have hE : ∀ it ∈ A ++ [Item.bL x], ∀ m, it.tg m = true → ∀ y ∈ E, y.isLab m = false := by
    intro it hit m hm y hy
    have := h2 y hy
    cases y with
    | lab m' =>
      have h3 : (A ++ [Item.bL x]).all (fun it => !it.tg m') = true := h2 (Item.lab m') hy
      have h4 := List.all_eq_true.mp h3 it hit
      simp only [Item.isLab]
      refine Classical.byContradiction (fun hne => ?_)
      have : m' = m := by simpa using hne
      subst this; rw [hm] at h4; exact absurd h4 (by simp)
    | ins _ => rfl
    | bcL _ _ => rfl
    | bL _ => rfl
    | tbzL _ _ _ _ => rfl
    | cbzL _ _ _ => rfl
    | ovL _ => rfl
  have hR : ∀ f : FSt, f.pc = 0 → RE (A ++ [Item.bL x]).length E.length f f := by
    intro f h; refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩; rw [h]; unfold psiE; simp
  exact ⟨fun n f h => re_fwd A E x hwf hE n f f (hR f h), fun n' f h => re_rev A E x hwf hE n' f f (hR f h)⟩

/-! ## 事実つきの `cbz` の読み替え(avail)

入口で `r = r'`(事実 `(r, CB2 + r')`)が成り立つなら、`cbz xr, L` を `cbz xr', L` に替えても実行は(旗・レジスタ・枠・pc まで)同じ。 -/

def cbzSubFOK (pre post : List Item) (nz : Bool) (r r' l : Nat) (Fs : List (List Fact)) : Bool :=
  wfB pre && wfB post && decide (r < SL) && decide (r' < SL) && (Fs.getD pre.length []).contains (r, CB2 + r') &&
    invOK (pre ++ (Item.cbzL nz r l :: post)) Fs

theorem sw_get (pre post : List Item) (x y : Item) (i : Nat) (h : i ≠ pre.length) :
    (pre ++ (x :: post))[i]? = (pre ++ (y :: post))[i]? := by
  by_cases hi : i < pre.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have : i - pre.length = (i - pre.length - 1) + 1 := by omega
    rw [this]; simp

theorem sw_lidx (pre post : List Item) (x y : Item) (hx : ∀ l, x.isLab l = false) (hy : ∀ l, y.isLab l = false) (l : Nat) :
    lidx (pre ++ (x :: post)) l = lidx (pre ++ (y :: post)) l := by
  unfold lidx
  rw [List.findIdx_append, List.findIdx_append]
  simp [List.findIdx_cons, hx, hy]

theorem cbzSubF_run (pre post : List Item) (nz : Bool) (r r' l : Nat) (Fs : List (List Fact))
    (h : cbzSubFOK pre post nz r r' l Fs = true) :
    ∀ n f, f.pc = 0 → lrun (pre ++ (Item.cbzL nz r l :: post)) n f = lrun (pre ++ (Item.cbzL nz r' l :: post)) n f := by
  simp only [cbzSubFOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpre, hpost⟩, hrl⟩, hrr⟩, hfact⟩, hinv⟩ := h
  have hrl' : r < SL := by simpa using hrl
  have hrr' : r' < SL := by simpa using hrr
  have hwf : ∀ it ∈ pre ++ (Item.cbzL nz r l :: post), it.wf = true := by
    intro it hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with h1 | h1 | h1
    · exact List.all_eq_true.mp hpre it h1
    · subst h1; rfl
    · exact List.all_eq_true.mp hpost it h1
  have hlen : (pre ++ (Item.cbzL nz r l :: post)).length = (pre ++ (Item.cbzL nz r' l :: post)).length := by simp
  have hI := invF_step _ Fs hwf hinv
  have key : ∀ n f, InvF (pre ++ (Item.cbzL nz r l :: post)) Fs f →
      lrun (pre ++ (Item.cbzL nz r l :: post)) n f = lrun (pre ++ (Item.cbzL nz r' l :: post)) n f := by
    intro n
    induction n with
    | zero => intro f _; rfl
    | succ n ih =>
      intro f hf
      have hs : lstep (pre ++ (Item.cbzL nz r l :: post)) f = lstep (pre ++ (Item.cbzL nz r' l :: post)) f := by
        have hl : ∀ m, lidx (pre ++ (Item.cbzL nz r l :: post)) m = lidx (pre ++ (Item.cbzL nz r' l :: post)) m :=
          fun m => sw_lidx pre post _ _ (fun _ => rfl) (fun _ => rfl) m
        by_cases hp : f.pc = pre.length
        · have hlt : f.pc < (pre ++ (Item.cbzL nz r l :: post)).length := by simp [hp]
          have e := hf hlt
          have hm : (r, CB2 + r') ∈ Fs.getD f.pc [] := by rw [hp]; exact List.contains_iff_mem.mp hfact
          have e2 := e _ hm
          have hbd : r' < 18446744073709551616 := by unfold SL at hrr'; omega
          simp only [fv_reg _ _ hbd, fl_reg _ _ hrl'] at e2
          have g1 : (pre ++ (Item.cbzL nz r l :: post))[f.pc]? = some (Item.cbzL nz r l) := by
            rw [hp, List.getElem?_append_right (by omega)]; simp
          have g2 : (pre ++ (Item.cbzL nz r' l :: post))[f.pc]? = some (Item.cbzL nz r' l) := by
            rw [hp, List.getElem?_append_right (by omega)]; simp
          unfold lstep; rw [g1, g2]; simp only []; rw [e2, hl l]
        · unfold lstep; rw [sw_get pre post _ (Item.cbzL nz r' l) f.pc hp]; simp only [hl]
      by_cases hc : f.pc < (pre ++ (Item.cbzL nz r l :: post)).length
      · have hc' : f.pc < (pre ++ (Item.cbzL nz r' l :: post)).length := by rw [← hlen]; exact hc
        simp only [lrun, hc, hc', ite_true]
        rw [← hs]; exact ih _ (hI f hf)
      · have hc' : ¬ f.pc < (pre ++ (Item.cbzL nz r' l :: post)).length := by rw [← hlen]; exact hc
        simp only [lrun, hc, hc', ite_false]
  intro n f hf
  apply key
  intro _ p hp
  have := (Bool.and_eq_true_iff.mp hinv).1
  simp only [hf, List.isEmpty_iff] at this hp
  rw [this] at hp; simp at hp

end SirZF
