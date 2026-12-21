import SirZBr
open SirZT SirZF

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
  f.r = g.r ∧ (∀ j, j ≠ k → f.m j = g.m j) ∧ f.n = g.n ∧ f.z = g.z ∧ f.c = g.c ∧ f.v = g.v ∧ f.iovf = g.iovf

def FI.rdSlot (k : Nat) : FI → Bool
  | .ldr _ k' => k' == k
  | _ => false

def Item.rdSlot (k : Nat) : Item → Bool
  | .ins i => i.rdSlot k
  | _ => false

theorem step_deqM (i : FI) (k : Nat) (hk : k ≠ WORLD) (hko : k < ORC) (hr : i.rdSlot k = false) (f g : FSt) (h : DEqM k f g) :
    DEqM k (fstep i f) (fstep i g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hW : f.m WORLD = g.m WORLD := h2 WORLD (Ne.symm hk)
  have hc : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  have hcm : ∀ id, callmix id f = callmix id g := by
    intro id; simp only [callmix, h1, hW]
    exact h2 _ (by unfold ORC at hko ⊢; omega)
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

theorem str_pc (a k : Nat) (hko : k < ORC) (f : FSt) : (fstep (FI.str a k) f).pc = f.pc + 1 := fstep_pc_nb (FI.str a k) f (by simp [FI.nb, hko])

/-! ## 道ごとのスロットの生死(証明書つき)

`S` は「スロット k がこの先で読まれない」旧プログラムの位置の集合。`S q` の命令は k を読まず、k を書く(`str _ k`)か、
行き先がすべて `S`(かプログラムの外)にある。 -/

def SCert (pre post : List Item) (a k : Nat) (S : Nat → Prop) : Prop :=
  ∀ q, S q → ∃ it, (OD pre post a k)[q]? = some it ∧ it.rdSlot k = false ∧
    ((∃ a', it = Item.ins (FI.str a' k)) ∨ ∀ q', it.Succ (OD pre post a k) q q' → S q' ∨ (OD pre post a k).length ≤ q')

def SX (pre post : List Item) (a k : Nat) (S : Nat → Prop) (q : Nat) : Prop := S q ∨ (OD pre post a k).length ≤ q

def RS (k p : Nat) (T : Nat → Prop) (f g : FSt) : Prop :=
  g.pc = psiB p f.pc ∧ (DEq f g ∨ (DEqM k f g ∧ T f.pc))

theorem deq_deqM (k : Nat) (f g : FSt) (h : DEq f g) : DEqM k f g :=
  ⟨h.1, fun j _ => by rw [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem ov_deqM (k : Nat) (f g : FSt) (h : DEqM k f g) : DEqM k f.ov g.ov := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by simp [FSt.ov, FSt.set, h1], h2, h3, h4, h5, h6, rfl⟩

theorem str_deq (a' k : Nat) (f g : FSt) (h : DEqM k f g) : DEq (fstep (FI.str a' k) f) (fstep (FI.str a' k) g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, ?_, h3, h4, h5, h6, h7⟩
  show (fun i => if i = k then f.r a' else f.m i) = fun i => if i = k then g.r a' else g.m i
  funext i; split
  · rw [h1]
  · exact h2 i (by assumption)

theorem rs_step (pre post : List Item) (a k : Nat) (S : Nat → Prop) (hk : k ≠ WORLD) (hko : k < ORC)
    (hwf : ∀ it ∈ pre ++ post, it.wf = true) (hc : SCert pre post a k S) (f g : FSt)
    (hR : RS k pre.length (SX pre post a k S) f g) (hlt : f.pc < (OD pre post a k).length) (hne : f.pc ≠ pre.length) :
    RS k pre.length (SX pre post a k S) (lstep (OD pre post a k) f) (lstep (ND pre post) g) := by
  obtain ⟨it, hO, hN, hmem⟩ := rm_item pre post a k hwf f g pre.length rfl hR.1 hlt hne
  have hw := hwf it hmem
  have hg := hR.1
  have hnx : psiB pre.length (f.pc + 1) = g.pc + 1 := by
    rw [hg]; unfold psiB; split <;> split <;> omega
  have hrel := hR.2
  have hM : DEqM k f g := by
    rcases hrel with h | h
    · exact deq_deqM k f g h
    · exact h.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
  have hMM : DEqM k f g := ⟨h1, h2, h3, h4, h5, h6⟩
  have hcf : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  have hcert : SX pre post a k S f.pc → it.rdSlot k = false ∧ ((∃ a', it = Item.ins (FI.str a' k)) ∨
      ∀ q', it.Succ (OD pre post a k) f.pc q' → SX pre post a k S q') := by
    intro hS
    rcases hS with hS | hS
    · obtain ⟨it2, h2', h3', h4'⟩ := hc f.pc hS
      rw [hO] at h2'; cases h2'
      exact ⟨h3', h4'⟩
    · exact absurd hlt (by omega)
  -- 結果の組み立て
  have mk : ∀ f2 g2 : FSt, g2.pc = psiB pre.length f2.pc → (DEq f g → DEq f2 g2) →
      (SX pre post a k S f.pc → DEq f2 g2 ∨ (DEqM k f2 g2 ∧ SX pre post a k S f2.pc)) →
      RS k pre.length (SX pre post a k S) f2 g2 := by
    intro f2 g2 hp hL hRr
    refine ⟨hp, ?_⟩
    rcases hrel with h | h
    · exact Or.inl (hL h)
    · exact hRr h.2
  cases it with
  | ins i =>
    have hnb : i.nb = true := hw
    simp only [lstep, hO, hN]
    have hpc1 := fstep_pc_nb i f hnb
    refine mk _ _ ?_ (fun h => step_deq i f g h) ?_
    · rw [hpc1, fstep_pc_nb i g hnb]; exact hnx.symm
    · intro hS
      obtain ⟨hrd, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · injection e with e; subst e; exact Or.inl (str_deq a' k f g hMM)
      · exact Or.inr ⟨step_deqM i k hk hko (by simpa [Item.rdSlot] using hrd) f g hMM, by rw [hpc1]; exact hx _ rfl⟩
  | lab m =>
    simp only [lstep, hO, hN]
    refine mk _ _ hnx.symm (fun h => h) ?_
    intro hS
    obtain ⟨_, hx⟩ := hcert hS
    rcases hx with ⟨a', e⟩ | hx
    · cases e
    · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ rfl⟩
  | bcL c m =>
    simp only [lstep, hO, hN, ← hcf c]
    by_cases hh : c.holds f = true
    · simp only [hh, ite_true]
      refine mk _ _ (lidx_del pre post a k m).symm (fun h => h) ?_
      intro hS
      obtain ⟨_, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · cases e
      · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ (Or.inl rfl)⟩
    · simp only [hh]
      refine mk _ _ hnx.symm (fun h => h) ?_
      intro hS
      obtain ⟨_, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · cases e
      · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ (Or.inr rfl)⟩
  | bL m =>
    simp only [lstep, hO, hN]
    refine mk _ _ (lidx_del pre post a k m).symm (fun h => h) ?_
    intro hS
    obtain ⟨_, hx⟩ := hcert hS
    rcases hx with ⟨a', e⟩ | hx
    · cases e
    · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ rfl⟩
  | tbzL nz r b m =>
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : (f.r r).getLsbD b = nz
    · simp only [hh, ite_true]
      refine mk _ _ (lidx_del pre post a k m).symm (fun h => h) ?_
      intro hS
      obtain ⟨_, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · cases e
      · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ (Or.inl rfl)⟩
    · simp only [hh]
      refine mk _ _ hnx.symm (fun h => h) ?_
      intro hS
      obtain ⟨_, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · cases e
      · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ (Or.inr rfl)⟩
  | cbzL nz r m =>
    have e : f.r r = g.r r := by rw [h1]
    simp only [lstep, hO, hN, ← e]
    by_cases hh : decide (f.r r = 0) = !nz
    · simp only [hh, ite_true]
      refine mk _ _ (lidx_del pre post a k m).symm (fun h => h) ?_
      intro hS
      obtain ⟨_, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · cases e
      · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ (Or.inl rfl)⟩
    · simp only [hh]
      refine mk _ _ hnx.symm (fun h => h) ?_
      intro hS
      obtain ⟨_, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · cases e
      · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ (Or.inr rfl)⟩
  | ovL m =>
    have hv : f.v = g.v := by have := hcf .vs; simpa [FCond.holds] using this
    simp only [lstep, hO, hN]
    by_cases hh : f.v = true
    · rw [if_pos hh, if_pos (hv ▸ hh)]
      refine mk _ _ (lidx_del pre post a k m).symm (fun h => ov_deq f g h) ?_
      intro hS
      obtain ⟨_, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · cases e
      · exact Or.inr ⟨ov_deqM k f g hMM, hx _ (Or.inl rfl)⟩
    · rw [if_neg hh, if_neg (hv ▸ hh)]
      refine mk _ _ hnx.symm (fun h => h) ?_
      intro hS
      obtain ⟨_, hx⟩ := hcert hS
      rcases hx with ⟨a', e⟩ | hx
      · cases e
      · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6⟩, hx _ (Or.inr rfl)⟩

theorem rs_deqM (k p : Nat) (T : Nat → Prop) (f g : FSt) (h : RS k p T f g) : DEqM k f g := by
  rcases h.2 with h | h
  · exact deq_deqM k f g h
  · exact h.1

theorem rs_stutter (pre post : List Item) (a k : Nat) (S : Nat → Prop) (hS1 : SX pre post a k S (pre.length + 1)) (f g : FSt)
    (hR : RS k pre.length (SX pre post a k S) f g) (hp : f.pc = pre.length) :
    lstep (OD pre post a k) f = fstep (FI.str a k) f ∧ RS k pre.length (SX pre post a k S) (fstep (FI.str a k) f) g := by
  have e : lstep (OD pre post a k) f = fstep (FI.str a k) f := by
    unfold lstep; rw [hp, od_get_p]
  refine ⟨e, ?_, ?_⟩
  · have hg := hR.1
    show g.pc = psiB pre.length (f.pc + 1)
    rw [hg, hp]; unfold psiB; simp
  · refine Or.inr ⟨?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rs_deqM _ _ _ _ _ hR
      refine ⟨h1, ?_, h3, h4, h5, h6⟩
      intro j hj
      show (if j = k then f.r a else f.m j) = g.m j
      rw [if_neg hj]; exact h2 j hj
    · show SX pre post a k S (f.pc + 1)
      rw [hp]; exact hS1

theorem ds2_fwd_aux (pre post : List Item) (a k : Nat) (hk : k ≠ WORLD) (hko : k < ORC) (hwf : ∀ it ∈ pre ++ post, it.wf = true)
    (S : Nat → Prop) (hc : SCert pre post a k S) (hS1 : SX pre post a k S (pre.length + 1)) :
    ∀ n f g, RS k pre.length (SX pre post a k S) f g → (OD pre post a k).length ≤ (lrun (OD pre post a k) n f).pc →
      ∃ n', (ND pre post).length ≤ (lrun (ND pre post) n' g).pc ∧
        DEqM k (lrun (OD pre post a k) n f) (lrun (ND pre post) n' g) := by
  have hlen := od_len pre post a k
  intro n
  induction n with
  | zero =>
    intro f g hR hend
    simp only [lrun] at hend
    refine ⟨0, ?_, rs_deqM _ _ _ _ _ hR⟩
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
      · obtain ⟨e, hR2⟩ := rs_stutter pre post a k S hS1 f g hR hp
        rw [e] at hend ⊢
        exact ih _ g hR2 hend
      · have hR2 := rs_step pre post a k S hk hko hwf hc f g hR hlt hp
        have hg : g.pc < (ND pre post).length := by
          have := hR.1; unfold psiB at this; split at this <;> simp [OD, ND] at hlt ⊢ <;> omega
        obtain ⟨n', h1, h2⟩ := ih _ _ hR2 hend
        refine ⟨n' + 1, ?_, ?_⟩
        · simp only [lrun, hg, ite_true]; exact h1
        · simp only [lrun, hg, ite_true]; exact h2
    · have e1 := lrun_stop (OD pre post a k) f (by omega) (n + 1)
      rw [e1] at hend ⊢
      refine ⟨0, ?_, rs_deqM _ _ _ _ _ hR⟩
      simp only [lrun]
      rw [hR.1]; unfold psiB; split <;> omega

theorem rs_adv (pre post : List Item) (a k : Nat) (hk : k ≠ WORLD) (hko : k < ORC) (hwf : ∀ it ∈ pre ++ post, it.wf = true)
    (S : Nat → Prop) (hc : SCert pre post a k S) (hS1 : SX pre post a k S (pre.length + 1)) (f g : FSt) (hR : RS k pre.length (SX pre post a k S) f g)
    (hg : g.pc < (ND pre post).length) :
    ∃ n0 f2, (n0 = 1 ∨ n0 = 2) ∧ (∀ n, lrun (OD pre post a k) (n + n0) f = lrun (OD pre post a k) n f2) ∧
      RS k pre.length (SX pre post a k S) f2 (lstep (ND pre post) g) := by
  have hlen := od_len pre post a k
  have hf : f.pc < (OD pre post a k).length := by
    have := hR.1; unfold psiB at this; split at this <;> omega
  by_cases hp : f.pc = pre.length
  · obtain ⟨e, hR2⟩ := rs_stutter pre post a k S hS1 f g hR hp
    have hpc := str_pc a k hko f
    have hgp : g.pc = pre.length := by rw [hR.1, hp]; unfold psiB; simp
    have hf1 : (fstep (FI.str a k) f).pc < (OD pre post a k).length := by
      rw [hpc, hp]; simp [OD, ND] at hg ⊢; omega
    have hne : (fstep (FI.str a k) f).pc ≠ pre.length := by rw [hpc]; omega
    refine ⟨2, _, Or.inr rfl, ?_, rs_step pre post a k S hk hko hwf hc _ g hR2 hf1 hne⟩
    intro n
    show lrun _ ((n + 1) + 1) f = _
    simp only [lrun, hf, ite_true, e]
    simp only [lrun, hf1, ite_true]
  · refine ⟨1, _, Or.inl rfl, ?_, rs_step pre post a k S hk hko hwf hc f g hR hf hp⟩
    intro n
    simp only [lrun, hf, ite_true]

theorem ds2_rev_aux (pre post : List Item) (a k : Nat) (hpost : 0 < post.length) (hk : k ≠ WORLD) (hko : k < ORC) (hwf : ∀ it ∈ pre ++ post, it.wf = true)
    (S : Nat → Prop) (hc : SCert pre post a k S) (hS1 : SX pre post a k S (pre.length + 1)) :
    ∀ n' f g, RS k pre.length (SX pre post a k S) f g → (ND pre post).length ≤ (lrun (ND pre post) n' g).pc →
      ∃ n, (OD pre post a k).length ≤ (lrun (OD pre post a k) n f).pc ∧
        DEqM k (lrun (OD pre post a k) n f) (lrun (ND pre post) n' g) := by
  have hlen := od_len pre post a k
  intro n'
  induction n' with
  | zero =>
    intro f g hR hend
    simp only [lrun] at hend
    refine ⟨0, ?_, rs_deqM _ _ _ _ _ hR⟩
    simp only [lrun]
    have h := hR.1; unfold psiB at h; split at h <;> simp [ND, OD] at hend hlen ⊢ <;> omega
  | succ n' ih =>
    intro f g hR hend
    by_cases hg : g.pc < (ND pre post).length
    · have e1 : lrun (ND pre post) (n' + 1) g = lrun (ND pre post) n' (lstep (ND pre post) g) := by
        simp [lrun, hg]
      rw [e1] at hend ⊢
      obtain ⟨n0, f2, _, hk2, hR2⟩ := rs_adv pre post a k hk hko hwf S hc hS1 f g hR hg
      obtain ⟨n, h1, h2⟩ := ih f2 _ hR2 hend
      refine ⟨n + n0, ?_, ?_⟩
      · rw [hk2]; exact h1
      · rw [hk2]; exact h2
    · have e1 := lrun_stop (ND pre post) g (by omega) (n' + 1)
      rw [e1] at hend ⊢
      refine ⟨0, ?_, rs_deqM _ _ _ _ _ hR⟩
      simp only [lrun]
      have h := hR.1; unfold psiB at h; split at h <;> simp [ND, OD] at hg hlen ⊢ <;> omega


def slotNext (P : List Item) : Item → Nat → List Nat
  | .ins _, q => [q + 1]
  | .lab _, q => [q + 1]
  | .bcL _ l, q => [lidx P l, q + 1]
  | .bL l, _ => [lidx P l]
  | .tbzL _ _ _ l, q => [lidx P l, q + 1]
  | .cbzL _ _ l, q => [lidx P l, q + 1]
  | .ovL l, q => [lidx P l, q + 1]

theorem succ_mem (P : List Item) (it : Item) (q q' : Nat) (h : it.Succ P q q') : q' ∈ slotNext P it q := by
  cases it <;> simp_all [Item.Succ, slotNext]

def isStrK (k : Nat) : Item → Bool
  | .ins (.str _ k') => k' == k
  | _ => false

/-- 検査器: `Tb q = false` の位置の集合が証明書 `S`(`Tb` に無い位置は「証明できない」) -/
def dsCertOK (pre post : List Item) (a k : Nat) (Tb : List Bool) : Bool :=
  let P := OD pre post a k
  decide (k ≠ WORLD) && decide (k < ORC) && decide (0 < post.length) && (pre ++ post).all (fun x => x.wf) &&
  !(Tb.getD (pre.length + 1) true) &&
  allIdx2 (fun q it Tq Tn =>
    Tq || (!it.rdSlot k &&
      (isStrK k it || (slotNext P it q).all (fun q' =>
        decide (P.length ≤ q') || !(if q' == q + 1 then Tn else Tb.getD q' true))))) true 0 P Tb

theorem dsCertOK_valid (pre post : List Item) (a k : Nat) (Tb : List Bool) (h : dsCertOK pre post a k Tb = true) :
    (∀ n f, f.pc = 0 → (OD pre post a k).length ≤ (lrun (OD pre post a k) n f).pc →
      ∃ n', (ND pre post).length ≤ (lrun (ND pre post) n' f).pc ∧
        DEqM k (lrun (OD pre post a k) n f) (lrun (ND pre post) n' f)) ∧
    (∀ n' f, f.pc = 0 → (ND pre post).length ≤ (lrun (ND pre post) n' f).pc →
      ∃ n, (OD pre post a k).length ≤ (lrun (OD pre post a k) n f).pc ∧
        DEqM k (lrun (OD pre post a k) n f) (lrun (ND pre post) n' f)) := by
  unfold dsCertOK at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hko⟩, hpost⟩, hwf'⟩, hS1'⟩, hall⟩ := h
  have hwf : ∀ it ∈ pre ++ post, it.wf = true := List.all_eq_true.mp hwf'
  let S : Nat → Prop := fun q => q < (OD pre post a k).length ∧ Tb.getD q true = false
  have hlenO := od_len pre post a k
  have hS1 : SX pre post a k S (pre.length + 1) := by
    refine Or.inl ⟨?_, hS1'⟩
    simp [OD]; omega
  have hc : SCert pre post a k S := by
    intro q ⟨hq, hTb⟩
    obtain ⟨it, hit⟩ : ∃ it, (OD pre post a k)[q]? = some it := ⟨_, List.getElem?_eq_getElem hq⟩
    have h1 := allIdx2_get _ _ _ _ 0 hall q it hit
    simp only [Nat.zero_add, ite_getD] at h1
    rw [hTb] at h1
    simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hrd, hx⟩ := h1
    refine ⟨it, hit, hrd, ?_⟩
    rcases hx with hx | hx
    · left
      cases it with
      | ins i => cases i <;> simp [isStrK] at hx ⊢; subst hx; rfl
      | _ => simp [isStrK] at hx
    · right
      intro q' hq'
      have := hx q' (succ_mem _ it q q' hq')
      rcases this with h | h
      · exact Or.inr h
      · by_cases hl : q' < (OD pre post a k).length
        · exact Or.inl ⟨hl, h⟩
        · exact Or.inr (by omega)
  have hR : ∀ f : FSt, f.pc = 0 → RS k pre.length (SX pre post a k S) f f := by
    intro f h; refine ⟨?_, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩; rw [h]; unfold psiB; simp
  exact ⟨fun n f h => ds2_fwd_aux pre post a k hk hko hwf S hc hS1 n f f (hR f h),
         fun n' f h => ds2_rev_aux pre post a k hpost hk hko hwf S hc hS1 n' f f (hR f h)⟩

end SirZF
