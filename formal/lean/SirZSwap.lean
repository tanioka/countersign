import SirZCert
open SirZT SirZF

/-!
# M5 第一段: 隣り合う独立な命令の入れ替え

`DESIGN_OPT_PROOF.md` の M5。並べ替え(sched)の意味保存を、記号実行の一致(窓ごとの検査)ではなく、
命令の読む場所・書く場所(足跡)による一般の定理として述べる。
- 場所 `Loc`: レジスタ・枠(`m` の添字。`WORLD` を含む)・旗 N Z C V。
- `FI.rdL`・`FI.wrL`: 命令が読む・書く場所(足跡)。
- `fstep_reads`・`fstep_frame`: 読む場所が同じ 2 状態なら書く場所の結果が同じ。書かない場所は変わらない。
- `fstep_swap`: 足跡が衝突しない(`i` の書き先は `j` の読み先にも書き先にも無く、`j` の書き先は `i` の読み先に無い)分岐なしの 2 命令は入れ替えられる。
-/
namespace SirZF

inductive Loc | reg (k : Nat) | mem (k : Nat) | fN | fZ | fC | fV | fI
  deriving DecidableEq

def FSt.get (s : FSt) : Loc → W
  | .reg k => s.r k
  | .mem k => s.m k
  | .fN => if s.n then 1 else 0
  | .fZ => if s.z then 1 else 0
  | .fC => if s.c then 1 else 0
  | .fV => if s.v then 1 else 0
  | .fI => if s.iovf then 1 else 0

def allFlags : List Loc := [.fN, .fZ, .fC, .fV]

def FCond.rdL : FCond → List Loc
  | .eq | .ne => [.fZ]
  | .cs | .cc => [.fC]
  | .mi | .pl => [.fN]
  | .vs | .vc => [.fV]
  | .hi | .ls => [.fC, .fZ]
  | .ge | .lt => [.fN, .fV]
  | .gt | .le => [.fZ, .fN, .fV]

/-- 命令の読む場所 -/
def FI.rdL : FI → List Loc
  | .movz _ => []
  | .mov _ s => [.reg s]
  | .cmpR a y => [.reg a, .reg y]
  | .cmpI a _ => [.reg a]
  | .cmpAsr a y _ => [.reg a, .reg y]
  | .adds _ a y => [.reg a, .reg y]
  | .subs _ a y => [.reg a, .reg y]
  | .addsI _ a _ => [.reg a]
  | .subsI _ a _ => [.reg a]
  | .add _ a y => [.reg a, .reg y]
  | .sub _ a y => [.reg a, .reg y]
  | .addI _ a _ => [.reg a]
  | .subI _ a _ => [.reg a]
  | .mul _ a y => [.reg a, .reg y]
  | .smulh _ a y => [.reg a, .reg y]
  | .sdiv _ a y => [.reg a, .reg y]
  | .msub _ a y c => [.reg a, .reg y, .reg c]
  | .csel _ a y c => [.reg a, .reg y] ++ c.rdL
  | .bc c _ => c.rdL
  | .b _ => []
  | .movi _ _ => []
  | .str a _ => [.reg a]
  | .ldr _ k => [.mem k]
  | .neg _ a => [.reg a]
  | .pld _ p _ => [.mem WORLD, .reg p]
  | .pst v p _ => [.mem WORLD, .reg p, .reg v]
  | .shi _ a _ _ => [.reg a]
  | .asri _ a _ => [.reg a]
  | .pldx _ p q _ _ => [.mem WORLD, .reg p, .reg q]
  | .ccmp0 a c => .reg a :: c.rdL
  | .bvsC => [.fV]
  | .adrpI => []
  | .strF => [.reg 13]
  | .minG => []
  | .call _ => [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7, .mem WORLD]

/-- 命令の書く場所(`call` は x0〜x18・旗・世界) -/
def FI.wrL : FI → List Loc
  | .movz d => [.reg d]
  | .mov d _ => [.reg d]
  | .cmpR .. => allFlags
  | .cmpI .. => allFlags
  | .cmpAsr .. => allFlags
  | .adds d .. => .reg d :: allFlags
  | .subs d .. => .reg d :: allFlags
  | .addsI d .. => .reg d :: allFlags
  | .subsI d .. => .reg d :: allFlags
  | .add d .. => [.reg d]
  | .sub d .. => [.reg d]
  | .addI d .. => [.reg d]
  | .subI d .. => [.reg d]
  | .mul d .. => [.reg d]
  | .smulh d .. => [.reg d]
  | .sdiv d .. => [.reg d]
  | .msub d .. => [.reg d]
  | .csel d .. => [.reg d]
  | .bc .. => []
  | .b _ => []
  | .movi d _ => [.reg d]
  | .str _ k => [.mem k]
  | .ldr d _ => [.reg d]
  | .neg d _ => [.reg d]
  | .pld d .. => [.reg d]
  | .pst .. => [.mem WORLD]
  | .shi d .. => [.reg d]
  | .asri d .. => [.reg d]
  | .pldx d .. => [.reg d]
  | .ccmp0 .. => allFlags
  | .bvsC => [.reg 0, .reg 12, .reg 13, .fI]
  | .adrpI => [.reg 12]
  | .strF => [.fI]
  | .minG => [.reg 12, .reg 13]
  | .call _ => (List.range 19).map Loc.reg ++ .mem WORLD :: allFlags


theorem bflag (a b : Bool) (h : (if a = true then (1 : W) else 0) = (if b = true then (1 : W) else 0)) : a = b := by
  cases a <;> cases b <;> simp_all <;> (revert h; decide)

theorem holds_congr (c : FCond) (s t : FSt) (h : ∀ l ∈ c.rdL, s.get l = t.get l) : c.holds s = c.holds t := by
  have hN : c.rdL.contains .fN = true → s.n = t.n := fun hc => bflag _ _ (h .fN (List.contains_iff_mem.mp hc))
  have hZ : c.rdL.contains .fZ = true → s.z = t.z := fun hc => bflag _ _ (h .fZ (List.contains_iff_mem.mp hc))
  have hC : c.rdL.contains .fC = true → s.c = t.c := fun hc => bflag _ _ (h .fC (List.contains_iff_mem.mp hc))
  have hV : c.rdL.contains .fV = true → s.v = t.v := fun hc => bflag _ _ (h .fV (List.contains_iff_mem.mp hc))
  cases c <;> simp [FCond.rdL, FCond.holds] at hN hZ hC hV ⊢ <;> simp_all

theorem fstep_pc (i : FI) (hnb : i.nb = true) (s : FSt) : (fstep i s).pc = s.pc + 1 := by
  cases i <;> simp_all [fstep, FI.nb, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (split <;> rfl)

theorem fstep_frame (i : FI) (hnb : i.nb = true) (s : FSt) : ∀ l, l ∉ i.wrL → (fstep i s).get l = s.get l := by
  intro l hl
  cases i <;> try (simp [FI.nb] at hnb; done)
  case ccmp0 a c =>
    cases l <;> simp [FI.wrL, allFlags] at hl <;> simp only [fstep, FSt.get] <;> (split <;> rfl)
  all_goals (cases l <;> simp_all [fstep, FSt.get, FSt.set, FSt.flagsSub, FSt.flagsAdd, FI.wrL, allFlags] <;> (try rfl) <;> (try (intro hh; omega)))

theorem callmix_tbl (id : Nat) (s t : FSt)
    (h : s.r 0 = t.r 0 ∧ s.r 1 = t.r 1 ∧ s.r 2 = t.r 2 ∧ s.r 3 = t.r 3 ∧ s.r 4 = t.r 4 ∧ s.r 5 = t.r 5 ∧ s.r 6 = t.r 6 ∧ s.r 7 = t.r 7 ∧ s.m WORLD = t.m WORLD)
    (htb : ∀ k, ORC ≤ k → s.m k = t.m k) : callmix id s = callmix id t := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hw⟩ := h
  simp only [callmix, h0, h1, h2, h3, h4, h5, h6, h7, hw]
  exact htb _ (by unfold ORC; omega)

/-- `nb` の命令は神託の表(`ORC` 以上の番地)を書き換えない -/
theorem fstep_tbl (i : FI) (hnb : i.nb = true) (s : FSt) : ∀ k, ORC ≤ k → (fstep i s).m k = s.m k := by
  intro k hk
  have hw : k ≠ WORLD := by unfold WORLD; unfold ORC at hk; omega
  cases i <;> simp [FI.nb] at hnb <;> simp [fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, hw] <;> (try omega)
  all_goals (split <;> rfl)

theorem fstep_reads (i : FI) (hnb : i.nb = true) (s t : FSt) (htb : ∀ k, ORC ≤ k → s.m k = t.m k) (h : ∀ l ∈ i.rdL, s.get l = t.get l) :
    ∀ l ∈ i.wrL, (fstep i s).get l = (fstep i t).get l := by
  intro l hl
  cases i <;> try (simp [FI.nb] at hnb; done)
  case ccmp0 a c =>
    have hc : c.holds s = c.holds t := holds_congr c s t (fun l hl => h l (List.mem_cons_of_mem _ hl))
    have ha : s.r a = t.r a := h (.reg a) (List.mem_cons_self ..)
    simp only [fstep, hc]
    split <;> cases l <;> simp_all [FSt.get, FSt.flagsSub, FI.wrL, allFlags]
  case minG =>
    cases l <;> simp [FI.wrL] at hl
    rcases hl with rfl | rfl <;> simp [fstep, FSt.get, FSt.set]
  all_goals (cases l <;> simp_all [fstep, FSt.get, FSt.set, FSt.flagsSub, FSt.flagsAdd, FI.wrL, FI.rdL, allFlags] <;> (try rfl) <;> (try (rw [holds_congr _ s t h.2.2])) <;> (try (have hc : ∀ id, callmix id s = callmix id t := fun id => callmix_tbl id s t h htb; simp [hc])))


theorem FSt.ext_get (s t : FSt) (hpc : s.pc = t.pc) (h : ∀ l, s.get l = t.get l) : s = t := by
  have hr : s.r = t.r := funext fun k => h (.reg k)
  have hm : s.m = t.m := funext fun k => h (.mem k)
  have hn := bflag _ _ (h .fN)
  have hz := bflag _ _ (h .fZ)
  have hc := bflag _ _ (h .fC)
  have hv := bflag _ _ (h .fV)
  have hi := bflag _ _ (h .fI)
  cases s; cases t; simp_all

/-- 2 命令の足跡が衝突しない: `i` の書き先は `j` の読み先にも書き先にも無く、`j` の書き先は `i` の読み先に無い -/
def Indep (i j : FI) : Bool :=
  i.wrL.all (fun l => !(j.rdL.contains l) && !(j.wrL.contains l)) && j.wrL.all (fun l => !(i.rdL.contains l))

theorem fstep_swap (i j : FI) (hi : i.nb = true) (hj : j.nb = true) (h : Indep i j = true) (s : FSt) :
    fstep j (fstep i s) = fstep i (fstep j s) := by
  unfold Indep at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have a1 : ∀ l ∈ i.wrL, l ∉ j.rdL ∧ l ∉ j.wrL := fun l hl => by
    have := List.all_eq_true.mp h1 l hl
    simpa using this
  have a2 : ∀ l ∈ j.wrL, l ∉ i.rdL := fun l hl => by
    have := List.all_eq_true.mp h2 l hl
    simpa using this
  apply FSt.ext_get
  · rw [fstep_pc _ hj, fstep_pc _ hi, fstep_pc _ hi, fstep_pc _ hj]
  · intro l
    by_cases hli : l ∈ i.wrL
    · obtain ⟨hr, hw⟩ := a1 l hli
      rw [fstep_frame j hj _ l hw]
      exact (fstep_reads i hi (fstep j s) s (fun k hk => fstep_tbl j hj s k hk) (fun l' hl' => fstep_frame j hj s l' (fun hh => a2 l' hh hl')) l hli).symm
    · by_cases hlj : l ∈ j.wrL
      · rw [fstep_frame i hi _ l hli]
        exact fstep_reads j hj (fstep i s) s (fun k hk => fstep_tbl i hi s k hk) (fun l' hl' => fstep_frame i hi s l' (fun hh => (a1 l' hh).1 hl')) l hlj
      · rw [fstep_frame j hj _ l hlj, fstep_frame i hi _ l hli, fstep_frame i hi _ l hli, fstep_frame j hj _ l hlj]


/-! ## 並べ替えの検査 `schedOK`

窓 `W` を `W'` に並べ替える手順 `ps`(隣り合う 2 命令を入れ替える位置の並び)を検査する。入れ替えのたびに足跡の衝突が無いこと(`Indep`)を確かめる。
通れば `fexec W f = fexec W' f`(全ての入力で等しい)。あとは既存の窓の証明書 `certB`(a がこのあと読まれない)と `window_sound` に渡す。 -/

deriving instance DecidableEq for FI

def swapAt : List FI → Nat → Option (List FI)
  | a :: b :: r, 0 => if Indep a b then some (b :: a :: r) else none
  | a :: r, n + 1 => (swapAt r n).map (a :: ·)
  | _, _ => none

def applySwaps (W : List FI) : List Nat → Option (List FI)
  | [] => some W
  | p :: ps => match swapAt W p with
    | none => none
    | some W1 => applySwaps W1 ps

theorem swapAt_sound (W W' : List FI) (p : Nat) (h : swapAt W p = some W') (hnb : ∀ i ∈ W, i.nb = true) :
    W'.Perm W ∧ ∀ f, fexec W' f = fexec W f := by
  induction W generalizing p W' with
  | nil => cases p <;> simp [swapAt] at h
  | cons a r ih =>
    cases p with
    | zero =>
      cases r with
      | nil => simp [swapAt] at h
      | cons b r' =>
        simp only [swapAt] at h
        split at h
        · rename_i hi
          injection h with h; subst h
          refine ⟨List.Perm.swap _ _ _, fun f => ?_⟩
          simp only [fexec]
          rw [fstep_swap a b (hnb a (by simp)) (hnb b (by simp)) hi f]
        · simp at h
    | succ n =>
      simp only [swapAt] at h
      cases hs : swapAt r n with
      | none => simp [hs] at h
      | some r2 =>
        simp [hs] at h; subst h
        obtain ⟨hp, he⟩ := ih r2 n hs (fun i hi => hnb i (List.mem_cons_of_mem _ hi))
        exact ⟨List.Perm.cons _ hp, fun f => by simp only [fexec]; exact he _⟩

theorem applySwaps_sound (ps : List Nat) : ∀ (W W' : List FI), applySwaps W ps = some W' → (∀ i ∈ W, i.nb = true) →
    W'.Perm W ∧ ∀ f, fexec W' f = fexec W f := by
  induction ps with
  | nil => intro W W' h _; simp [applySwaps] at h; subst h; exact ⟨List.Perm.refl _, fun _ => rfl⟩
  | cons p ps ih =>
    intro W W' h hnb
    simp only [applySwaps] at h
    cases hs : swapAt W p with
    | none => simp [hs] at h
    | some W1 =>
      simp [hs] at h
      obtain ⟨hp1, he1⟩ := swapAt_sound W W1 p hs hnb
      obtain ⟨hp2, he2⟩ := ih W1 W' h (fun i hi => hnb i (hp1.subset hi))
      exact ⟨hp2.trans hp1, fun f => (he2 f).trans (he1 f)⟩

def schedOK (pre post : List Item) (W W' : List FI) (ps : List Nat) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool) : Bool :=
  wfB pre && wfB post && W.all FI.nb && W'.all FI.nb && decide (0 < W.length) &&
    decide (applySwaps W ps = some W') && W.all (fun i => !i.rd a) && !Tb.getD pre.length false && certB pre post W a Lb Tb

theorem sched_hwin (W W' : List FI) (ps : List Nat) (a : Nat) (hW : ∀ i ∈ W, i.nb = true)
    (hs : applySwaps W ps = some W') (hr : ∀ i ∈ W, i.rd a = false) :
    ∀ f g, DEqEx a f g → DEqEx a (fexec W f) (fexec W' g) := by
  obtain ⟨hp, he⟩ := applySwaps_sound ps W W' hs hW
  intro f g h
  rw [← he f]
  exact fexec_deqex a W' (fun i hi => hr i (hp.subset hi)) f g h

theorem sched_valid (pre post : List Item) (W W' : List FI) (ps : List Nat) (a : Nat) (Lb : Nat → Bool) (Tb : List Bool)
    (h : schedOK pre post W W' ps a Lb Tb = true) :
    ∀ n f, f.pc = 0 → (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc →
      ∃ n', (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f).pc ∧
        ObsEq (fun x => Lb x = true) (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f) := by
  simp only [schedOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpre, hpost⟩, hW⟩, hW'⟩, hm⟩, hsw⟩, hrd⟩, hS0⟩, hcert⟩ := h
  have hpre' : ∀ it ∈ pre, it.wf = true := fun it hit => List.all_eq_true.mp hpre it hit
  have hpost' : ∀ it ∈ post, it.wf = true := fun it hit => List.all_eq_true.mp hpost it hit
  have hW1 : ∀ i ∈ W, i.nb = true := fun i hi => hW i hi
  have hW1' : ∀ i ∈ W', i.nb = true := fun i hi => hW' i hi
  have hc := certB_sound pre post W a Lb Tb hcert
  intro n f hf hend
  have hR : WRel pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) f f := by
    refine ⟨?_, Or.inl (by omega), Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [hf, phi_pre _ _ _ _ (by omega)]
  exact window_sound pre post W W' a (fun x => Lb x = true) (fun k => k < (pre ++ (W.map Item.ins ++ post)).length ∧ Tb.getD k false = false) (fun _ => True) (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial) hpre' hpost' hW1 hW1' hm
    (fun f g _ => sched_hwin W W' ps a hW1 hsw hrd f g) hc (⟨by simp only [List.length_append, List.length_map]; omega, by simpa using hS0⟩) n f f trivial hR hend

end SirZF
