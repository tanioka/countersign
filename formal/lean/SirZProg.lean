import SirZLive
open SirZT SirZF

/-!
# ラベル付きのプログラムと、窓の置き換え(M3 の続き)

実際の asm は分岐をラベルで書く。ラベルを要素に持つ命令列 `Item` の上で実行を定め、
窓(分岐もラベルも含まない一続き)を置き換えても、分岐先の解決が壊れないことを示す。
-/
-- 大きな帰納型 `FI` の `_` つきの match で、等式定理が作れなくなるのを避ける
set_option backward.match.sparseCases false
namespace SirZF

inductive Item
  | ins (i : FI)            -- 分岐でない命令(`FI.bc`/`FI.b` は入れない)
  | lab (l : Nat)           -- ラベル(何もしない)
  | bcL (c : FCond) (l : Nat)
  | bL (l : Nat)
  | tbzL (nz : Bool) (r b l : Nat)   -- tbz(nz=false)/tbnz(nz=true): レジスタ r のビット b の判定だけ(旗は読まない)
  | cbzL (nz : Bool) (r l : Nat)   -- cbz(nz=false)/cbnz(nz=true): 分岐は r = 0 の判定だけ(旗は読まない)
  | ovL (l : Nat)   -- `b.vs` で冷たい道へ: 溢れたら x12・x13・`_sign_iovf`・x0(=`!_`)を書いて、ラベル l へ戻る

def Item.isLab (l : Nat) : Item → Bool
  | .lab l' => l' == l
  | _ => false

/-- ラベル `l` の位置(無ければ長さ = プログラムの外) -/
def lidx (P : List Item) (l : Nat) : Nat := P.findIdx (Item.isLab l)

/-- 溢れの冷たい道の効果(`FI.bvsC` の取られた側と同じ。`pc` は別に決める) -/
def FSt.ov (f : FSt) : FSt := { ((f.set 12 IOVF).set 13 (BitVec.ofInt 64 1)).set 0 NICHE with iovf := true }

def lstep (P : List Item) (f : FSt) : FSt :=
  match P[f.pc]? with
  | some (.ins i) => fstep i f
  | some (.lab _) => { f with pc := f.pc + 1 }
  | some (.bcL c l) => if c.holds f then { f with pc := lidx P l } else { f with pc := f.pc + 1 }
  | some (.bL l) => { f with pc := lidx P l }
  | some (.tbzL nz r b l) => if (f.r r).getLsbD b = nz then { f with pc := lidx P l } else { f with pc := f.pc + 1 }
  | some (.cbzL nz r l) => if decide (f.r r = 0) = !nz then { f with pc := lidx P l } else { f with pc := f.pc + 1 }
  | some (.ovL l) => if f.v then { f.ov with pc := lidx P l } else { f with pc := f.pc + 1 }
  | none => f

/-- 止まるまでの実行(pc がプログラムの外に出たら終わり) -/
inductive Halts (P : List Item) : FSt → FSt → Prop
  | stop (f) (h : P.length ≤ f.pc) : Halts P f f
  | step (f f2) (h : f.pc < P.length) : Halts P (lstep P f) f2 → Halts P f f2

theorem lidx_append_left (A B : List Item) (l : Nat) (h : ∃ x ∈ A, x.isLab l = true) : lidx (A ++ B) l = lidx A l := by
  unfold lidx
  rw [List.findIdx_append]
  have : A.findIdx (Item.isLab l) < A.length := by
    rw [List.findIdx_lt_length]; exact h
  simp [this]

theorem lidx_append_right (A B : List Item) (l : Nat) (h : ∀ x ∈ A, x.isLab l = false) : lidx (A ++ B) l = A.length + lidx B l := by
  unfold lidx
  rw [List.findIdx_append]
  have : ¬ A.findIdx (Item.isLab l) < A.length := by
    rw [List.findIdx_lt_length]; intro ⟨x, hx, e⟩; rw [h x hx] at e; exact absurd e (by simp)
  have e2 : A.findIdx (Item.isLab l) = A.length := by
    have := List.findIdx_le_length (p := Item.isLab l) (xs := A); omega
  simp [e2]; omega

def lrun (P : List Item) : Nat → FSt → FSt
  | 0, f => f
  | n + 1, f => if f.pc < P.length then lrun P n (lstep P f) else f

/-- 分岐でない命令(分岐の `bc`・`b` 以外) -/
def FI.nbr : FI → Bool
  | .bc _ _ => false
  | .b _ => false
  | .bvsC => false
  | _ => true

/-- 分岐でなく、かつ枠 `str` は神託の表(`ORC` 以上)に触れない -/
def FI.nb : FI → Bool
  | .bc _ _ => false
  | .b _ => false
  | .bvsC => false
  | .str _ k => decide (k < ORC)
  | _ => true

theorem nb_nbr (i : FI) (h : i.nb = true) : i.nbr = true := by cases i <;> simp_all [FI.nb, FI.nbr]

theorem fstep_pc_nbr (i : FI) (f : FSt) (h : i.nbr = true) : (fstep i f).pc = f.pc + 1 := by
  cases i <;> simp_all [FI.nbr, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (split <;> rfl)

theorem plain_nb (i : FI) (h : i.plain = true) : i.nb = true := by cases i <;> simp_all [FI.plain, FI.nb]

theorem fstep_pc_nb (i : FI) (f : FSt) (h : i.nb = true) : (fstep i f).pc = f.pc + 1 := by
  cases i <;> simp_all [FI.nb, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (split <;> rfl)

theorem fstep_pc_plain (i : FI) (f : FSt) (h : i.plain = true) : (fstep i f).pc = f.pc + 1 := by
  cases i <;> simp_all [FI.plain, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (split <;> rfl)

theorem fexec_pc (W : List FI) (hp : ∀ i ∈ W, i.nb = true) : ∀ f, (fexec W f).pc = f.pc + W.length := by
  induction W with
  | nil => intro f; rfl
  | cons i l ih =>
    intro f
    simp only [fexec, List.length_cons]
    rw [ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)), fstep_pc_nb i f (hp i (List.mem_cons_self ..))]
    omega

/-- 窓の中を `m` 歩進むと、`fexec W` の結果になる -/
theorem lrun_window (W : List FI) (hp : ∀ i ∈ W, i.nb = true) :
    ∀ (pre post : List Item) (k : Nat) (f : FSt) (P : List Item), P = pre ++ (W.map Item.ins ++ post) → f.pc = pre.length →
      lrun P (W.length + k) f = lrun P k (fexec W f) := by
  induction W with
  | nil => intro pre post k f P _ _; simp [fexec]
  | cons i l ih =>
    intro pre post k f P hP hf
    have hlt : f.pc < P.length := by rw [hP]; simp [hf]
    have hget : P[f.pc]? = some (Item.ins i) := by rw [hP, hf]; simp
    have e1 : lstep P f = fstep i f := by unfold lstep; rw [hget]
    have hpc := fstep_pc_nb i f (hp i (List.mem_cons_self ..))
    rw [show (i :: l).length + k = (l.length + k) + 1 by simp; omega]
    simp only [lrun, hlt, if_true, e1]
    have := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) (pre ++ [Item.ins i]) post k (fstep i f) P
      (by rw [hP]; simp) (by rw [hpc, hf]; simp)
    rw [this]
    simp only [fexec, if_true]


theorem lrun_stop (P : List Item) (f : FSt) (h : P.length ≤ f.pc) : ∀ n, lrun P n f = f := by
  intro n; cases n <;> simp [lrun, Nat.not_lt.mpr h]

theorem items_nolab (W : List FI) (l : Nat) : ∀ x ∈ W.map Item.ins, x.isLab l = false := by
  intro x hx; simp only [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; rfl

/-- 窓の対応: 窓より後ろの位置は、窓の長さの差だけずれる -/
def phi (n0 m m' pc : Nat) : Nat := if pc < n0 + m then pc else pc - m + m'

theorem phi_pre (n0 m m' pc : Nat) (h : pc < n0 + m) : phi n0 m m' pc = pc := by simp [phi, h]
theorem phi_post (n0 m m' pc : Nat) (h : n0 + m ≤ pc) : phi n0 m m' pc = pc - m + m' := by
  simp [phi, Nat.not_lt.mpr h]

/-- 窓の外の位置では、置き換えの前後で同じ要素 -/
theorem getElem_outside (pre post : List Item) (W W' : List FI) (pc : Nat) (h : pc < pre.length ∨ pre.length + W.length ≤ pc) :
    (pre ++ (W.map Item.ins ++ post))[pc]? = (pre ++ (W'.map Item.ins ++ post))[phi pre.length W.length W'.length pc]? := by
  rcases h with h | h
  · rw [phi_pre _ _ _ _ (by omega)]
    rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [phi_post _ _ _ _ h]
    have h1 : pre.length ≤ pc := by omega
    have h2 : pre.length ≤ pc - W.length + W'.length := by omega
    rw [List.getElem?_append_right h1, List.getElem?_append_right h2]
    have h3 : (W.map Item.ins).length ≤ pc - pre.length := by simp; omega
    have h4 : (W'.map Item.ins).length ≤ pc - W.length + W'.length - pre.length := by simp; omega
    rw [List.getElem?_append_right h3, List.getElem?_append_right h4]
    congr 1; simp; omega

theorem lidx_phi (pre post : List Item) (W W' : List FI) (l : Nat) :
    lidx (pre ++ (W'.map Item.ins ++ post)) l = phi pre.length W.length W'.length (lidx (pre ++ (W.map Item.ins ++ post)) l) ∧
    (lidx (pre ++ (W.map Item.ins ++ post)) l < pre.length ∨ pre.length + W.length ≤ lidx (pre ++ (W.map Item.ins ++ post)) l) := by
  by_cases hl : ∃ x ∈ pre, x.isLab l = true
  · rw [lidx_append_left _ _ _ hl, lidx_append_left _ _ _ hl]
    have : lidx pre l < pre.length := by
      unfold lidx; rw [List.findIdx_lt_length]; exact hl
    exact ⟨(phi_pre _ _ _ _ (by omega)).symm, Or.inl this⟩
  · have hl' : ∀ x ∈ pre, x.isLab l = false := by
      intro x hx; cases e : x.isLab l; rfl; exact absurd ⟨x, hx, e⟩ hl
    rw [lidx_append_right _ _ _ hl', lidx_append_right _ _ _ hl']
    rw [lidx_append_right _ _ _ (items_nolab W l), lidx_append_right _ _ _ (items_nolab W' l)]
    simp only [List.length_map]
    rw [phi_post _ _ _ _ (by omega)]
    refine ⟨by omega, Or.inr (by omega)⟩


def Item.wf : Item → Bool
  | .ins i => i.nb
  | _ => true

def Item.rd (a : Nat) : Item → Bool
  | .ins i => i.rd a
  | .cbzL _ r _ => a == r
  | .tbzL _ r _ _ => a == r
  | _ => false

def Item.wr (a : Nat) : Item → Bool
  | .ins i => i.mwr a
  | _ => false

def Item.Succ (P : List Item) : Item → Nat → Nat → Prop
  | .ins _, k, k' => k' = k + 1
  | .lab _, k, k' => k' = k + 1
  | .bcL _ l, k, k' => k' = lidx P l ∨ k' = k + 1
  | .bL l, k, k' => k' = lidx P l
  | .cbzL _ _ l, k, k' => k' = lidx P l ∨ k' = k + 1
  | .tbzL _ _ _ l, k, k' => k' = lidx P l ∨ k' = k + 1
  | .ovL l, k, k' => k' = lidx P l ∨ k' = k + 1

theorem step_deq (i : FI) (f g : FSt) (h : DEq f g) : DEq (fstep i f) (fstep i g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hc : ∀ c : FCond, c.holds f = c.holds g := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  have hcm : ∀ id, callmix id f = callmix id g := by intro id; simp only [callmix, h1, h2]
  cases i <;> simp [fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, DEq, h1, h2, h3, h4, h5, h6, h7, hc, hcm]
  all_goals (try (split <;> simp [DEq, h1, h2, h3, h4, h5, h6, h7]))

theorem ov_deq (f g : FSt) (h : DEq f g) : DEq f.ov g.ov := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, h2, h3, h4, h5, h6, rfl⟩
  simp [FSt.ov, FSt.set, h1]

theorem ov_deqex (a : Nat) (f g : FSt) (h : DEqEx a f g) : DEqEx a f.ov g.ov := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun i hi => ?_, h2, h3, h4, h5, h6, rfl⟩
  simp only [FSt.ov, FSt.set]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact h1 i hi

theorem deq_deqex (a : Nat) (f g : FSt) (h : DEq f g) : DEqEx a f g :=
  ⟨fun i _ => by rw [h.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem step_wr_deq (i : FI) (a : Nat) (hr : i.rd a = false) (hw : i.mwr a = true) (f g : FSt) (h : DEqEx a f g) :
    DEq (fstep i f) (fstep i g) := by
  have e := step_wr_eq i a hr hw f { g with pc := f.pc } h rfl
  have h2 : DEq (fstep i { g with pc := f.pc }) (fstep i g) := step_deq i _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [e]; exact h2


/-- 窓の置き換えの証明書(元のプログラムの位置で言う)。位置 `pre.length` は窓全体を 1 つの命令とみなす -/
def WCert (pre post : List Item) (W : List FI) (a : Nat) (L S : Nat → Prop) : Prop :=
  let P := pre ++ (W.map Item.ins ++ post)
  ∀ k, S k → k < P.length ∧ (k < pre.length ∨ k = pre.length ∨ pre.length + W.length ≤ k) ∧
    (k = pre.length → S (pre.length + W.length) ∨ (P.length ≤ pre.length + W.length ∧ ¬ L a)) ∧
    (k ≠ pre.length → ∃ it, P[k]? = some it ∧ it.rd a = false ∧
      (it.wr a = true ∨ ∀ k', it.Succ P k k' → S k' ∨ (P.length ≤ k' ∧ ¬ L a)))

/-- 2 つのプログラムの状態の対応 -/
def WRel (pre post : List Item) (W W' : List FI) (a : Nat) (L S : Nat → Prop) (f f' : FSt) : Prop :=
  f'.pc = phi pre.length W.length W'.length f.pc ∧ (f.pc ≤ pre.length ∨ pre.length + W.length ≤ f.pc) ∧
  (DEq f f' ∨ (DEqEx a f f' ∧ (S f.pc ∨ ((pre ++ (W.map Item.ins ++ post)).length ≤ f.pc ∧ ¬ L a))))

theorem holds_eq (a : Nat) (f f' : FSt) (h : DEq f f' ∨ DEqEx a f f') (c : FCond) : c.holds f = c.holds f' := by
  have : f.n = f'.n ∧ f.z = f'.z ∧ f.c = f'.c ∧ f.v = f'.v := by
    rcases h with h | h
    · exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    · exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  obtain ⟨h3, h4, h5, h6⟩ := this
  simp [FCond.holds, h3, h4, h5, h6]

theorem wrel_step (pre post : List Item) (W W' : List FI) (a : Nat) (L S : Nat → Prop)
    (hpre : ∀ it ∈ pre, it.wf = true) (hpost : ∀ it ∈ post, it.wf = true) (hW : ∀ i ∈ W, i.nb = true)
    (hm : 0 < W.length) (hc : WCert pre post W a L S) (f f' : FSt)
    (hR : WRel pre post W W' a L S f f') (hlt : f.pc < (pre ++ (W.map Item.ins ++ post)).length) (hne : f.pc ≠ pre.length) :
    WRel pre post W W' a L S (lstep (pre ++ (W.map Item.ins ++ post)) f) (lstep (pre ++ (W'.map Item.ins ++ post)) f') := by
  obtain ⟨hpc, hout, hst⟩ := hR
  have hout' : f.pc < pre.length ∨ pre.length + W.length ≤ f.pc := by omega
  have hit : ∃ it, (pre ++ (W.map Item.ins ++ post))[f.pc]? = some it := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨it, hit⟩ := hit
  have hit' : (pre ++ (W'.map Item.ins ++ post))[f'.pc]? = some it := by
    rw [hpc, ← getElem_outside pre post W W' _ hout']; exact hit
  have hwf : it.wf = true := by
    have hmem := List.mem_of_getElem? hit
    simp only [List.mem_append, List.mem_map] at hmem
    rcases hmem with h | ⟨i, hi, rfl⟩ | h
    · exact hpre _ h
    · exact hW i hi
    · exact hpost _ h
  -- 次の位置の性質
  have hnext : ∀ g g' : FSt, (g.pc = f.pc + 1 ∧ g'.pc = f'.pc + 1) ∨
      (∃ l, (g.pc = lidx (pre ++ (W.map Item.ins ++ post)) l ∧ g'.pc = lidx (pre ++ (W'.map Item.ins ++ post)) l)) →
      g'.pc = phi pre.length W.length W'.length g.pc ∧ (g.pc ≤ pre.length ∨ pre.length + W.length ≤ g.pc) := by
    intro g g' h
    rcases h with ⟨h1, h2⟩ | ⟨l, h1, h2⟩
    · rcases hout' with h | h
      · have hp1 : f'.pc = f.pc := by rw [hpc, phi_pre _ _ _ _ (by omega)]
        rw [h1, h2, phi_pre _ _ _ _ (by omega)]
        exact ⟨by omega, Or.inl (by omega)⟩
      · have hp1 : f'.pc = f.pc - W.length + W'.length := by rw [hpc, phi_post _ _ _ _ h]
        rw [h1, h2, phi_post _ _ _ _ (by omega)]
        exact ⟨by omega, Or.inr (by omega)⟩
    · have := lidx_phi pre post W W' l
      rw [h1, h2]
      refine ⟨this.1, ?_⟩
      rcases this.2 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h
  have hcertinfo : DEqEx a f f' → S f.pc → (it.rd a = false ∧ (it.wr a = true ∨
      ∀ k', it.Succ (pre ++ (W.map Item.ins ++ post)) f.pc k' → S k' ∨ ((pre ++ (W.map Item.ins ++ post)).length ≤ k' ∧ ¬ L a))) := by
    intro _ hS
    obtain ⟨_, _, _, hk⟩ := hc f.pc hS
    obtain ⟨it2, h2, h3, h4⟩ := hk hne
    rw [hit] at h2
    cases h2
    exact ⟨h3, h4⟩
  have hS' : DEqEx a f f' ∧ (S f.pc ∨ ((pre ++ (W.map Item.ins ++ post)).length ≤ f.pc ∧ ¬ L a)) → S f.pc := by
    intro ⟨_, h⟩; rcases h with h | h
    · exact h
    · exact absurd hlt (by omega)
  have hflag : ∀ c : FCond, c.holds f = c.holds f' := by
    apply holds_eq a
    rcases hst with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  cases it with
  | ins i =>
    have hnb : i.nb = true := hwf
    simp only [lstep, hit, hit']
    have hpc1 := fstep_pc_nb i f hnb
    have hpc2 := fstep_pc_nb i f' hnb
    have hn := hnext (fstep i f) (fstep i f') (Or.inl ⟨hpc1, hpc2⟩)
    refine ⟨hn.1, hn.2, ?_⟩
    rcases hst with hd | hd
    · exact Or.inl (step_deq i f f' hd)
    · have hS1 := hS' hd
      obtain ⟨hrd, hwr⟩ := hcertinfo hd.1 hS1
      rcases hwr with hw | hw
      · exact Or.inl (step_wr_deq i a hrd hw f f' hd.1)
      · exact Or.inr ⟨step_deqex i a hrd f f' hd.1, hw _ hpc1⟩
  | lab l =>
    simp only [lstep, hit, hit']
    have hn := hnext { f with pc := f.pc + 1 } { f' with pc := f'.pc + 1 } (Or.inl ⟨rfl, rfl⟩)
    refine ⟨hn.1, hn.2, ?_⟩
    rcases hst with hd | hd
    · exact Or.inl hd
    · have hS1 := hS' hd
      obtain ⟨hrd, hwr⟩ := hcertinfo hd.1 hS1
      rcases hwr with hw | hw
      · exact absurd hw (by simp [Item.wr])
      · exact Or.inr ⟨hd.1, hw _ rfl⟩
  | bcL c l =>
    simp only [lstep, hit, hit']
    rw [← hflag c]
    by_cases hh : c.holds f = true
    · simp only [hh, ite_true]
      have hn := hnext { f with pc := lidx (pre ++ (W.map Item.ins ++ post)) l } { f' with pc := lidx (pre ++ (W'.map Item.ins ++ post)) l }
        (Or.inr ⟨l, rfl, rfl⟩)
      refine ⟨hn.1, hn.2, ?_⟩
      rcases hst with hd | hd
      · exact Or.inl hd
      · have hS1 := hS' hd
        obtain ⟨hrd, hwr⟩ := hcertinfo hd.1 hS1
        rcases hwr with hw | hw
        · exact absurd hw (by simp [Item.wr])
        · exact Or.inr ⟨hd.1, hw _ (Or.inl rfl)⟩
    · simp only [hh, ite_false]
      have hn := hnext { f with pc := f.pc + 1 } { f' with pc := f'.pc + 1 } (Or.inl ⟨rfl, rfl⟩)
      refine ⟨hn.1, hn.2, ?_⟩
      rcases hst with hd | hd
      · exact Or.inl hd
      · have hS1 := hS' hd
        obtain ⟨hrd, hwr⟩ := hcertinfo hd.1 hS1
        rcases hwr with hw | hw
        · exact absurd hw (by simp [Item.wr])
        · exact Or.inr ⟨hd.1, hw _ (Or.inr rfl)⟩
  | cbzL nz r l =>
    simp only [lstep, hit, hit']
    have hrd : ∀ hd : DEqEx a f f', S f.pc → f.r r = f'.r r := by
      intro hd hS1
      obtain ⟨hr, _⟩ := hcertinfo hd hS1
      have : a ≠ r := by intro e; subst e; simp [Item.rd] at hr
      exact hd.1 r (Ne.symm this)
    have hrd' : f.r r = f'.r r := by
      rcases hst with hd | hd
      · rw [hd.1]
      · exact hrd hd.1 (hS' hd)
    rw [← hrd']
    by_cases hh : decide (f.r r = 0) = !nz
    · simp only [hh, ite_true]
      have hn := hnext { f with pc := lidx (pre ++ (W.map Item.ins ++ post)) l } { f' with pc := lidx (pre ++ (W'.map Item.ins ++ post)) l }
        (Or.inr ⟨l, rfl, rfl⟩)
      refine ⟨hn.1, hn.2, ?_⟩
      rcases hst with hd | hd
      · exact Or.inl hd
      · have hS1 := hS' hd
        obtain ⟨hrd2, hwr⟩ := hcertinfo hd.1 hS1
        rcases hwr with hw | hw
        · exact absurd hw (by simp [Item.wr])
        · exact Or.inr ⟨hd.1, hw _ (Or.inl rfl)⟩
    · simp only [hh, ite_false]
      have hn := hnext { f with pc := f.pc + 1 } { f' with pc := f'.pc + 1 } (Or.inl ⟨rfl, rfl⟩)
      refine ⟨hn.1, hn.2, ?_⟩
      rcases hst with hd | hd
      · exact Or.inl hd
      · have hS1 := hS' hd
        obtain ⟨hrd2, hwr⟩ := hcertinfo hd.1 hS1
        rcases hwr with hw | hw
        · exact absurd hw (by simp [Item.wr])
        · exact Or.inr ⟨hd.1, hw _ (Or.inr rfl)⟩
  | tbzL nz r b l =>
    simp only [lstep, hit, hit']
    have hrd : ∀ hd : DEqEx a f f', S f.pc → f.r r = f'.r r := by
      intro hd hS1
      obtain ⟨hr, _⟩ := hcertinfo hd hS1
      have : a ≠ r := by intro e; subst e; simp [Item.rd] at hr
      exact hd.1 r (Ne.symm this)
    have hrd' : f.r r = f'.r r := by
      rcases hst with hd | hd
      · rw [hd.1]
      · exact hrd hd.1 (hS' hd)
    rw [← hrd']
    by_cases hh : (f.r r).getLsbD b = nz
    · simp only [hh, ite_true]
      have hn := hnext { f with pc := lidx (pre ++ (W.map Item.ins ++ post)) l } { f' with pc := lidx (pre ++ (W'.map Item.ins ++ post)) l }
        (Or.inr ⟨l, rfl, rfl⟩)
      refine ⟨hn.1, hn.2, ?_⟩
      rcases hst with hd | hd
      · exact Or.inl hd
      · have hS1 := hS' hd
        obtain ⟨hrd2, hwr⟩ := hcertinfo hd.1 hS1
        rcases hwr with hw | hw
        · exact absurd hw (by simp [Item.wr])
        · exact Or.inr ⟨hd.1, hw _ (Or.inl rfl)⟩
    · simp only [hh, ite_false]
      have hn := hnext { f with pc := f.pc + 1 } { f' with pc := f'.pc + 1 } (Or.inl ⟨rfl, rfl⟩)
      refine ⟨hn.1, hn.2, ?_⟩
      rcases hst with hd | hd
      · exact Or.inl hd
      · have hS1 := hS' hd
        obtain ⟨hrd2, hwr⟩ := hcertinfo hd.1 hS1
        rcases hwr with hw | hw
        · exact absurd hw (by simp [Item.wr])
        · exact Or.inr ⟨hd.1, hw _ (Or.inr rfl)⟩
  | bL l =>
    simp only [lstep, hit, hit']
    have hn := hnext { f with pc := lidx (pre ++ (W.map Item.ins ++ post)) l } { f' with pc := lidx (pre ++ (W'.map Item.ins ++ post)) l }
      (Or.inr ⟨l, rfl, rfl⟩)
    refine ⟨hn.1, hn.2, ?_⟩
    rcases hst with hd | hd
    · exact Or.inl hd
    · have hS1 := hS' hd
      obtain ⟨hrd, hwr⟩ := hcertinfo hd.1 hS1
      rcases hwr with hw | hw
      · exact absurd hw (by simp [Item.wr])
      · exact Or.inr ⟨hd.1, hw _ rfl⟩
  | ovL l =>
    simp only [lstep, hit, hit']
    have hv : f.v = f'.v := by have := hflag .vs; simpa [FCond.holds] using this
    by_cases hh : f.v = true
    · rw [if_pos hh, if_pos (hv ▸ hh)]
      have hn := hnext { f.ov with pc := lidx (pre ++ (W.map Item.ins ++ post)) l } { f'.ov with pc := lidx (pre ++ (W'.map Item.ins ++ post)) l }
        (Or.inr ⟨l, rfl, rfl⟩)
      refine ⟨hn.1, hn.2, ?_⟩
      rcases hst with hd | hd
      · exact Or.inl (ov_deq f f' hd)
      · have hS1 := hS' hd
        obtain ⟨hrd, hwr⟩ := hcertinfo hd.1 hS1
        rcases hwr with hw | hw
        · exact absurd hw (by simp [Item.wr])
        · exact Or.inr ⟨ov_deqex a f f' hd.1, hw _ (Or.inl rfl)⟩
    · rw [if_neg hh, if_neg (hv ▸ hh)]
      have hn := hnext { f with pc := f.pc + 1 } { f' with pc := f'.pc + 1 } (Or.inl ⟨rfl, rfl⟩)
      refine ⟨hn.1, hn.2, ?_⟩
      rcases hst with hd | hd
      · exact Or.inl hd
      · have hS1 := hS' hd
        obtain ⟨hrd, hwr⟩ := hcertinfo hd.1 hS1
        rcases hwr with hw | hw
        · exact absurd hw (by simp [Item.wr])
        · exact Or.inr ⟨hd.1, hw _ (Or.inr rfl)⟩


theorem lrun_window_pc (W : List FI) (hp : ∀ i ∈ W, i.nb = true) (pre post : List Item) (f : FSt) (hf : f.pc = pre.length)
    (j : Nat) (hj : j ≤ W.length) : (lrun (pre ++ (W.map Item.ins ++ post)) j f).pc = pre.length + j := by
  have hP : pre ++ (W.map Item.ins ++ post) = pre ++ ((W.take j).map Item.ins ++ ((W.drop j).map Item.ins ++ post)) := by
    rw [← List.append_assoc (List.map _ _), ← List.map_append, List.take_append_drop]
  have hp' : ∀ i ∈ W.take j, i.nb = true := fun i hi => hp i (List.mem_of_mem_take hi)
  have hl : (W.take j).length = j := by simp; omega
  have := lrun_window (W.take j) hp' pre ((W.drop j).map Item.ins ++ post) 0 f _ hP hf
  rw [hl, Nat.add_zero] at this
  rw [this]
  simp only [lrun]
  rw [fexec_pc _ hp', hf, hl]

theorem inv_lrun (P : List Item) (Inv : FSt → Prop) (hIs : ∀ f, Inv f → Inv (lstep P f)) :
    ∀ m f, Inv f → Inv (lrun P m f) := by
  intro m
  induction m with
  | zero => intro f h; exact h
  | succ m ih =>
    intro f h
    simp only [lrun]
    by_cases hl : f.pc < P.length
    · rw [if_pos hl]; exact ih _ (hIs f h)
    · rw [if_neg hl]; exact h

theorem window_sound (pre post : List Item) (W W' : List FI) (a : Nat) (L S : Nat → Prop)
    (Inv Φ : FSt → Prop) (hIs : ∀ f, Inv f → Inv (lstep (pre ++ (W.map Item.ins ++ post)) f))
    (hIΦ : ∀ f, Inv f → f.pc = pre.length → Φ f)
    (hpre : ∀ it ∈ pre, it.wf = true) (hpost : ∀ it ∈ post, it.wf = true)
    (hW : ∀ i ∈ W, i.nb = true) (hW' : ∀ i ∈ W', i.nb = true) (hm : 0 < W.length)
    (hwin : ∀ f g, Φ f → DEqEx a f g → DEqEx a (fexec W f) (fexec W' g))
    (hc : WCert pre post W a L S) (hS0 : S pre.length) :
    ∀ n f f', Inv f → WRel pre post W W' a L S f f' → (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc →
      ∃ n', (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f').pc ∧
        ObsEq L (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f') := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro f f' hInv hR hend
  have hlen : (pre ++ (W.map Item.ins ++ post)).length = pre.length + W.length + post.length := by simp; omega
  obtain ⟨hpc, hout, hst⟩ := hR
  by_cases hge : (pre ++ (W.map Item.ins ++ post)).length ≤ f.pc
  · -- すでに止まっている
    refine ⟨0, ?_, ?_⟩
    · simp only [lrun]
      rw [hpc, phi_post _ _ _ _ (by simp at hge; omega)]
      simp at hge ⊢; omega
    · rw [lrun_stop _ _ hge, show lrun (pre ++ (W'.map Item.ins ++ post)) 0 f' = f' from rfl]
      rcases hst with hd | ⟨hde, hS | ⟨_, hL⟩⟩
      · exact ⟨fun x _ => by rw [hd.1], hd.2.1⟩
      · exact absurd (hc _ hS).1 (by omega)
      · exact ⟨fun x hx => hde.1 x (fun e => by subst e; exact hL hx), hde.2.1⟩
  · have hlt : f.pc < (pre ++ (W.map Item.ins ++ post)).length := by omega
    by_cases hent : f.pc = pre.length
    · -- 窓に入る
      have hf' : f'.pc = pre.length := by rw [hpc, hent, phi_pre _ _ _ _ (by omega)]
      by_cases hnm : W.length ≤ n
      · have e1 := lrun_window W hW pre post (n - W.length) f _ rfl hent
        rw [show W.length + (n - W.length) = n by omega] at e1
        have hde : DEqEx a f f' := by
          rcases hst with hd | hd
          · exact deq_deqex a _ _ hd
          · exact hd.1
        have hw := hwin f f' (hIΦ f hInv hent) hde
        have hcS := hc _ hS0
        have hhole := hcS.2.2.1 rfl
        have hg1 : (fexec W f).pc = pre.length + W.length := by rw [fexec_pc W hW, hent]
        have hg2 : (fexec W' f').pc = pre.length + W'.length := by rw [fexec_pc W' hW', hf']
        have hR2 : WRel pre post W W' a L S (fexec W f) (fexec W' f') := by
          refine ⟨?_, Or.inr (by omega), Or.inr ⟨hw, ?_⟩⟩
          · rw [hg2, hg1, phi_post _ _ _ _ (by omega)]; omega
          · rw [hg1]; exact hhole
        rw [e1] at hend ⊢
        obtain ⟨n1, h1, h2⟩ := ih (n - W.length) (by omega) _ _ (by have := inv_lrun _ Inv hIs W.length f hInv; rwa [show lrun (pre ++ (W.map Item.ins ++ post)) W.length f = fexec W f from by have := lrun_window W hW pre post 0 f _ rfl hent; simpa [lrun] using this] at this) hR2 hend
        refine ⟨W'.length + n1, ?_, ?_⟩
        · rw [lrun_window W' hW' pre post n1 f' _ rfl hf']; exact h1
        · rw [lrun_window W' hW' pre post n1 f' _ rfl hf']; exact h2
      · exfalso
        have := lrun_window_pc W hW pre post f hent n (by omega)
        omega
    · -- 窓の外の 1 歩
      have hR1 : WRel pre post W W' a L S f f' := ⟨hpc, hout, hst⟩
      have hstep := wrel_step pre post W W' a L S hpre hpost hW hm hc f f' hR1 hlt hent
      cases n with
      | zero =>
        exfalso
        have : lrun (pre ++ (W.map Item.ins ++ post)) 0 f = f := rfl
        rw [this] at hend
        omega
      | succ n1 =>
        have hit : ∃ it, (pre ++ (W.map Item.ins ++ post))[f.pc]? = some it := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨it, hit⟩ := hit
        have hout' : f.pc < pre.length ∨ pre.length + W.length ≤ f.pc := by omega
        have hit' : (pre ++ (W'.map Item.ins ++ post))[f'.pc]? = some it := by
          rw [hpc, ← getElem_outside pre post W W' _ hout']; exact hit
        have hlt' : f'.pc < (pre ++ (W'.map Item.ins ++ post)).length := by
          have := List.getElem?_eq_some_iff.mp hit'
          exact this.1
        have e1 : lrun (pre ++ (W.map Item.ins ++ post)) (n1 + 1) f = lrun (pre ++ (W.map Item.ins ++ post)) n1 (lstep (pre ++ (W.map Item.ins ++ post)) f) := by
          simp only [lrun, hlt, dite_true]; rfl
        rw [e1] at hend ⊢
        obtain ⟨n2, h1, h2⟩ := ih n1 (by omega) _ _ (hIs f hInv) hstep hend
        refine ⟨n2 + 1, ?_, ?_⟩
        · simp only [lrun, hlt', dite_true]; exact h1
        · simp only [lrun, hlt', dite_true]; exact h2

/-- `window_sound` の逆向き: 置き換え後のプログラムが止まるなら、置き換え前も止まり、出力は同じ。
(置き換え後の歩数 `n'` と、条件つきの測度 `2 n' + [入口]` で帰納する。`W'` が空のとき入口で歩数が減らないため) -/
theorem window_sound_rev (pre post : List Item) (W W' : List FI) (a : Nat) (L S : Nat → Prop)
    (Inv Φ : FSt → Prop) (hIs : ∀ f, Inv f → Inv (lstep (pre ++ (W.map Item.ins ++ post)) f))
    (hIΦ : ∀ f, Inv f → f.pc = pre.length → Φ f)
    (hpre : ∀ it ∈ pre, it.wf = true) (hpost : ∀ it ∈ post, it.wf = true)
    (hW : ∀ i ∈ W, i.nb = true) (hW' : ∀ i ∈ W', i.nb = true) (hm : 0 < W.length)
    (hwin : ∀ f g, Φ f → DEqEx a f g → DEqEx a (fexec W f) (fexec W' g))
    (hc : WCert pre post W a L S) (hS0 : S pre.length) :
    ∀ n' f f', Inv f → WRel pre post W W' a L S f f' → (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f').pc →
      ∃ n, (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc ∧
        ObsEq L (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f') := by
  have key : ∀ μ n' f f', 2 * n' + (if f.pc = pre.length then 1 else 0) = μ → Inv f →
      WRel pre post W W' a L S f f' → (pre ++ (W'.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W'.map Item.ins ++ post)) n' f').pc →
      ∃ n, (pre ++ (W.map Item.ins ++ post)).length ≤ (lrun (pre ++ (W.map Item.ins ++ post)) n f).pc ∧
        ObsEq L (lrun (pre ++ (W.map Item.ins ++ post)) n f) (lrun (pre ++ (W'.map Item.ins ++ post)) n' f') := by
    intro μ
    induction μ using Nat.strongRecOn with
    | _ μ ih =>
    intro n' f f' hμ hInv hR hend
    have hlen : (pre ++ (W.map Item.ins ++ post)).length = pre.length + W.length + post.length := by simp; omega
    have hlen' : (pre ++ (W'.map Item.ins ++ post)).length = pre.length + W'.length + post.length := by simp; omega
    obtain ⟨hpc, hout, hst⟩ := hR
    by_cases hge : (pre ++ (W.map Item.ins ++ post)).length ≤ f.pc
    · -- 置き換え前がすでに止まっている(置き換え後も止まっている)
      refine ⟨0, ?_, ?_⟩
      · simpa [lrun] using hge
      · have hge' : (pre ++ (W'.map Item.ins ++ post)).length ≤ f'.pc := by
          rw [hpc, phi_post _ _ _ _ (by simp at hge; omega)]
          simp at hge ⊢; omega
        rw [lrun_stop _ _ hge, lrun_stop _ _ hge']
        rcases hst with hd | ⟨hde, hS | ⟨_, hL⟩⟩
        · exact ⟨fun x _ => by rw [hd.1], hd.2.1⟩
        · exact absurd (hc _ hS).1 (by omega)
        · exact ⟨fun x hx => hde.1 x (fun e => by subst e; exact hL hx), hde.2.1⟩
    · have hlt : f.pc < (pre ++ (W.map Item.ins ++ post)).length := by omega
      by_cases hent : f.pc = pre.length
      · -- 窓に入る
        have hf' : f'.pc = pre.length := by rw [hpc, hent, phi_pre _ _ _ _ (by omega)]
        by_cases hnm : W'.length ≤ n'
        · have e1 := lrun_window W' hW' pre post (n' - W'.length) f' _ rfl hf'
          rw [show W'.length + (n' - W'.length) = n' by omega] at e1
          have hde : DEqEx a f f' := by
            rcases hst with hd | hd
            · exact deq_deqex a _ _ hd
            · exact hd.1
          have hw := hwin f f' (hIΦ f hInv hent) hde
          have hcS := hc _ hS0
          have hhole := hcS.2.2.1 rfl
          have hg1 : (fexec W f).pc = pre.length + W.length := by rw [fexec_pc W hW, hent]
          have hg2 : (fexec W' f').pc = pre.length + W'.length := by rw [fexec_pc W' hW', hf']
          have hR2 : WRel pre post W W' a L S (fexec W f) (fexec W' f') := by
            refine ⟨?_, Or.inr (by omega), Or.inr ⟨hw, ?_⟩⟩
            · rw [hg2, hg1, phi_post _ _ _ _ (by omega)]; omega
            · rw [hg1]; exact hhole
          have hInv2 : Inv (fexec W f) := by
            have := inv_lrun _ Inv hIs W.length f hInv
            rwa [show lrun (pre ++ (W.map Item.ins ++ post)) W.length f = fexec W f from by
              have := lrun_window W hW pre post 0 f _ rfl hent; simpa [lrun] using this] at this
          rw [e1] at hend ⊢
          obtain ⟨n1, h1, h2⟩ := ih (2 * (n' - W'.length) + (if (fexec W f).pc = pre.length then 1 else 0)) (by
              have hne2 : ¬ (pre.length + W.length = pre.length) := by omega
              rw [if_pos hent] at hμ
              rw [hg1, if_neg hne2]; omega) (n' - W'.length) (fexec W f) (fexec W' f') rfl hInv2 hR2 hend
          refine ⟨W.length + n1, ?_, ?_⟩
          · rw [lrun_window W hW pre post n1 f _ rfl hent]; exact h1
          · rw [lrun_window W hW pre post n1 f _ rfl hent]; exact h2
        · exfalso
          have := lrun_window_pc W' hW' pre post f' hf' n' (by omega)
          omega
      · -- 窓の外の 1 歩
        have hR1 : WRel pre post W W' a L S f f' := ⟨hpc, hout, hst⟩
        have hstep := wrel_step pre post W W' a L S hpre hpost hW hm hc f f' hR1 hlt hent
        have hout' : f.pc < pre.length ∨ pre.length + W.length ≤ f.pc := by omega
        have hit : ∃ it, (pre ++ (W.map Item.ins ++ post))[f.pc]? = some it := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨it, hit⟩ := hit
        have hit' : (pre ++ (W'.map Item.ins ++ post))[f'.pc]? = some it := by
          rw [hpc, ← getElem_outside pre post W W' _ hout']; exact hit
        have hlt' : f'.pc < (pre ++ (W'.map Item.ins ++ post)).length := by
          have := List.getElem?_eq_some_iff.mp hit'
          exact this.1
        cases n' with
        | zero =>
          exfalso
          have : lrun (pre ++ (W'.map Item.ins ++ post)) 0 f' = f' := rfl
          rw [this] at hend
          omega
        | succ n1 =>
          have e1 : lrun (pre ++ (W'.map Item.ins ++ post)) (n1 + 1) f' = lrun (pre ++ (W'.map Item.ins ++ post)) n1 (lstep (pre ++ (W'.map Item.ins ++ post)) f') := by
            simp only [lrun, hlt', dite_true]; rfl
          rw [e1] at hend ⊢
          obtain ⟨n2, h1, h2⟩ := ih (2 * n1 + (if (lstep (pre ++ (W.map Item.ins ++ post)) f).pc = pre.length then 1 else 0)) (by
              rw [if_neg hent] at hμ; split <;> omega) n1 _ _ rfl (hIs f hInv) hstep hend
          refine ⟨n2 + 1, ?_, ?_⟩
          · simp only [lrun, hlt, dite_true]; exact h1
          · simp only [lrun, hlt, dite_true]; exact h2
  intro n' f f' hInv hR hend
  exact key _ n' f f' rfl hInv hR hend

end SirZF
