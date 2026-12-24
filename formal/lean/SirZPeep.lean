import SirZFaith
open SirZT SirZF

/-!
# 覗き穴の窓の意味保存(M3 の第一段)

`sign_peep.py` の置き換えの窓を、忠実な機械 `FSt`(`SirZFaith.lean`)の上で証明する。
窓は分岐を含まない一続きの命令列(`fexec`)。最適化は命令の個数(= pc)を変えるので、
「同じ」は pc 以外が等しいこと(`DEq`)で言う。レジスタ a だけが違ってよい場合は `DEqEx a`。
a が後で読まれないこと(`_dead_after`)は M2(基本ブロックと生存解析)で扱い、ここでは
「a 以外が等しい」までを示す。
-/
-- 大きな帰納型 `FI` の `_` つきの match で、等式定理が作れなくなるのを避ける
set_option backward.match.sparseCases false
namespace SirZF

/-- pc 以外が等しい -/
def DEq (f g : FSt) : Prop := f.r = g.r ∧ f.m = g.m ∧ f.n = g.n ∧ f.z = g.z ∧ f.c = g.c ∧ f.v = g.v ∧ f.iovf = g.iovf
/-- レジスタ a と pc 以外が等しい -/
def DEqEx (a : Nat) (f g : FSt) : Prop :=
  (∀ i, i ≠ a → f.r i = g.r i) ∧ f.m = g.m ∧ f.n = g.n ∧ f.z = g.z ∧ f.c = g.c ∧ f.v = g.v ∧ f.iovf = g.iovf

/-- 命令列の実行(分岐を含まない窓) -/
def fexec : List FI → FSt → FSt
  | [], f => f
  | i :: l, f => fexec l (fstep i f)

theorem fexec_append (l1 l2 : List FI) (f : FSt) : fexec (l1 ++ l2) f = fexec l2 (fexec l1 f) := by
  induction l1 generalizing f with
  | nil => rfl
  | cons i l ih => simp [fexec, ih]

/-- 命令 `i` がレジスタ `d` を書く -/
def FI.wr : FI → Nat → Bool
  | .movz d', d => d' == d
  | .mov d' _, d => d' == d
  | .cmpR _ _, _ => false
  | .cmpI _ _, _ => false
  | .cmpAsr _ _ _, _ => false
  | .adds d' _ _, d => d' == d
  | .subs d' _ _, d => d' == d
  | .addsI d' _ _, d => d' == d
  | .subsI d' _ _, d => d' == d
  | .add d' _ _, d => d' == d
  | .sub d' _ _, d => d' == d
  | .addI d' _ _, d => d' == d
  | .subI d' _ _, d => d' == d
  | .mul d' _ _, d => d' == d
  | .smulh d' _ _, d => d' == d
  | .sdiv d' _ _, d => d' == d
  | .msub d' _ _ _, d => d' == d
  | .csel d' _ _ _, d => d' == d
  | .bc _ _, _ => false
  | .b _, _ => false
  | .movi d' _, d => d' == d
  | .str _ _, _ => false
  | .ldr d' _, d => d' == d
  | .neg d' _, d => d' == d
  | .pld d' _ _, d => d' == d
  | .pst _ _ _, _ => false
  | .shi d' _ _ _, d => d' == d
  | .asri d' _ _, d => d' == d
  | .pldx d' _ _ _ _, d => d' == d
  | .ccmp0 _ _, _ => false
  | .bvsC, d => d == 0 || d == 12 || d == 13
  | .adrpI, d => d == 12
  -- strF は x13 を書かないが、x13 を隠れて読むので、置き換えの窓に入らないよう保守的に含める
  | .strF, d => d == 13
  | .minG, d => d == 12 || d == 13
  | .call _, d => decide (d < 19)

/-- 呼び・ポインタ経由の読み書きではない命令(P4 の補題はこれに限る) -/
def FI.noext : FI → Bool
  | .call _ => false
  | .pld _ _ _ => false
  | .pst _ _ _ => false
  | .shi _ _ _ _ => false
  | .asri _ _ _ => false
  | .pldx _ _ _ _ _ => false
  | .bvsC => false
  | .adrpI => false
  | .strF => false
  | .minG => false
  | _ => true

/-- 窓に入れてよい命令: 分岐でも `str` でもない -/
def FI.plain : FI → Bool
  | .bc _ _ => false
  | .b _ => false
  | .str _ _ => false
  | .pst _ _ _ => false
  | .call _ => false
  | .bvsC => false
  | .adrpI => false
  | .strF => false
  | .minG => false
  | _ => true

theorem fstep_r_frame (i : FI) (f : FSt) (d : Nat) (h : i.wr d = false) : (fstep i f).r d = f.r d := by
  cases i <;> simp_all [FI.wr, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (try (intro e; exact absurd e.symm ‹_›))
  all_goals (try (split <;> simp_all))
  all_goals (try (intro hlt; omega))

theorem fstep_m_frame (i : FI) (f : FSt) (h : i.plain = true) : (fstep i f).m = f.m := by
  cases i <;> simp_all [FI.plain, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (split <;> rfl)

theorem fexec_frame (l : List FI) (d : Nat) (hw : ∀ i ∈ l, i.wr d = false) (hp : ∀ i ∈ l, i.plain = true) :
    ∀ f, (fexec l f).r d = f.r d ∧ (fexec l f).m = f.m := by
  induction l with
  | nil => intro f; exact ⟨rfl, rfl⟩
  | cons i l ih =>
    intro f
    have h1 := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) (fun j hj => hp j (List.mem_cons_of_mem _ hj)) (fstep i f)
    have h2 := fstep_r_frame i f d (hw i (List.mem_cons_self ..))
    have h3 := fstep_m_frame i f (hp i (List.mem_cons_self ..))
    simp only [fexec]
    exact ⟨by rw [h1.1, h2], by rw [h1.2, h3]⟩

/-- P1: `str xS,[k]; 窓; ldr xS,[k]` の `ldr` は消せる(窓が S を書かず、`str` もしない) -/
theorem p1_same (S k : Nat) (w : List FI) (hw : ∀ i ∈ w, i.wr S = false) (hp : ∀ i ∈ w, i.plain = true) (f : FSt) :
    DEq (fexec (FI.str S k :: (w ++ [FI.ldr S k])) f) (fexec (FI.str S k :: w) f) := by
  have hfr := fexec_frame w S hw hp (fstep (.str S k) f)
  simp only [fexec, fexec_append]
  simp only [fstep, DEq] at *
  generalize fexec w _ = g at *
  obtain ⟨h1, h2⟩ := hfr
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  funext i
  simp only [FSt.set, h2]
  by_cases e : i = S
  · subst e; simp [h1]
  · simp [e]

/-- P1(別のレジスタ): `ldr xD,[k]` は `mov xD,xS` と同じ(窓が S を書かず、`str` もしない) -/
theorem p1_mov (S D k : Nat) (w : List FI) (hw : ∀ i ∈ w, i.wr S = false) (hp : ∀ i ∈ w, i.plain = true) (f : FSt) :
    DEq (fexec (FI.str S k :: (w ++ [FI.ldr D k])) f) (fexec (FI.str S k :: (w ++ [FI.mov D S])) f) := by
  have hfr := fexec_frame w S hw hp (fstep (.str S k) f)
  simp only [fexec, fexec_append]
  simp only [fstep, DEq] at *
  generalize fexec w _ = g at *
  obtain ⟨h1, h2⟩ := hfr
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  funext i
  simp only [FSt.set, h2, h1]
  simp

/-- P5: `mov xA,xA` は消せる -/
theorem p5_selfmov (A : Nat) (f : FSt) : DEq (fstep (.mov A A) f) f := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  funext i
  by_cases e : i = A <;> simp [fstep, FSt.set, e]

/-- 命令 `i` がレジスタ `x` を読む -/
def FI.rd : FI → Nat → Bool
  | .movz _, _ => false
  | .mov _ u, x => u == x
  | .cmpR u v, x => u == x || v == x
  | .cmpI u _, x => u == x
  | .cmpAsr u v _, x => u == x || v == x
  | .adds _ u v, x => u == x || v == x
  | .subs _ u v, x => u == x || v == x
  | .addsI _ u _, x => u == x
  | .subsI _ u _, x => u == x
  | .add _ u v, x => u == x || v == x
  | .sub _ u v, x => u == x || v == x
  | .addI _ u _, x => u == x
  | .subI _ u _, x => u == x
  | .mul _ u v, x => u == x || v == x
  | .smulh _ u v, x => u == x || v == x
  | .sdiv _ u v, x => u == x || v == x
  | .msub _ u v w, x => u == x || v == x || w == x
  | .csel _ u v _, x => u == x || v == x
  | .bc _ _, _ => false
  | .b _, _ => false
  | .movi _ _, _ => false
  | .str u _, x => u == x
  | .ldr _ _, _ => false
  | .neg _ u, x => u == x
  | .pld _ q _, x => q == x
  | .pst u q _, x => u == x || q == x
  | .shi _ u _ _, x => u == x
  | .asri _ u _, x => u == x
  | .pldx _ q r _ _, x => q == x || r == x
  | .ccmp0 u _, x => u == x
  | .bvsC, _ => false
  | .adrpI, _ => false
  | .strF, x => x == 13
  | .minG, _ => false
  | .call _, x => decide (x < 8)

theorem callmix_eq (id : Nat) (f g : FSt) (h : ∀ k, k < 8 → f.r k = g.r k) (hm : f.m = g.m) :
    callmix id f = callmix id g := by
  simp only [callmix]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide), hm]

/-- 読まない命令は、レジスタ a だけが違う 2 つの状態を、a だけが違う状態へ写す -/
theorem step_deqex (i : FI) (a : Nat) (hr : i.rd a = false) (f g : FSt) (h : DEqEx a f g) :
    DEqEx a (fstep i f) (fstep i g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases i with
  | csel d x y c =>
    have hx : f.r x = g.r x := h1 x (by simp [FI.rd] at hr; exact hr.1)
    have hy : f.r y = g.r y := h1 y (by simp [FI.rd] at hr; exact hr.2)
    have hc : c.holds f = c.holds g := by simp [FCond.holds, h3, h4, h5, h6]
    refine ⟨?_, h2, h3, h4, h5, h6, h7⟩
    intro j hj
    simp only [fstep, FSt.set, hc, hx, hy]
    split
    · split <;> rfl
    · exact h1 j hj
  | call id =>
    have hcm : callmix id f = callmix id g := callmix_eq id f g (fun k hk => h1 k (by simp [FI.rd] at hr; omega)) (by rw [h2])
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fstep, FSt.flagsSub, hcm, h1 i hi]
    all_goals simp [fstep, FSt.flagsSub, hcm, h2, h7]
  | ccmp0 x c =>
    have hx : f.r x = g.r x := h1 x (by simp [FI.rd] at hr; exact hr)
    have hc : c.holds f = c.holds g := by simp [FCond.holds, h3, h4, h5, h6]
    simp only [fstep, hc]
    split
    · simp only [FSt.flagsSub, DEqEx, hx]; refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h7]
    · simp only [DEqEx]; refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h7]
  | strF =>
    have h13 : f.r 13 = g.r 13 := h1 13 (by simp [FI.rd] at hr; omega)
    refine ⟨fun j hj => ?_, h2, h3, h4, h5, h6, ?_⟩
    · simp [fstep, h1 j hj]
    · simp [fstep, h13]
  | _ =>
  simp_all [FI.rd, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, DEqEx, FCond.holds]
  all_goals (try (intro i hi; split <;> simp_all))
  all_goals (try (split <;> simp_all))
  all_goals (try (refine ⟨?_, ?_⟩ <;> (split <;> simp_all)))

theorem fexec_deqex (a : Nat) (l : List FI) (hr : ∀ i ∈ l, i.rd a = false) :
    ∀ f g, DEqEx a f g → DEqEx a (fexec l f) (fexec l g) := by
  induction l with
  | nil => intro f g h; exact h
  | cons i l ih =>
    intro f g h
    exact ih (fun j hj => hr j (List.mem_cons_of_mem _ hj)) _ _ (step_deqex i a (hr i (List.mem_cons_self ..)) f g h)

/-- P2: `mov xA,#n; 窓; sub xd,xs,xA` → `窓; sub xd,xs,#n`(窓は A を読まず・書かず、s ≠ A)。A だけが違う -/
theorem p2_sub (A d s : Nat) (n : Int) (w : List FI) (hs : s ≠ A)
    (hr : ∀ i ∈ w, i.rd A = false) (hw : ∀ i ∈ w, i.wr A = false) (hp : ∀ i ∈ w, i.plain = true) (f : FSt) :
    DEqEx A (fexec (FI.movi A n :: (w ++ [FI.sub d s A])) f) (fexec (w ++ [FI.subI d s (BitVec.ofInt 64 n)]) f) := by
  have e1 : DEqEx A (fstep (.movi A n) f) f := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro i hi; simp [fstep, FSt.set, hi]
  have e2 := fexec_deqex A w hr _ _ e1
  have e3 := fexec_frame w A hw hp (fstep (.movi A n) f)
  have hA : (fexec w (fstep (.movi A n) f)).r A = BitVec.ofInt 64 n := by
    rw [e3.1]; simp [fstep, FSt.set]
  simp only [fexec, fexec_append]
  generalize fexec w (fstep (.movi A n) f) = G at *
  generalize fexec w f = F at *
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := e2
  refine ⟨?_, h2, h3, h4, h5, h6, h7⟩
  intro i hi
  simp only [fstep, FSt.set, hA, h1 s hs]
  by_cases e : i = d
  · simp [e]
  · simp [e, h1 i hi]

/-- P2: `mov xA,#n; 窓; add xd,xs,xA` → `窓; add xd,xs,#n`(窓は A を読まず・書かず、s ≠ A)。A だけが違う -/
theorem p2_add (A d s : Nat) (n : Int) (w : List FI) (hs : s ≠ A)
    (hr : ∀ i ∈ w, i.rd A = false) (hw : ∀ i ∈ w, i.wr A = false) (hp : ∀ i ∈ w, i.plain = true) (f : FSt) :
    DEqEx A (fexec (FI.movi A n :: (w ++ [FI.add d s A])) f) (fexec (w ++ [FI.addI d s (BitVec.ofInt 64 n)]) f) := by
  have e1 : DEqEx A (fstep (.movi A n) f) f := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro i hi; simp [fstep, FSt.set, hi]
  have e2 := fexec_deqex A w hr _ _ e1
  have e3 := fexec_frame w A hw hp (fstep (.movi A n) f)
  have hA : (fexec w (fstep (.movi A n) f)).r A = BitVec.ofInt 64 n := by
    rw [e3.1]; simp [fstep, FSt.set]
  simp only [fexec, fexec_append]
  generalize fexec w (fstep (.movi A n) f) = G at *
  generalize fexec w f = F at *
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := e2
  refine ⟨?_, h2, h3, h4, h5, h6, h7⟩
  intro i hi
  simp only [fstep, FSt.set, hA, h1 s hs]
  by_cases e : i = d
  · simp [e]
  · simp [e, h1 i hi]

/-- P2: `mov xA,#n; 窓; cmp xs,xA` → `窓; cmp xs,#n`(窓は A を読まず・書かず、s ≠ A)。A だけが違う -/
theorem p2_cmp (A s : Nat) (n : Int) (w : List FI) (hs : s ≠ A)
    (hr : ∀ i ∈ w, i.rd A = false) (hw : ∀ i ∈ w, i.wr A = false) (hp : ∀ i ∈ w, i.plain = true) (f : FSt) :
    DEqEx A (fexec (FI.movi A n :: (w ++ [FI.cmpR s A])) f) (fexec (w ++ [FI.cmpI s (BitVec.ofInt 64 n)]) f) := by
  have e1 : DEqEx A (fstep (.movi A n) f) f := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro i hi; simp [fstep, FSt.set, hi]
  have e2 := fexec_deqex A w hr _ _ e1
  have e3 := fexec_frame w A hw hp (fstep (.movi A n) f)
  have hA : (fexec w (fstep (.movi A n) f)).r A = BitVec.ofInt 64 n := by
    rw [e3.1]; simp [fstep, FSt.set]
  simp only [fexec, fexec_append]
  generalize fexec w (fstep (.movi A n) f) = G at *
  generalize fexec w f = F at *
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := e2
  have hs' := h1 s hs
  refine ⟨?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp [fstep, FSt.flagsSub, h1 i hi]
  · simp [fstep, FSt.flagsSub, hA, hs']
  · simp [fstep, FSt.flagsSub, hA, hs']
  · simp [fstep, FSt.flagsSub, hA, hs', carrySub]
  · simp [fstep, FSt.flagsSub, hA, hs']
  · simp [fstep, FSt.flagsSub, h7]

/-- 読む側のレジスタだけを `σ` で置き換える -/
def FI.subst (σ : Nat → Nat) : FI → FI
  | .movz d => .movz d
  | .mov d u => .mov d (σ u)
  | .cmpR u v => .cmpR (σ u) (σ v)
  | .cmpI u n => .cmpI (σ u) n
  | .cmpAsr u v sh => .cmpAsr (σ u) (σ v) sh
  | .adds d u v => .adds d (σ u) (σ v)
  | .subs d u v => .subs d (σ u) (σ v)
  | .addsI d u n => .addsI d (σ u) n
  | .subsI d u n => .subsI d (σ u) n
  | .add d u v => .add d (σ u) (σ v)
  | .sub d u v => .sub d (σ u) (σ v)
  | .addI d u n => .addI d (σ u) n
  | .subI d u n => .subI d (σ u) n
  | .mul d u v => .mul d (σ u) (σ v)
  | .smulh d u v => .smulh d (σ u) (σ v)
  | .sdiv d u v => .sdiv d (σ u) (σ v)
  | .msub d u v w => .msub d (σ u) (σ v) (σ w)
  | .csel d u v c => .csel d (σ u) (σ v) c
  | .bc c t => .bc c t
  | .b t => .b t
  | .movi d n => .movi d n
  | .str u k => .str (σ u) k
  | .ldr d k => .ldr d k
  | .neg d u => .neg d (σ u)
  | .pld d q sz => .pld d (σ q) sz
  | .shi d u sh l => .shi d (σ u) sh l
  | .asri d u sh => .asri d (σ u) sh
  | .pldx d q r sh sz => .pldx d (σ q) (σ r) sh sz
  | .pst u q sz => .pst (σ u) (σ q) sz
  | .ccmp0 u c => .ccmp0 (σ u) c
  | .bvsC => .bvsC
  | .adrpI => .adrpI
  | .strF => .strF
  | .minG => .minG
  | .call id => .call id

/-- A を B に置き換える -/
def sig (A B : Nat) (x : Nat) : Nat := if x = A then B else x

theorem step_subst (A B : Nat) (hAB : B ≠ A) (i : FI) (hwA : i.wr A = false) (hwB : i.wr B = false)
    (g h : FSt) (hd : DEqEx A g h) (he : g.r A = g.r B) :
    DEqEx A (fstep i g) (fstep (i.subst (sig A B)) h) ∧ (fstep i g).r A = (fstep i g).r B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hd
  have hB : g.r B = h.r B := h1 B hAB
  have hr : ∀ x, g.r x = h.r (sig A B x) := by
    intro x; unfold sig; by_cases e : x = A
    · simp [e, he, hB]
    · simp [e, h1 x e]
  have hcond : ∀ c : FCond, c.holds g = c.holds h := by intro c; simp [FCond.holds, h3, h4, h5, h6]
  have sym : ∀ x y : Nat, x ≠ y → (y = x) = False := fun x y h => eq_false (Ne.symm h)
  have hA0 : (A = B) = False := eq_false (Ne.symm hAB)
  have hsig : ∀ i, ¬ i = A → sig A B i = i := by intro i hi; simp [sig, hi]
  have sigA : sig A B A = B := by simp [sig]
  have symA : ∀ d, ¬ d = A → (A = d) = False := fun d h => eq_false (Ne.symm h)
  have symB : ∀ d, ¬ d = B → (B = d) = False := fun d h => eq_false (Ne.symm h)
  cases i
  case call id =>
    have hA19 : ¬ A < 19 := by simpa [FI.wr] using hwA
    have hB19 : ¬ B < 19 := by simpa [FI.wr] using hwB
    have hcm : callmix id g = callmix id h := callmix_eq id g h (fun k hk => h1 k (by omega)) (by rw [h2])
    refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · by_cases hl : i < 19 <;> simp [FI.subst, fstep, FSt.flagsSub, hcm, hl, h1 i hi]
    all_goals simp [FI.subst, fstep, FSt.flagsSub, hcm, h2, h7, hA19, hB19, he]
  case bvsC =>
    have hA : A ≠ 0 ∧ A ≠ 12 ∧ A ≠ 13 := by simp [FI.wr] at hwA; omega
    have hB' : B ≠ 0 ∧ B ≠ 12 ∧ B ≠ 13 := by simp [FI.wr] at hwB; omega
    simp only [FI.subst, fstep, ← h6]
    by_cases hv : g.v = true
    · simp only [hv, ite_true, DEqEx, FSt.set]
      refine ⟨⟨fun i hi => ?_, h2, h3, h4, h5, by rw [← h6, hv], by simp⟩, ?_⟩
      · by_cases e0 : i = 0 <;> by_cases e13 : i = 13 <;> by_cases e12 : i = 12 <;> simp [e0, e13, e12, h1 i hi]
      · simp [hA.1, hA.2.1, hA.2.2, hB'.1, hB'.2.1, hB'.2.2, he]
    · have hv' : g.v = false := by simpa using hv
      have hv2 : h.v = false := by rw [← h6]; exact hv'
      simp only [hv', hv2, DEqEx]
      refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [h1, h2, h3, h4, h5, h7, he, *]
  case strF =>
    have hwA' : A ≠ 13 := by simpa [FI.wr] using hwA
    refine ⟨⟨fun i hi => ?_, h2, h3, h4, h5, h6, ?_⟩, ?_⟩
    · simp [FI.subst, fstep, h1 i hi]
    · simp [FI.subst, fstep, hr 13, sig, Ne.symm hwA']
    · simp [FI.subst, fstep, he]
  case minG =>
    have hA : A ≠ 12 ∧ A ≠ 13 := by simp [FI.wr] at hwA; omega
    have hB' : B ≠ 12 ∧ B ≠ 13 := by simp [FI.wr] at hwB; omega
    refine ⟨⟨fun i hi => ?_, h2, h3, h4, h5, h6, h7⟩, ?_⟩
    · by_cases e13 : i = 13 <;> by_cases e12 : i = 12 <;> simp [FI.subst, fstep, FSt.set, e13, e12, h1 i hi]
    · simp [FI.subst, fstep, FSt.set, hA.1, hA.2, hB'.1, hB'.2, he]
  all_goals (try simp only [FI.wr, beq_eq_false_iff_ne, ne_eq] at hwA hwB)
  all_goals simp +contextual [hwA, hwB, sigA, symA, symB, hsig, hcond, sym, hA0, FI.wr, FI.subst, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd, DEqEx, h2, h3, h4, h5, h6, h7]
  all_goals (try (simp +contextual [h1, he]))
  all_goals (try (intro i hi; split <;> simp [hr, h1 i hi]))
  all_goals (try (simp [hr]))
  all_goals (try (split <;> simp +contextual [h1, he]))
  all_goals (try (refine ⟨fun i hi => ?_, ?_⟩ <;> simp +contextual [h1, he, hi]))

theorem fexec_subst (A B : Nat) (hAB : B ≠ A) (w : List FI) (hwA : ∀ i ∈ w, i.wr A = false) (hwB : ∀ i ∈ w, i.wr B = false) :
    ∀ g h, DEqEx A g h → g.r A = g.r B → DEqEx A (fexec w g) (fexec (w.map (FI.subst (sig A B))) h) := by
  induction w with
  | nil => intro g h hd _; exact hd
  | cons i l ih =>
    intro g h hd he
    have hs := step_subst A B hAB i (hwA i (List.mem_cons_self ..)) (hwB i (List.mem_cons_self ..)) g h hd he
    exact ih (fun j hj => hwA j (List.mem_cons_of_mem _ hj)) (fun j hj => hwB j (List.mem_cons_of_mem _ hj)) _ _ hs.1 hs.2

/-- P3 コピーの伝播: `mov xA,xB; 窓` → `窓[A を読む所を B に]`(窓は A も B も書かない)。A だけが違う -/
theorem p3_copy (A B : Nat) (hAB : B ≠ A) (w : List FI) (hwA : ∀ i ∈ w, i.wr A = false) (hwB : ∀ i ∈ w, i.wr B = false) (f : FSt) :
    DEqEx A (fexec (FI.mov A B :: w) f) (fexec (w.map (FI.subst (sig A B))) f) := by
  simp only [fexec]
  apply fexec_subst A B hAB w hwA hwB
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro i hi; simp [fstep, FSt.set, hi]
  · simp [fstep, FSt.set, hAB]

/-- 書く側・読む側のどちらのレジスタも `σ` で置き換える -/
def FI.rename (σ : Nat → Nat) : FI → FI
  | .movz d => .movz (σ d)
  | .mov d u => .mov (σ d) (σ u)
  | .cmpR u v => .cmpR (σ u) (σ v)
  | .cmpI u n => .cmpI (σ u) n
  | .cmpAsr u v sh => .cmpAsr (σ u) (σ v) sh
  | .adds d u v => .adds (σ d) (σ u) (σ v)
  | .subs d u v => .subs (σ d) (σ u) (σ v)
  | .addsI d u n => .addsI (σ d) (σ u) n
  | .subsI d u n => .subsI (σ d) (σ u) n
  | .add d u v => .add (σ d) (σ u) (σ v)
  | .sub d u v => .sub (σ d) (σ u) (σ v)
  | .addI d u n => .addI (σ d) (σ u) n
  | .subI d u n => .subI (σ d) (σ u) n
  | .mul d u v => .mul (σ d) (σ u) (σ v)
  | .smulh d u v => .smulh (σ d) (σ u) (σ v)
  | .sdiv d u v => .sdiv (σ d) (σ u) (σ v)
  | .msub d u v w => .msub (σ d) (σ u) (σ v) (σ w)
  | .csel d u v c => .csel (σ d) (σ u) (σ v) c
  | .bc c t => .bc c t
  | .b t => .b t
  | .movi d n => .movi (σ d) n
  | .str u k => .str (σ u) k
  | .ldr d k => .ldr (σ d) k
  | .neg d u => .neg (σ d) (σ u)
  | .pld d q sz => .pld (σ d) (σ q) sz
  | .shi d u sh l => .shi (σ d) (σ u) sh l
  | .asri d u sh => .asri (σ d) (σ u) sh
  | .pldx d q r sh sz => .pldx (σ d) (σ q) (σ r) sh sz
  | .pst u q sz => .pst (σ u) (σ q) sz
  | .ccmp0 u c => .ccmp0 (σ u) c
  | .bvsC => .bvsC
  | .adrpI => .adrpI
  | .strF => .strF
  | .minG => .minG
  | .call id => .call id

/-- P4 の不変条件: A 以外は同じ、B を A の代わりに使った側は `h.r B = g.r A` -/
def Inv4 (A B : Nat) (g h : FSt) : Prop :=
  (∀ x, x ≠ A → x ≠ B → g.r x = h.r x) ∧ h.r B = g.r A ∧ g.m = h.m ∧ g.n = h.n ∧ g.z = h.z ∧ g.c = h.c ∧ g.v = h.v ∧ g.iovf = h.iovf

theorem inv4_pc {A B : Nat} {g h : FSt} (hi : Inv4 A B g h) (p q : Nat) : Inv4 A B { g with pc := p } { h with pc := q } := hi

theorem inv4_set {A B : Nat} {g h : FSt} (hi : Inv4 A B g h) (hAB : B ≠ A) (d : Nat) (hd : d ≠ B) (v v' : W) (hv : v = v') :
    Inv4 A B (g.set d v) (h.set (sig A B d) v') := by
  obtain ⟨h1, hB, h2, h3, h4, h5, h6, h7⟩ := hi
  subst hv
  refine ⟨?_, ?_, h2, h3, h4, h5, h6, h7⟩
  · intro x hx1 hx2
    by_cases e : x = d
    · subst e; simp [FSt.set, sig, hx1]
    · simp only [FSt.set, e, if_false]
      have : x ≠ sig A B d := by unfold sig; by_cases ed : d = A <;> simp [ed] <;> omega
      simp [this, h1 x hx1 hx2]
  · by_cases e : d = A
    · subst e; simp [FSt.set, sig]
    · have : B ≠ sig A B d := by unfold sig; simp [e]; omega
      simp [FSt.set, this, e, Ne.symm e, hB]

theorem inv4_sub {A B : Nat} {g h : FSt} (hi : Inv4 A B g h) (a b a' b' : W) (ha : a = a') (hb : b = b') :
    Inv4 A B (g.flagsSub a b) (h.flagsSub a' b') := by
  obtain ⟨h1, hB, h2, h3, h4, h5, h6, h7⟩ := hi
  subst ha; subst hb
  exact ⟨h1, hB, h2, rfl, rfl, rfl, rfl, h7⟩

theorem inv4_add {A B : Nat} {g h : FSt} (hi : Inv4 A B g h) (a b a' b' : W) (ha : a = a') (hb : b = b') :
    Inv4 A B (g.flagsAdd a b) (h.flagsAdd a' b') := by
  obtain ⟨h1, hB, h2, h3, h4, h5, h6, h7⟩ := hi
  subst ha; subst hb
  exact ⟨h1, hB, h2, rfl, rfl, rfl, rfl, h7⟩

theorem inv4_str {A B : Nat} {g h : FSt} (hi : Inv4 A B g h) (k : Nat) (v v' : W) (hv : v = v') :
    Inv4 A B { g with m := fun i => if i = k then v else g.m i } { h with m := fun i => if i = k then v' else h.m i } := by
  obtain ⟨h1, hB, h2, h3, h4, h5, h6, h7⟩ := hi
  subst hv
  exact ⟨h1, hB, by simp [h2], h3, h4, h5, h6, h7⟩


theorem step_rename (A B : Nat) (hAB : B ≠ A) (i : FI) (hnc : i.noext = true) (hrB : i.rd B = false) (hwB : i.wr B = false)
    (g h : FSt) (hi : Inv4 A B g h) : Inv4 A B (fstep i g) (fstep (i.rename (sig A B)) h) := by
  have hr : ∀ x, x ≠ B → g.r x = h.r (sig A B x) := by
    intro x hx; unfold sig; by_cases e : x = A
    · simp [e, hi.2.1]
    · simp [e, hi.1 x e hx]
  have hcond : ∀ c : FCond, c.holds g = c.holds h := by
    intro c; simp [FCond.holds, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2]
  have hp := inv4_pc hi (g.pc + 1) (h.pc + 1)
  cases i
  case call id => simp [FI.noext] at hnc
  case pld d q sz => simp [FI.noext] at hnc
  case pst u q sz => simp [FI.noext] at hnc
  case shi d u sh l => simp [FI.noext] at hnc
  case asri d u sh => simp [FI.noext] at hnc
  case pldx d q r sh sz => simp [FI.noext] at hnc
  case bvsC => simp [FI.noext] at hnc
  case adrpI => simp [FI.noext] at hnc
  case strF => simp [FI.noext] at hnc
  case minG => simp [FI.noext] at hnc
  all_goals (try simp only [FI.wr, FI.rd, beq_eq_false_iff_ne, ne_eq, Bool.or_eq_false_iff] at hwB hrB)
  all_goals
    simp only [fstep, FI.rename]
  · exact inv4_set hp hAB _ hwB _ _ rfl
  · exact inv4_set hp hAB _ hwB _ _ (hr _ hrB)
  · exact inv4_sub hp _ _ _ _ (hr _ hrB.1) (hr _ hrB.2)
  · exact inv4_sub hp _ _ _ _ (hr _ hrB) rfl
  · exact inv4_sub hp _ _ _ _ (hr _ hrB.1) (by rw [hr _ hrB.2])
  · exact inv4_add (inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1, hr _ hrB.2])) _ _ _ _ (hr _ hrB.1) (hr _ hrB.2)
  · exact inv4_sub (inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1, hr _ hrB.2])) _ _ _ _ (hr _ hrB.1) (hr _ hrB.2)
  · exact inv4_add (inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB])) _ _ _ _ (hr _ hrB) rfl
  · exact inv4_sub (inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB])) _ _ _ _ (hr _ hrB) rfl
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1, hr _ hrB.2])
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1, hr _ hrB.2])
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB])
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB])
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1, hr _ hrB.2])
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1, hr _ hrB.2])
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1, hr _ hrB.2])
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1.1, hr _ hrB.1.2, hr _ hrB.2])
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB.1, hr _ hrB.2, hcond])
  · by_cases hc : (‹FCond›).holds h = true <;> simp [hcond, hc] <;> exact inv4_pc hi _ _
  · exact inv4_pc hi _ _
  · exact inv4_set hp hAB _ hwB _ _ rfl
  · exact inv4_str hp _ _ _ (hr _ hrB)
  · exact inv4_set hp hAB _ hwB _ _ (congrFun hi.2.2.1 _)
  · exact inv4_set hp hAB _ hwB _ _ (by rw [hr _ hrB])
  · rename_i u c
    by_cases hc : c.holds h = true
    · simp only [hcond c, hc, ite_true]; exact inv4_sub hp _ _ _ _ rfl (hr _ hrB)
    · simp only [hcond c, hc]; exact ⟨hp.1, hp.2.1, hp.2.2.1, rfl, rfl, rfl, rfl, hp.2.2.2.2.2.2.2⟩

theorem inv4_defset {A B : Nat} (hAB : B ≠ A) (f : FSt) (v : W) : Inv4 A B (f.set A v) (f.set B v) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro x hx1 hx2; simp [FSt.set, hx1, hx2]
  · simp [FSt.set, hAB, Ne.symm hAB]

theorem step_def (A B : Nat) (hAB : B ≠ A) (i : FI) (hnc : i.noext = true) (hrA : i.rd A = false) (hwA : i.wr A = true) (f : FSt) :
    Inv4 A B (fstep i f) (fstep (i.rename (sig A B)) f) := by
  have hsig : ∀ u, u ≠ A → sig A B u = u := by intro u hu; simp [sig, hu]
  have sigA : sig A B A = B := by simp [sig]
  cases i <;> simp only [FI.wr, FI.rd, beq_eq_false_iff_ne, ne_eq, Bool.or_eq_false_iff, beq_iff_eq] at hwA hrA <;>
    try (exfalso; simp_all [FI.noext]; done)
  all_goals (try obtain rfl := hwA)
  · simp only [fstep, FI.rename, sigA]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1, hsig _ hrA.2]; exact inv4_add (inv4_defset hAB _ _) _ _ _ _ rfl rfl
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1, hsig _ hrA.2]; exact inv4_sub (inv4_defset hAB _ _) _ _ _ _ rfl rfl
  · simp only [fstep, FI.rename, sigA, hsig _ hrA]; exact inv4_add (inv4_defset hAB _ _) _ _ _ _ rfl rfl
  · simp only [fstep, FI.rename, sigA, hsig _ hrA]; exact inv4_sub (inv4_defset hAB _ _) _ _ _ _ rfl rfl
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1, hsig _ hrA.2]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1, hsig _ hrA.2]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1, hsig _ hrA.2]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1, hsig _ hrA.2]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1, hsig _ hrA.2]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1.1, hsig _ hrA.1.2, hsig _ hrA.2]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA.1, hsig _ hrA.2]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA]; exact inv4_defset hAB _ _
  · simp only [fstep, FI.rename, sigA, hsig _ hrA]; exact inv4_defset hAB _ _

theorem fexec_rename (A B : Nat) (hAB : B ≠ A) (w : List FI) (hnc : ∀ i ∈ w, i.noext = true) (hr : ∀ i ∈ w, i.rd B = false) (hw : ∀ i ∈ w, i.wr B = false) :
    ∀ g h, Inv4 A B g h → Inv4 A B (fexec w g) (fexec (w.map (FI.rename (sig A B))) h) := by
  induction w with
  | nil => intro g h hi; exact hi
  | cons i l ih =>
    intro g h hi
    exact ih (fun j hj => hnc j (List.mem_cons_of_mem _ hj)) (fun j hj => hr j (List.mem_cons_of_mem _ hj)) (fun j hj => hw j (List.mem_cons_of_mem _ hj)) _ _
      (step_rename A B hAB i (hnc i (List.mem_cons_self ..)) (hr i (List.mem_cons_self ..)) (hw i (List.mem_cons_self ..)) g h hi)

/-- P4 定義の付け替え: `A を作る命令 i0; 窓; mov xB,xA` → `B を作る i0'; 窓'`(A を B に書き換え。窓は B を読まず書かない。
i0 は A を読まない。i0 自身は B を読んでもよい)。A だけが違う -/
theorem p4_retarget (A B : Nat) (hAB : B ≠ A) (i0 : FI) (hnc0 : i0.noext = true) (hrA : i0.rd A = false) (hwA : i0.wr A = true)
    (w : List FI) (hncw : ∀ i ∈ w, i.noext = true) (hr : ∀ i ∈ w, i.rd B = false) (hw : ∀ i ∈ w, i.wr B = false) (f : FSt) :
    DEqEx A (fexec (i0 :: (w ++ [FI.mov B A])) f) (fexec ((i0 :: w).map (FI.rename (sig A B))) f) := by
  have h0 := step_def A B hAB i0 hnc0 hrA hwA f
  have h1 := fexec_rename A B hAB w hncw hr hw _ _ h0
  simp only [fexec, fexec_append, List.map_cons]
  generalize fexec w (fstep i0 f) = G at *
  generalize fexec (w.map (FI.rename (sig A B))) (fstep (i0.rename (sig A B)) f) = H at *
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := h1
  refine ⟨?_, e3, e4, e5, e6, e7, e8⟩
  intro x hx
  by_cases hxB : x = B
  · subst hxB; simp [fstep, FSt.set, e2]
  · simp [fstep, FSt.set, hxB, e1 x hx hxB]

end SirZF
