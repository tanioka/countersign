import SirZFaith
open SirZAsm SirZF

/-!
# 覗き穴の窓の意味保存(M3 の第一段)

`sign_peep.py` の置き換えの窓を、忠実な機械 `FSt`(`SirZFaith.lean`)の上で証明する。
窓は分岐を含まない一続きの命令列(`fexec`)。最適化は命令の個数(= pc)を変えるので、
「同じ」は pc 以外が等しいこと(`DEq`)で言う。レジスタ a だけが違ってよい場合は `DEqEx a`。
a が後で読まれないこと(`_dead_after`)は M2(基本ブロックと生存解析)で扱い、ここでは
「a 以外が等しい」までを示す。
-/
namespace SirZF

/-- pc 以外が等しい -/
def DEq (f g : FSt) : Prop := f.r = g.r ∧ f.m = g.m ∧ f.n = g.n ∧ f.z = g.z ∧ f.c = g.c ∧ f.v = g.v
/-- レジスタ a と pc 以外が等しい -/
def DEqEx (a : Nat) (f g : FSt) : Prop :=
  (∀ i, i ≠ a → f.r i = g.r i) ∧ f.m = g.m ∧ f.n = g.n ∧ f.z = g.z ∧ f.c = g.c ∧ f.v = g.v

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

/-- 窓に入れてよい命令: 分岐でも `str` でもない -/
def FI.plain : FI → Bool
  | .bc _ _ => false
  | .b _ => false
  | .str _ _ => false
  | _ => true

theorem fstep_r_frame (i : FI) (f : FSt) (d : Nat) (h : i.wr d = false) : (fstep i f).r d = f.r d := by
  cases i <;> simp_all [FI.wr, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]
  all_goals (try (intro e; exact absurd e.symm ‹_›))
  all_goals (try (split <;> simp_all))

theorem fstep_m_frame (i : FI) (f : FSt) (h : i.plain = true) : (fstep i f).m = f.m := by
  cases i <;> simp_all [FI.plain, fstep, FSt.set, FSt.flagsSub, FSt.flagsAdd]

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
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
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
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  funext i
  simp only [FSt.set, h2, h1]
  simp

/-- P5: `mov xA,xA` は消せる -/
theorem p5_selfmov (A : Nat) (f : FSt) : DEq (fstep (.mov A A) f) f := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  funext i
  by_cases e : i = A <;> simp [fstep, FSt.set, e]

end SirZF
