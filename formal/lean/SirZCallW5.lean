import SirZCallW4
import SirZCallW
open SirZT SirZF SirZStkArg SirZBody

/-!
# 階乗の例で橋の前提が満たせることを示す(SirZCallW5)

`body_bridge_recR_closed` の前提のうち、配置(`hP`・`hCR`・`hinj`・`hmap`・`hG`・`hpsz`・`hE`・`hF`)と
意味(`hb`・`hterm`・`hLive`・`het`)の部分が、具体的な階乗の例(`fact 5`)で**実際に満たせる**ことを Lean で示す。
有限の `P2`(本体 ++ 詰め物 ++ `fact` の本体)を作り、`tgt f = 100 + 100 f`、生きている関数は 0 番だけ(`nf = 1`)。
-/
namespace SirZBody

def novF : AOp → SirZT.E → SirZT.E → Bool := fun _ _ _ => false
/-- 0 番は階乗、それ以外(死んだ関数)は呼びのない本体 -/
def rbodyN : Nat → Rows | 0 => rbodyF 0 | _ => .dflt (.lit 0)
def tgtN (f : Nat) : Nat := 100 + 100 * f
def arN : Nat → Nat := fun _ => 1
def eMain : SirZT.E := .call1 0 (.lit 5)
def mainC : Array I2 := compileS2 novF 0 tgtN 0 0 eMain
def fnC : Array I2 := fcodeG 1 (fBodyR novF rbodyN arN tgtN 0)
def P2N : Array I2 := mainC ++ Array.replicate (100 - mainC.size) (I2.base (I.movz 0)) ++ fnC
def K0N : Nat := 1000
def μFN : Nat → List (Option Int) → Nat := μN 1 K0N 0

theorem hb_N : ∀ f, rowsLits2 (rbodyN f) ∧ rowsArOk arN (rbodyN f) ∧ (rbodyN f).maxVar ≤ arN f := by
  intro f; cases f with
  | zero => exact rbodyF_hb arN (fun _ => rfl) 0
  | succ f => simp [rbodyN, arN, rowsLits2, rowsArOk, Rows.maxVar, E.maxVar, E.lits2, E.arOk, M]

theorem rda_N : ∀ f, RDA 0 1 (rbodyN f) = true := by
  intro f; cases f with
  | zero => decide +kernel
  | succ f => simp [rbodyN, RDA, DAb]

theorem hterm_N (Φ : Nat → List (Option Int) → Option Int) :
    ∀ f vs, TermR Φ (fun g ws => μFN g ws < μFN f vs) (envOf vs) (rbodyN f) :=
  hterm_of_RDA rbodyN 0 1 K0N rda_N Φ

theorem hLive_N : ∀ f vs, μFN f vs < K0N → f < 1 := fun f vs h => μN_live 1 K0N 0 f vs h

theorem het_N (Φ : Nat → List (Option Int) → Option Int) :
    Term Φ (fun g ws => μFN g ws < K0N) (fun _ => some 0) eMain := by
  refine ⟨trivial, ?_⟩
  intro _
  show μN 1 K0N 0 0 [sem2 Φ (fun _ => some 0) (.lit 5)] < K0N
  simp [μN, μG, sem2, K0N, clamp, M]

def pN : Array IC := (mainC.mapM toIC).getD #[]

theorem mapM_N : mainC.mapM toIC = some pN := by
  have h : (mainC.mapM toIC).isSome = true := by decide +kernel
  unfold pN
  cases hh : mainC.mapM toIC with
  | none => rw [hh] at h; simp at h
  | some x => rfl

theorem mainC_size : mainC.size = 2 := by decide +kernel
theorem fnC_size : fnC.size = 41 := by decide +kernel
theorem pN_size : pN.size = 2 := by
  have : (mainC.mapM toIC).map (·.size) = some 2 := by decide +kernel
  rw [mapM_N] at this; simpa using this

theorem pre_size : (mainC ++ Array.replicate (100 - mainC.size) (I2.base (I.movz 0))).size = 100 := by
  simp [mainC_size]

theorem hP_N : ∀ f, f < 1 → ∀ (k : Nat) (x : I2), (fcodeG (arN f) (fBodyR novF rbodyN arN tgtN f))[k]? = some x → P2N[tgtN f + k]? = some x := by
  intro f hf k x hk
  have hf0 : f = 0 := by omega
  subst hf0
  have h100 : tgtN 0 = 100 := rfl
  rw [h100]
  have hP2 : P2N = (mainC ++ Array.replicate (100 - mainC.size) (I2.base (I.movz 0))) ++ fnC ++ #[] := by
    simp [P2N]
  exact hP_of_append _ fnC #[] P2N hP2 100 pre_size.symm k x hk

theorem hG_N : ∀ (k : Nat) (x : I2), (compileS2 novF 0 tgtN 0 0 eMain)[k]? = some x → P2N[0 + k]? = some x := by
  intro k x hk
  have hk' : k < mainC.size := (Array.getElem?_eq_some_iff.mp hk).1
  unfold P2N
  rw [Nat.zero_add, Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hk']
  exact hk

theorem hE_N : Embed P2N pN := embed_of_mapM P2N mainC pN mapM_N (fun k x hk => by simpa using hG_N k x hk)
theorem hF_N : Fwd pN := fwdbC_sound pN (by decide +kernel)
theorem hpsz_N : (compileS2 novF 0 tgtN 0 0 eMain).size = pN.size := by rw [pN_size]; exact mainC_size
theorem hCR_N : ∀ f, pN.size < tgtN f := by intro f; rw [pN_size]; unfold tgtN; omega
theorem hinj_N : ∀ f g, tgtN f = tgtN g → f = g := by intro f g h; unfold tgtN at h; omega

theorem hmap_N : ∀ (j id : Nat) (t : Int), pN[j]? = some (IC.call id) → P2N[j]? = some (I2.bl t) →
    (Int.ofNat j + t).toNat = tgtN id := by
  intro j id t h1 h2
  have hj : j < 2 := by
    by_cases hh : j < 2
    · exact hh
    · rw [Array.getElem?_eq_none (by rw [pN_size]; omega)] at h1; cases h1
  have e0 : (match pN[0]? with | some (.base (.movi _ _)) => true | _ => false) = true := by decide +kernel
  have e1 : (match pN[1]? with | some (IC.call i) => decide (i = 0) | _ => false) = true := by decide +kernel
  have f1 : (match P2N[1]? with | some (I2.bl t') => decide (t' = 99) | _ => false) = true := by decide +kernel
  have hc : j = 0 ∨ j = 1 := by omega
  rcases hc with rfl | rfl
  · rw [h1] at e0; simp at e0
  · cases hh : pN[1]? with
    | none => rw [hh] at e1; simp at e1
    | some x =>
      rw [hh] at e1 h1
      injection h1 with h1'
      subst h1'
      simp at e1
      subst e1
      cases hp : P2N[1]? with
      | none => rw [hp] at h2; cases h2
      | some y =>
        rw [hp] at f1 h2
        cases h2
        simp at f1
        subst f1
        decide

/-- **階乗 `fact 5` の橋**: 配置・意味の前提はすべて具体的に満たされ、残るのは機械の前提(`LabOKC`・`DAC`・`RelX` …)だけ。
値は `encode (sem2 (PhiMR rbodyN μFN) ρ eMain)`(= `fact 5` の値)。 -/
theorem fact_bridge
    (s0 : St) (hs0 : s0.pc = 0) (hm : ∀ k < 0, s0.m k = encode ((fun _ => some (0 : Int)) k))
    (P : List Item) (hlab : LabOKC P pN) (D : List (List RL)) (hD : DAC arN pN D) (hD0 : RL.r 0 ∈ D.getD pN.size [])
    (f : FSt) (hrel : RelX s0 f) (hf0 : f.pc = 0) :
    ∃ g, HaltsK (kapPhi (PhiMR rbodyN μFN) arN) P f g ∧
      g.r 0 = encode (sem2 (PhiMR rbodyN μFN) (fun _ => some (0 : Int)) eMain) := by
  refine body_bridge_recR_closed novF rbodyN arN tgtN μFN 1 K0N hLive_N
    (by intro o l r h; simp [novF] at h) (by intro o l r h; simp [novF] at h) (by intro id; simp [arN]) P2N
    hb_N (hterm_N _) hP_N (fun _ => some 0) ?_ ?_ 0 0 eMain ?_ ?_ ?_ (het_N _) pN hE_N hF_N hG_N hpsz_N hCR_N hinj_N hmap_N
    s0 hs0 hm P hlab D hD hD0 f hrel hf0
  · intro k z hz; simp at hz; subst hz; simp [M]
  · intro k; exact ⟨0, rfl⟩
  · simp [eMain, E.lits2, E.lits, M, clamp]
  · simp [eMain, E.arOk, arN]
  · simp [eMain, E.maxVar]

/-- `fact 5` の主の本体の実 asm の項目列: `mov x0, #5 ; bl fact` -/
def PN : List Item := [.ins (emb (I.movi 0 5)), .ins (FI.call 0)]
/-- 生存解析の証明書: 呼びの手前で `x0` が生きていて、終わりでも `x0`(返値)が生きている -/
def DN : List (List RL) := [[], [RL.r 0], [RL.r 0]]

theorem labN : LabOKC PN pN := labOKbC_sound PN pN (by decide +kernel)
theorem dacN : DAC arN pN DN := dacb_sound arN pN DN (by decide +kernel)
theorem hD0N : RL.r 0 ∈ DN.getD pN.size [] := by
  have : pN.size = 2 := pN_size
  rw [this]; decide

/-- **階乗 `fact 5` の橋(機械の前提も具体化)**: 主の本体の実 asm `PN` と生存解析 `DN` が前提を満たすので、
入口が `pc = 0` なら、どんな入口の状態からでも `HaltsK (kapPhi …)` で止まり、`x0 = encode (fact 5 の値)`。 -/
theorem fact_bridge_all (s0 : St) (hs0 : s0.pc = 0) (f0 : FSt) :
    ∃ g, HaltsK (kapPhi (PhiMR rbodyN μFN) arN) PN
        { f0 with r := s0.r, m := s0.m, z := s0.z, n := s0.n, v := s0.v, iovf := s0.iovf, pc := 0 } g ∧
      g.r 0 = encode (sem2 (PhiMR rbodyN μFN) (fun _ => some (0 : Int)) eMain) :=
  fact_bridge s0 hs0 (by intro k hk; omega) PN labN DN dacN hD0N
    { f0 with r := s0.r, m := s0.m, z := s0.z, n := s0.n, v := s0.v, iovf := s0.iovf, pc := 0 }
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

end SirZBody

namespace SirZBody
/-- `fact_bridge_all` の値は実際に 120 -/
example : sem2 (PhiMR rbodyN μFN) (fun _ => some (0 : Int)) eMain = some 120 := by decide +kernel
end SirZBody
