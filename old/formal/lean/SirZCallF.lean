import SirZCallE
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# B2 の実例: 字面を引数にした呼び `movi x0,m; movi x1,n; bl f` の本体

呼びを含む本体の橋 `real_call_body_returns'` の仮定がすべて満たされる具体例。引数のレジスタが符号化された値であること(`Inv`)は
状態の述語として命令ごとに保存される。呼び先の契約は `call1_ok` の `hcall` の形で受ける。
-/
namespace SirZBody

def lit2P (m n : Int) (f : Nat) : Array IC := #[.base (I.movi 0 m), .base (I.movi 1 n), .call f]

def lit2Items (m n : Int) (f : Nat) : List Item :=
  [.ins (emb (I.movi 0 m)), .ins (emb (I.movi 1 n)), .ins (FI.call f)]

def lit2Inv (m n : Int) (c : St) : Prop :=
  (c.pc = 1 → c.r 0 = encode (some m)) ∧ (c.pc = 2 → c.r 0 = encode (some m) ∧ c.r 1 = encode (some n))

theorem lit2_lab (m n : Int) (f : Nat) : LabOKC (lit2Items m n f) (lit2P m n f) := by
  refine ⟨by simp [lit2Items, lit2P, isNL, List.filter_cons], fun j hj => ?_⟩
  have hj3 : j < 3 := by simpa [lit2P] using hj
  match j, hj3 with
  | 0, _ => simp [lit2Items, lit2P, isNL, ItemOKC, nbI, List.filter_cons]
  | 1, _ => simp [lit2Items, lit2P, isNL, ItemOKC, nbI, List.filter_cons]
  | 2, _ => simp [lit2Items, lit2P, isNL, ItemOKC, List.filter_cons]

/-- 字面を引数にした呼び `movi x0,m; movi x1,n; bl f` の本体の橋(`dacFinalb` の検査は具体の `m n f` で `decide +kernel`) -/
theorem lit2_call_returns (Φ : Nat → List (Option Int) → Option Int) (m n : Int) (hm : InR (some m)) (hn : InR (some n)) (f : Nat)
    (hdac : dacFinalb (fun _ => 2) (lit2P m n f) = true)
    (P2 : Array I2) (t : Int)
    (hP0 : P2[0]? = some (.base (I.movi 0 m))) (hP1 : P2[1]? = some (.base (I.movi 1 n))) (hP2 : P2[2]? = some (.bl t))
    (hcallee : ∀ s : St, s.pc = (Int.ofNat 2 + t).toNat → s.lr = 3 → s.r 0 = encode (some m) → s.r 1 = encode (some n) →
      ∃ s', Steps2 P2 s s' ∧ s'.pc = 3 ∧ s'.r 0 = encode (Φ f [some m, some n]) ∧ s'.m = s.m ∧
        ∀ u, Steps2 P2 s u → Steps2 P2 u s' → u.pc = 3 → u = s')
    (hS : Stable P2 3)
    (s0 : St) (hs0 : s0.pc = 0) (f0 : FSt) (hrel : RelX s0 f0) (hf0 : f0.pc = 0) :
    ∃ g, HaltsK (kapPhi Φ (fun _ => 2)) (lit2Items m n f) f0 g ∧ g.r 0 = encode (Φ f [some m, some n]) := by
  have hsz : (lit2P m n f).size = 3 := rfl
  -- 本物の実行: 2 つの `movi` のあと `bl`、呼び先が戻る
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = step2 (.base (I.movi 0 m)) s0 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = step2 (.base (I.movi 1 n)) c1 := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = step2 (.bl t) c2 := ⟨_, rfl⟩
  have e1 : c1.pc = 1 := by simp [hc1, step2, step, hs0]
  have e2 : c2.pc = 2 := by simp [hc2, step2, step, e1]
  have r1 : c1.r 0 = encode (some m) := by simp [hc1, step2, step, St.set, encode]
  have r2 : c2.r 0 = encode (some m) := by simp [hc2, step2, step, St.set, r1]
  have r2' : c2.r 1 = encode (some n) := by simp [hc2, step2, step, St.set, encode]
  have e3 : c3.pc = (Int.ofNat 2 + t).toNat := by simp [hc3, step2, e2]
  have l3 : c3.lr = 3 := by simp [hc3, step2, e2]
  obtain ⟨s', h1, hp, hr0, hmo, hav⟩ := hcallee c3 e3 l3 (by simp [hc3, step2, r2]) (by simp [hc3, step2, r2'])
  have hreal : Steps2 P2 s0 s' := by
    refine Steps2.go' (.base (I.movi 0 m)) 0 hs0 hP0 ?_
    rw [← hc1]
    refine Steps2.go' (.base (I.movi 1 n)) 1 e1 hP1 ?_
    rw [← hc2]
    refine Steps2.go' (.bl t) 2 e2 hP2 ?_
    rw [← hc3]; exact h1
  -- 契約・不変条件・埋め込み
  have hC : CallContract (lit2Inv m n) (kapPhi Φ (fun _ => 2)) P2 (lit2P m n f) := by
    refine callContract_of_hcall _ _ _ _ ?_
    intro j hj id t' hx ht s hI hpc
    have hj3 : j < 3 := by simpa [lit2P] using hj
    match j, hj3 with
    | 0, _ => simp [lit2P] at hx
    | 1, _ => simp [lit2P] at hx
    | 2, _ =>
      have hid : id = f := by simpa [lit2P] using hx.symm
      have ht' : t' = t := by
        have := hP2.symm.trans ht
        simpa using this.symm
      subst hid; subst ht'
      obtain ⟨hI1, hI2⟩ := hI
      obtain ⟨ha, hb⟩ := hI2 hpc
      obtain ⟨s'', h1', hp', hr0', hmm', hav'⟩ := hcallee (step2 (.bl t') s) (by simp [step2, hpc]) (by simp [step2, hpc])
        (by simpa [step2] using ha) (by simpa [step2] using hb)
      refine ⟨s'', h1', by simpa using hp', ?_, by simpa [step2] using hmm', hav'⟩
      rw [hr0']
      have hl : (List.range 2).map (fun k => decode (s.r k)) = [some m, some n] := by
        simp [List.range_succ, ha, hb, decode_encode _ hm, decode_encode _ hn]
      simp [kapPhi, liftF, hl]
  have hE : Embed P2 (lit2P m n f) := by
    intro j hj
    have hj3 : j < 3 := by simpa [lit2P] using hj
    match j, hj3 with
    | 0, _ => simpa [lit2P] using hP0
    | 1, _ => simpa [lit2P] using hP1
    | 2, _ => exact ⟨t, hP2⟩
  have hF : Fwd (lit2P m n f) := by
    intro j hj
    have hj3 : j < 3 := by simpa [lit2P] using hj
    match j, hj3 with
    | 0, _ => simp [lit2P]
    | 1, _ => simp [lit2P]
    | 2, _ => simp [lit2P]
  have hIB : ∀ (c : St) x, c.pc < (lit2P m n f).size → (lit2P m n f)[c.pc]? = some (IC.base x) → lit2Inv m n c →
      lit2Inv m n (step x c) := by
    intro c x hlt hq hI
    obtain ⟨hI1, hI2⟩ := hI
    have hc : c.pc < 3 := by simpa [lit2P] using hlt
    obtain ⟨k, hk⟩ : ∃ k, c.pc = k := ⟨_, rfl⟩
    rw [hk] at hq hI1 hI2
    match k, hq, hI1, hI2 with
    | 0, hq, _, _ =>
      have hx : x = I.movi 0 m := by simpa [lit2P] using hq.symm
      subst hx
      refine ⟨fun _ => by simp [step, St.set, encode], fun h => by simp [step, hk] at h⟩
    | 1, hq, hI1, _ =>
      have hx : x = I.movi 1 n := by simpa [lit2P] using hq.symm
      subst hx
      have h0 := hI1 rfl
      refine ⟨fun h => by simp [step, hk] at h, fun _ => ⟨?_, ?_⟩⟩
      · simp [step, St.set, h0]
      · simp [step, St.set, encode]
    | 2, hq, _, _ => simp [lit2P] at hq
    | k + 3, hq, _, _ => omega
  have hIC : ∀ (c c'' : St) id t', c.pc < (lit2P m n f).size → (lit2P m n f)[c.pc]? = some (IC.call id) → P2[c.pc]? = some (I2.bl t') →
      lit2Inv m n c → Path P2 (lit2P m n f).size (step2 (.bl t') c) c'' → c''.pc = c.pc + 1 → c''.r 0 = kapPhi Φ (fun _ => 2) id (liftF c) →
      c''.m = c.m → lit2Inv m n c'' := by
    intro c c'' id t' hlt hq _ hI _ hp _ _
    have hc : c.pc < 3 := by simpa [lit2P] using hlt
    obtain ⟨k, hk⟩ : ∃ k, c.pc = k := ⟨_, rfl⟩
    rw [hk] at hq hp
    match k, hq, hp with
    | 0, hq, _ => simp [lit2P] at hq
    | 1, hq, _ => simp [lit2P] at hq
    | 2, _, hp => exact ⟨fun h => by omega, fun h => by omega⟩
    | k + 3, _, _ => omega
  have hlab := lit2_lab m n f
  have hD : DAC (fun _ => 2) (lit2P m n f) (autoD (lit2P m n f)) := by
    simp only [dacFinalb, Bool.and_eq_true] at hdac
    exact dacb_sound _ _ _ hdac.1
  have hD0 : RL.r 0 ∈ (autoD (lit2P m n f)).getD (lit2P m n f).size [] := by
    simp only [dacFinalb, Bool.and_eq_true, List.contains_iff_mem] at hdac
    exact hdac.2
  have hI0 : lit2Inv m n s0 := ⟨fun h => by omega, fun h => by omega⟩
  refine real_call_body_returns' (kapPhi Φ (fun _ => 2)) (fun _ => 2) (fun _ => by omega) (kapPhi_argDepA Φ _)
    (lit2Inv m n) P2 (lit2P m n f) hE hF hC (by simpa [hsz] using hS) hIB hIC (lit2Items m n f) hlab _ hD hD0 s0 hI0 hs0
    (encode (Φ f [some m, some n])) s' ⟨hreal, by simpa [hsz] using hp, hr0⟩ f0 hrel hf0

end SirZBody
#print axioms SirZBody.lit2_call_returns

/-- 空虚さの点検: 具体の `m n f` で、`dacFinalb` の検査が実際に通る -/
example : dacFinalb (fun _ => 2) (lit2P 3 5 0) = true := by decide +kernel
/-- 負例: 呼びの後に x1(呼び先が不定にするレジスタ)を読む本体は通らない -/
example : dacFinalb (fun _ => 1) #[.call 0, .base (I.mov 0 1)] = false := by decide +kernel
/-- 正例: 呼びの後は x0 だけを読む -/
example : dacFinalb (fun _ => 1) #[.base (I.movi 0 3), .call 0, .base (I.neg 0 0)] = true := by decide +kernel
