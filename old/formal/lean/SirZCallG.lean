import SirZCallE
open SirZAsm SirZF SirZStkArg SirZBody

/-!
# B2 の一般の呼び点: 引数を作るコードの `CompOk` の結論から、呼びの位置の `Inv` を作る

呼びの位置 `j` に着く実行は、入口から最初に着く状態と、その後に戻って来た状態(出口の一意性 `Path.det`)に分かれる。
引数を作るコード(`CompOk` の結論: 位置 `j` に着いて引数のレジスタが符号化された値)がある実行と、最初に着く状態は同じなので、
`StableR`(位置 `j` に戻って来ても引数のレジスタは変わらない)の下で、到達可能な呼びの位置のすべての状態で引数のレジスタが符号化された値になる。
-/
namespace SirZBody

/-- 位置 `j` に戻って来ても、レジスタ `x0〜x(K-1)` は変わらない -/
def StableR (P2 : Array I2) (j K : Nat) : Prop :=
  ∀ u v : St, Steps2 P2 u v → u.pc = j → v.pc = j → ∀ k, k < K → v.r k = u.r k

theorem reach_args_at_site {P2 : Array I2} {s0 : St} {j K : Nat} {vals : Nat → SirZAsm.W}
    (hargs : ∃ sa, Steps2 P2 s0 sa ∧ sa.pc = j ∧ ∀ k, k < K → sa.r k = vals k) (hSt : StableR P2 j K) :
    ∀ c, Steps2 P2 s0 c → c.pc = j → ∀ k, k < K → c.r k = vals k := by
  intro c hc hcj k hk
  obtain ⟨sa, hsa, hsaj, hsav⟩ := hargs
  obtain ⟨sf, hpf, hsf, hfa⟩ := steps2_first_hit hsa hsaj
  obtain ⟨cf, hpc, hcf, hfc⟩ := steps2_first_hit hc hcj
  have heq : sf = cf := hpf.det hsf hpc hcf
  subst heq
  rw [hSt sf c hfc hsf hcj k hk, ← hSt sf sa hfa hsf hsaj k hk, hsav k hk]


/-- 呼び点ごとの仮定から、到達可能な状態を `Inv` とする `CallContract`(神託は `kapPhi`)を作る -/
theorem callContract_reach (Φ : Nat → List (Option Int) → Option Int) (ar : Nat → Nat)
    (P2 : Array I2) (p : Array IC) (s0 : St)
    (hsite : ∀ j (h : j < p.size) id t, p[j] = .call id → P2[j]? = some (.bl t) →
      ∃ vs : List (Option Int), vs.length = ar id ∧ (∀ v ∈ vs, InR v) ∧
        (∃ sa, Steps2 P2 s0 sa ∧ sa.pc = j ∧ ∀ k, k < ar id → sa.r k = encode (vs.getD k none)) ∧
        StableR P2 j (ar id) ∧
        ∀ s : St, s.pc = j → (∀ k, k < ar id → s.r k = encode (vs.getD k none)) →
          ∃ s'', Steps2 P2 (step2 (.bl t) s) s'' ∧ s''.pc = j + 1 ∧ s''.r 0 = encode (Φ id vs) ∧
            s''.m = s.m ∧ ∀ u, Steps2 P2 (step2 (.bl t) s) u → Steps2 P2 u s'' → u.pc = p.size → u = s'') :
    CallContract (fun c => Steps2 P2 s0 c) (kapPhi Φ ar) P2 p := by
  apply callContract_of_hcall
  intro j h id t hx ht s hI hpc
  obtain ⟨vs, hlen, hR, hargs, hSt, hcal⟩ := hsite j h id t hx ht
  have hv := reach_args_at_site (vals := fun k => encode (vs.getD k none)) hargs hSt s hI hpc
  obtain ⟨s'', h1, h2, h3, h4, h5⟩ := hcal s hpc hv
  refine ⟨s'', h1, h2, ?_, h4, h5⟩
  rw [h3]
  unfold kapPhi
  congr 1
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    have hkv : k < vs.length := hk1
    have hk : k < ar id := by omega
    have : (liftF s).r k = s.r k := rfl
    rw [this, hv k hk]
    have hg : vs.getD k none = vs[k] := by simp [List.getD, hkv]
    rw [hg, decode_encode _ (hR _ (List.getElem_mem hkv))]

end SirZBody
