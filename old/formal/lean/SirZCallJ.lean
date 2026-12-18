import SirZCallI
open SirZAsm SirZF SirZStkArg SirZBody

/-! ## ⚠ 空虚な形(使わない)
このファイルの `hP : ∀ f …` の形の補題は、前提 `hP : ∀ f …`(全ての関数番号 `f` で本体が `tgt f` 番地にある)と `tgt` の単射性を併せると、有限の `P2` では同時に満たせず、**結論が空虚**になる(2026-12-08 に発見)。
修理済みの形は `SirZCallV`・`SirZCallY`(`f < nf` に限る)と、その実例 `SirZCallW5`〜`W10`(`fact_bridge_all`・`rec_real_chk`・`rec_real_chk2`)。
この定理を新しい橋の証明に使わないこと(個々の段の補題は正しく、使ってよい)。`DESIGN_OPT_PROOF.md` の「欠陥の発見(2026-12-08)」を参照。 -/

/-!
# 呼び先が `fcode`(呼びの無い関数)のときの、`hsite` の呼び先の項(`Path` の形)

`hcall_leaf` の `Path` 版。呼びの位置 `j` の `bl t`(飛び先は `tgt f`)で入り、`fcode` を走り、`j+1` に戻る。
走りは `fcode` の範囲の中だけなので、その外の番地 `pn`(本体の終わり)を踏まない最初に着く道になる(配置の仮定: `pn < tgt f`)。
-/
namespace SirZBody

theorem callee_leaf_path (nov : AOp → SirZAsm.E → SirZAsm.E → Bool)
    (hnov : ∀ o l r, nov o l r = true → ∀ ρ a b, sem ρ l = some a → sem ρ r = some b → ∃ z, arithInt o a b = some z)
    (body : Nat → SirZAsm.E) (ar tgt : Nat → Nat) (P2 : Array I2)
    (hb : ∀ f, (body f).lits ∧ (body f).maxVar ≤ ar f)
    (hP : ∀ f k x, (fcode nov (ar f) (body f))[k]? = some x → P2[tgt f + k]? = some x)
    (pn : Nat) (hgt : ∀ f, pn < tgt f)
    (f : Nat) (vs : List (Option Int)) (hlen : vs.length = ar f) (hall : ∀ v ∈ vs, ∃ z, v = some z)
    (hin : ∀ v ∈ vs, InR v) (s : St) (j : Nat) (t : Int) (hjt : (Int.ofNat j + t).toNat = tgt f) (hpc : s.pc = j)
    (hreg : ∀ k, k < ar f → s.r k = encode (vs.getD k none)) :
    ∃ s'', Path P2 pn (step2 (.bl t) s) s'' ∧ s''.pc = j + 1 ∧ s''.r 0 = encode (leafΦ body f vs) ∧ s''.m = s.m := by
  have hvs' : ∀ k, ∃ z, envOf vs k = some z := by
    intro k; unfold envOf
    cases h : vs[k]? with
    | none => exact ⟨0, rfl⟩
    | some v => cases v with
      | none => exact ⟨0, rfl⟩
      | some z => exact ⟨z, rfl⟩
  have h1pc : (step2 (.bl t) s).pc = tgt f := by show (Int.ofNat s.pc + t).toNat = tgt f; rw [hpc]; exact hjt
  have h1lr : (step2 (.bl t) s).lr = j + 1 := by simp [step2, hpc]
  obtain ⟨s', hp, hpc', hr0, hm, hl, hk⟩ := fcode_path nov hnov (envOf vs) (envOf_inR_gen vs hin) hvs' (ar f) (body f)
    (hb f).1 (hb f).2 P2 (tgt f) (hP f) pn (Or.inl (hgt f)) (step2 (.bl t) s) h1pc (by
      intro k hk
      have hk' : k < vs.length := by omega
      obtain ⟨z, hz⟩ := hall vs[k] (List.getElem_mem hk')
      have : envOf vs k = vs[k] := by simp [envOf, List.getElem?_eq_getElem hk', hz]
      rw [this]
      have hg : vs.getD k none = vs[k] := by simp [List.getD, hk']
      have := hreg k hk
      rw [hg] at this
      simpa [step2] using this)
  refine ⟨s', hp, by rw [hpc', h1lr], ?_, ?_⟩
  · rw [hr0]; rfl
  · rw [hm]; simp [step2]

end SirZBody
