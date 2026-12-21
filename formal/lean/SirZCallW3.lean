import SirZCallW2
open SirZT SirZF SirZStkArg SirZBody

/-!
# 橋の前提 `Embed`・`Fwd` の判定器(SirZCallW3)

`body_bridge_*` の前提 `Embed P2 p`(`IC` 列 `p` が `I2` 列 `P2` に埋まる)と `Fwd p`(分岐は前向きで本体の中)を、
`decide +kernel` で検査できる判定器にする。
-/
namespace SirZBody

theorem list_mapM_toIC (l : List I2) : ∀ (q : List IC), l.mapM toIC = some q →
    l.length = q.length ∧ ∀ j (h1 : j < l.length) (h2 : j < q.length), toIC l[j] = some q[j] := by
  induction l with
  | nil => intro q h; simp [List.mapM_nil] at h; subst h; simp
  | cons x xs ih =>
    intro q h
    simp only [List.mapM_cons] at h
    cases hx : toIC x with
    | none => rw [hx] at h; simp at h
    | some y =>
      rw [hx] at h
      cases hxs : xs.mapM toIC with
      | none => rw [hxs] at h; simp at h
      | some ys =>
        rw [hxs] at h
        simp at h
        subst h
        obtain ⟨hl, hj⟩ := ih ys hxs
        refine ⟨by simp [hl], ?_⟩
        intro j h1 h2
        cases j with
        | zero => simpa using hx
        | succ j => simpa using hj j (by simpa using h1) (by simpa using h2)

/-- 本体の出力 `c`(`I2` 列)を `toIC` で写した `p` は、`c` が `P2` の先頭に載っていれば `Embed P2 p` -/
theorem embed_of_mapM (P2 c : Array I2) (p : Array IC) (h : c.mapM toIC = some p)
    (hG : ∀ (k : Nat) (x : I2), c[k]? = some x → P2[k]? = some x) : Embed P2 p := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases hq : c.toList.mapM toIC with
  | none => rw [hq] at h; simp at h
  | some q =>
    rw [hq] at h
    simp at h
    subst h
    obtain ⟨hl, hj⟩ := list_mapM_toIC c.toList q hq
    intro j hj'
    have hjq : j < q.length := by simpa using hj'
    have hjc : j < c.toList.length := by omega
    have e := hj j hjc hjq
    have hc : c.toList[j] = c[j]'(by simpa using hjc) := by simp
    rw [hc] at e
    have hpj : (q.toArray)[j] = q[j] := by simp
    rw [hpj]
    have hcj : c[j]? = some (c[j]'(by simpa using hjc)) := by simp
    have hP := hG j _ hcj
    cases hq' : c[j]'(by simpa using hjc) with
    | base i =>
      rw [hq'] at e hP
      simp [toIC] at e
      rw [← e]; exact hP
    | bl t =>
      rw [hq'] at e hP
      simp [toIC] at e
      rw [← e]; exact ⟨t, hP⟩
    | _ => rw [hq'] at e; simp [toIC] at e

def fwdAt (p : Array IC) (j : Nat) : Bool :=
  match p[j]? with
  | some (.base (.bc _ t)) => decide (1 ≤ t ∧ j + t ≤ p.size)
  | some (.base (.b t)) => decide (1 ≤ t ∧ j + t ≤ p.size)
  | some (.base .bvsC) => decide (j + 2 ≤ p.size)
  | _ => true

def fwdbC (p : Array IC) : Bool := (List.range p.size).all (fwdAt p)

theorem fwdbC_sound (p : Array IC) (h : fwdbC p = true) : Fwd p := by
  intro j hj
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have e : p[j]? = some p[j] := by simp [hj]
  unfold fwdAt at h1
  rw [e] at h1
  cases hp : p[j] with
  | call id => simp
  | base i =>
    rw [hp] at h1
    cases i <;> simp_all
end SirZBody
