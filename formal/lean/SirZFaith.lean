import SirZT
open SirZT

/-!
# 忠実な機械(NZCV を全部持つ)と、既存の抽象機械からの埋め込み

`DESIGN_OPT_PROOF.md` の M1。既存の `SirZT.step` は使う旗を命令ごとに抽象している(N,Z,V だけ)。
最適化(覗き穴・並べ替え)の意味保存は、旗 C も含む実機の振る舞いに対して述べる必要があるので、
ARM の NZCV を全部持つ一様な機械 `FSt`/`fstep` を定義し、
抽象機械の実行が忠実な機械の実行に写る(`Rel` を保つ)ことを示す。
-/
namespace SirZF

/-- 忠実な状態: レジスタ・枠・旗 N Z C V・pc -/
structure FSt where
  r : Nat → W
  m : Nat → W
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  pc : Nat
  iovf : Bool := false                 -- 溢れた印 `_sign_iovf`(SirZT の `St.iovf` と同じ)

def FSt.set (s : FSt) (d : Nat) (x : W) : FSt := { s with r := fun i => if i = d then x else s.r i }

/-- ARM の条件コード(全部) -/
inductive FCond | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le
  deriving DecidableEq

def FCond.holds (c : FCond) (s : FSt) : Bool :=
  match c with
  | .eq => s.z
  | .ne => !s.z
  | .cs => s.c
  | .cc => !s.c
  | .mi => s.n
  | .pl => !s.n
  | .vs => s.v
  | .vc => !s.v
  | .hi => s.c && !s.z
  | .ls => !s.c || s.z
  | .ge => s.n == s.v
  | .lt => s.n != s.v
  | .gt => !s.z && (s.n == s.v)
  | .le => s.z || (s.n != s.v)

/-- 足し算の桁上がり(C): 符号なしの和が 2^64 以上 -/
def carryAdd (a b : W) : Bool := decide (2 ^ 64 ≤ a.toNat + b.toNat)
/-- 引き算の C は「借りなし」= `a ≥ b`(符号なし) -/
def carrySub (a b : W) : Bool := !(a.ult b)

/-- `adds` の旗 -/
def FSt.flagsAdd (s : FSt) (a b : W) : FSt :=
  { s with n := (a + b).msb, z := decide (a + b = 0), c := carryAdd a b, v := a.saddOverflow b }
/-- `subs`・`cmp` の旗 -/
def FSt.flagsSub (s : FSt) (a b : W) : FSt :=
  { s with n := (a - b).msb, z := decide (a - b = 0), c := carrySub a b, v := a.ssubOverflow b }

/-- 呼びの「世界」(ヒープ・外の記憶の全体)を表す枠の番号。`m WORLD` は呼びとポインタ経由の操作だけが変える -/
def WORLD : Nat := 1000000

/-- 神託の表の置き場の底(`WORLD` より上。枠 `str`・世界 `m WORLD` はここに触れない) -/
def ORC : Nat := 4000000

/-- 呼びの引数(id・x0〜x7・世界)を 2^64 進の数字として並べた一意な番号 -/
def encO (id : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 aw : W) : Nat :=
  [a0, a1, a2, a3, a4, a5, a6, a7, aw].foldl (fun acc a => acc * 2 ^ 64 + a.toNat) id

/-- 呼びの出力のもと: 記憶の「神託の表」の、引数 x0〜x7 と世界の値で決まる番地の値。
表は記憶 `m` の一部なので、`m` が等しい 2 状態では出力も等しい。式 `E` の側(SirZSym)も同じ番地を読む項を作る -/
def callmix (id : Nat) (s : FSt) : W :=
  s.m (ORC + encO id (s.r 0) (s.r 1) (s.r 2) (s.r 3) (s.r 4) (s.r 5) (s.r 6) (s.r 7) (s.m WORLD))

inductive FI
  | movz (d : Nat)
  | mov (d s : Nat)
  | cmpR (a b : Nat)
  | cmpI (a : Nat) (n : W)
  | cmpAsr (a b sh : Nat)
  | adds (d a b : Nat)
  | subs (d a b : Nat)
  | addsI (d a : Nat) (n : W)          -- adds xd, xa, #n
  | subsI (d a : Nat) (n : W)          -- subs xd, xa, #n
  | add (d a b : Nat)                  -- add xd, xa, xb(旗は変えない)
  | sub (d a b : Nat)
  | addI (d a : Nat) (n : W)           -- add xd, xa, #n(旗は変えない)
  | subI (d a : Nat) (n : W)
  | mul (d a b : Nat)
  | smulh (d a b : Nat)
  | sdiv (d a b : Nat)
  | msub (d a b c : Nat)
  | csel (d a b : Nat) (c : FCond)
  | bc (c : FCond) (t : Nat)
  | b (t : Nat)
  | movi (d : Nat) (n : Int)
  | str (a k : Nat)
  | ldr (d k : Nat)
  | neg (d a : Nat)
  | pld (d p sz : Nat)                 -- ldr xd,[xp]: 世界の枠 `m WORLD` とアドレス xp から決まる値(sz はバイト数)
  | pst (v p sz : Nat)                 -- str xv,[xp]: 世界の枠を (世界, アドレス, 値) から決まる値に更新
  | shi (d a sh : Nat) (left : Bool)   -- lsl/lsr xd,xa,#sh(left = lsl: 2^sh 倍、lsr: 論理右シフト)
  | asri (d a sh : Nat)                -- asr xd,xa,#sh(算術右シフト。定数で割る商の並び、formal/divmagic/DivMagic.lean)
  | pldx (d p q sh sz : Nat)           -- ldr xd,[xp, xq, lsl #sh]
  | ccmp0 (a : Nat) (c : FCond)        -- ccmp xzr, xa, #1, c(c が成り立てば 0 - xa の旗、成り立たなければ NZCV = 0001)
  | bvsC                               -- b.vs 冷(冷たい道を通って 2 つ先へ。SirZT の `I.bvsC`)
  | adrpI                              -- adrp x12, _sign_iovf
  | strF                               -- str x13, [x12, :lo12:_sign_iovf]
  | minG                               -- 冷たい道の頭の最小値の見張り(SirZT の `I.minG`。x12・x13 だけを書く)
  | call (id : Nat)                    -- bl: 呼び先 id。x0〜x7 と「世界」の枠だけを読み、x0〜x18・旗・世界を決まった関数で書く(DESIGN_OPT_PROOF.md)

def fstep (i : FI) (s : FSt) : FSt :=
  let s' := { s with pc := s.pc + 1 }
  match i with
  | .movz d => s'.set d NICHE
  | .mov d a => s'.set d (s.r a)
  | .cmpR a b => s'.flagsSub (s.r a) (s.r b)
  | .cmpI a n => s'.flagsSub (s.r a) n
  | .cmpAsr a b sh => s'.flagsSub (s.r a) ((s.r b).sshiftRight sh)
  | .adds d a b => (s'.set d (s.r a + s.r b)).flagsAdd (s.r a) (s.r b)
  | .subs d a b => (s'.set d (s.r a - s.r b)).flagsSub (s.r a) (s.r b)
  | .addsI d a n => (s'.set d (s.r a + n)).flagsAdd (s.r a) n
  | .subsI d a n => (s'.set d (s.r a - n)).flagsSub (s.r a) n
  | .add d a b => s'.set d (s.r a + s.r b)
  | .sub d a b => s'.set d (s.r a - s.r b)
  | .addI d a n => s'.set d (s.r a + n)
  | .subI d a n => s'.set d (s.r a - n)
  | .mul d a b => s'.set d (s.r a * s.r b)
  | .smulh d a b => s'.set d (smulh (s.r a) (s.r b))
  | .sdiv d a b => s'.set d (sdivW (s.r a) (s.r b))
  | .msub d a b c => s'.set d (s.r c - s.r a * s.r b)
  | .csel d a b c => s'.set d (if c.holds s then s.r a else s.r b)
  | .bc c t => if c.holds s then { s with pc := s.pc + t } else s'
  | .b t => { s with pc := s.pc + t }
  | .movi d n => s'.set d (BitVec.ofInt 64 n)
  | .str a k => { s' with m := fun i => if i = k then s.r a else s.m i }
  | .ldr d k => s'.set d (s.m k)
  | .neg d a => s'.set d (0 - s.r a)
  | .pld d p sz => s'.set d (s.m WORLD * BitVec.ofNat 64 37 + s.r p * BitVec.ofNat 64 41 + BitVec.ofNat 64 sz)
  | .pst v p sz => { s' with m := fun k => if k = WORLD then s.m WORLD * BitVec.ofNat 64 43 + s.r p * BitVec.ofNat 64 47 + s.r v * BitVec.ofNat 64 53 + BitVec.ofNat 64 sz else s.m k }
  | .shi d a sh left => s'.set d (if left then s.r a * BitVec.ofNat 64 (2 ^ sh) else s.r a >>> sh)
  | .asri d a sh => s'.set d ((s.r a).sshiftRight sh)
  | .pldx d p q sh sz => s'.set d (s.m WORLD * BitVec.ofNat 64 37 + (s.r p + s.r q * BitVec.ofNat 64 (2 ^ sh)) * BitVec.ofNat 64 41 + BitVec.ofNat 64 sz)
  | .ccmp0 a c => if c.holds s then s'.flagsSub 0 (s.r a) else { s' with n := false, z := false, c := false, v := true }
  | .bvsC => if s.v then { ((s.set 12 IOVF).set 13 (BitVec.ofInt 64 1)).set 0 NICHE with iovf := true, pc := s.pc + 2 } else s'
  | .adrpI => s'.set 12 IOVF
  | .strF => { s' with iovf := s.r 13 != 0 }
  | .minG => (s'.set 12 MG12).set 13 MG13
  | .call id =>
    let t : FSt := { s' with r := fun x => if x < 19 then callmix id s + BitVec.ofNat 64 x else s.r x }
    ({ t with m := fun k => if k = WORLD then callmix id s * BitVec.ofNat 64 31 + 1 else s.m k }).flagsSub 0 0

inductive FSteps (p : Array FI) : FSt → FSt → Prop
  | refl (s) : FSteps p s s
  | step (s s2) (h : s.pc < p.size) : FSteps p (fstep p[s.pc] s) s2 → FSteps p s s2

/-! ## 抽象機械からの埋め込み -/

def embC : Cond → FCond
  | .ne => .ne | .eq => .eq | .vs => .vs | .lt => .lt | .ge => .ge | .gt => .gt | .le => .le

def emb : I → FI
  | .movz d => .movz d
  | .mov d a => .mov d a
  | .cmpR a b => .cmpR a b
  | .cmpI a n => .cmpI a (immW n)
  | .cmpAsr a b sh => .cmpAsr a b sh
  | .adds d a b => .adds d a b
  | .subs d a b => .subs d a b
  | .mul d a b => .mul d a b
  | .smulh d a b => .smulh d a b
  | .sdiv d a b => .sdiv d a b
  | .msub d a b c => .msub d a b c
  | .csel d a b c => .csel d a b (embC c)
  | .bc c t => .bc (embC c) t
  | .b t => .b t
  | .movi d n => .movi d n
  | .str a k => .str a k
  | .ldr d k => .ldr d k
  | .neg d a => .neg d a
  | .ccmpVc a => .ccmp0 a .vc
  | .ccmpEq a => .ccmp0 a .eq
  | .bvsC => .bvsC
  | .adrpI => .adrpI
  | .strF => .strF
  | .minG => .minG

/-- 抽象状態と忠実な状態の対応(`C` は抽象側に無いので自由。溢れた印 `iovf` も一致させる) -/
def Rel (s : St) (f : FSt) : Prop :=
  s.r = f.r ∧ s.m = f.m ∧ s.z = f.z ∧ s.n = f.n ∧ s.v = f.v ∧ s.pc = f.pc ∧ s.iovf = f.iovf

theorem embC_holds (c : Cond) (s : St) (f : FSt) (h : Rel s f) : (embC c).holds f = c.holds s := by
  obtain ⟨_, _, hz, hn, hv, _⟩ := h
  cases c <;> simp [embC, FCond.holds, Cond.holds, hz, hn, hv]

theorem sub_zero_iff (a b : W) : decide (a - b = 0) = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · have : a - b ≠ 0 := fun e => h (by bv_omega)
    simp [h]; exact this

theorem step_sim (i : I) (s : St) (f : FSt) (h : Rel s f) : Rel (step i s) (fstep (emb i) f) := by
  have hc := fun c => embC_holds c s f h
  obtain ⟨hr, hm, hz, hn, hv, hp, hi⟩ := h
  cases i <;> simp only [step, fstep, emb, St.set, FSt.set, St.flagsSub, FSt.flagsSub, FSt.flagsAdd, cmpV, Rel, hr, hm, hz, hn, hv, hp, hi, hc, sub_zero_iff, FCond.holds] <;> try simp
  all_goals (split <;> simp_all [FCond.holds])

/-- 抽象機械の実行は、埋め込んだ忠実な機械の実行に写る -/
theorem steps_sim (p : Array I) (s s2 : St) (h : Steps p s s2) :
    ∀ f, Rel s f → ∃ f2, FSteps (p.map emb) f f2 ∧ Rel s2 f2 := by
  induction h with
  | refl s => intro f hf; exact ⟨f, FSteps.refl _, hf⟩
  | step s s3 hp _ ih =>
    intro f hf
    obtain ⟨f2, h2, hr⟩ := ih (fstep (emb p[s.pc]) f) (step_sim _ s f hf)
    have hpc : f.pc < (p.map emb).size := by rw [← hf.2.2.2.2.2.1]; simpa using hp
    refine ⟨f2, FSteps.step f f2 hpc ?_, hr⟩
    have : (p.map emb)[f.pc] = emb p[s.pc] := by
      have e : s.pc = f.pc := hf.2.2.2.2.2.1
      simp only [Array.getElem_map]; congr 2; exact e.symm
    rw [this]; exact h2

/-! ## 旗 C の意味(新しい命令・条件の根拠) -/

theorem cmp_hs (f : FSt) (a b : W) : (FCond.cs).holds (f.flagsSub a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [FCond.holds, FSt.flagsSub, carrySub, BitVec.ult]
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

theorem cmp_hi (f : FSt) (a b : W) : (FCond.hi).holds (f.flagsSub a b) = decide (b.toNat < a.toNat) := by
  simp only [FCond.holds, FSt.flagsSub, carrySub, BitVec.ult]
  have h1 : (a - b = 0) ↔ a.toNat = b.toNat := by
    constructor
    · intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_sub] at this; omega
    · intro e; have : a = b := BitVec.eq_of_toNat_eq e; simp [this]
  by_cases h : a.toNat < b.toNat
  · have : ¬ (a - b = 0) := fun e => by have := h1.mp e; omega
    simp [h]
    omega
  · by_cases h2 : a - b = 0
    · have := h1.mp h2; simp [h, h2]; omega
    · have := mt h1.mpr h2
      have h2' : ¬ (a - b = 0#64) := h2
      simp [h, h2']
      omega

theorem cmp_lt (f : FSt) (a b : W) : (FCond.lt).holds (f.flagsSub a b) = decide (a.toInt < b.toInt) := by
  simp only [FCond.holds, FSt.flagsSub]
  exact flag_lt a b

theorem cmp_eq (f : FSt) (a b : W) : (FCond.eq).holds (f.flagsSub a b) = decide (a = b) := by
  simp [FCond.holds, FSt.flagsSub]
  constructor
  · intro e; bv_omega
  · intro e; simp [e]

end SirZF

