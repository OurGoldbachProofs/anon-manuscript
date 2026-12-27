import SerreUniformity.CosetTrace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.ShortWitness

open CosetTrace

/-- Discriminants and bad radical are in natural logarithms. -/
structure Cost where
  field : ℝ
  radical : ℝ
  degree : ℕ
  avoid : ℕ

noncomputable def different (c : Cost) (m : ℕ) : ℝ :=
  m*c.field + ((m : ℝ)-1)*c.radical + m*c.degree*Real.log m

noncomputable def gm (disc : ℝ) (r k : ℕ) : ℝ :=
  (43/40)*disc + Real.sqrt (2*(r:ℝ)*k*Real.log (r*k:ℝ)) + 2*r + 15

noncomputable def radius (c : Cost) (m : ℕ) := gm (different c m) m c.avoid

noncomputable def traceLimit (c : Cost) := max (2*radius c 12) (radius c 24)

theorem gmMono {d e : ℝ} {r s k : ℕ}
    (hd : d ≤ e) (hr : 1 ≤ r) (hrs : r ≤ s) : gm d r k ≤ gm e s k := by
  unfold gm
  by_cases h : k = 0
  · subst k
    simp only [Nat.cast_zero, mul_zero]
    have hh : (r : ℝ) ≤ s := by exact_mod_cast hrs
    linarith
  have hle : (r:ℝ)*k ≤ (s:ℝ)*k := by gcongr
  have hpos : (1:ℝ) ≤ (r:ℝ)*k := by
    exact_mod_cast Nat.mul_pos hr (Nat.pos_of_ne_zero h)
  have hlog := Real.log_nonneg hpos
  have hm := Real.log_le_log (by linarith : 0 < (r:ℝ)*k) hle
  gcongr

theorem differentMono {c : Cost} (hf : 0 ≤ c.field) (hb : 0 ≤ c.radical)
    {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) : different c r ≤ different c s := by
  have ho : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hlog := Real.log_nonneg ho
  unfold different
  gcongr

/-- The local different estimate, before a monotone enlargement of the degree. -/
structure FieldData (c : Cost) (m : ℕ) where
  n : ℕ
  ratio : ℕ
  disc : ℝ
  one : 1 ≤ ratio
  centralizer : ratio ≤ n
  capDegree : n ≤ m
  localCost : disc ≤ different c n

/-- Counts are for one class. The height of a prime is the square root
of its absolute norm. The omitted places include all places above the level. -/
def ShortChebotarev {P : Type*} (weight : P → ℝ)
    (cls : P → Prop) (disc : ℝ) (r : ℕ) : Prop :=
  ∀ k : ℕ, ∃ t : Finset P, k < t.card ∧ ∀ v ∈ t, cls v ∧ weight v ≤ gm disc r k

theorem outsideBad {P : Type*} [DecidableEq P] {w : P → ℝ} {cls : P → Prop}
    {c : Cost} {m : ℕ} (f : FieldData c m) (hf : 0 ≤ c.field) (hb : 0 ≤ c.radical)
    (hgm : ShortChebotarev w cls f.disc f.ratio)
    (bad : Finset P) (hc : bad.card ≤ c.avoid) :
    ∃ v, v ∉ bad ∧ cls v ∧ w v ≤ radius c m := by
  obtain ⟨t,ht,hg⟩ := hgm c.avoid
  have hn : ¬t ⊆ bad := fun h => (not_lt_of_ge (le_trans (Finset.card_le_card h) hc)) ht
  obtain ⟨v,hv,hnv⟩ := Finset.not_subset.mp hn
  have hq := differentMono hf hb (le_trans f.one f.centralizer) f.capDegree
  exact ⟨v,hnv,(hg v hv).1, le_trans (hg v hv).2
    (gmMono (le_trans f.localCost hq) f.one (le_trans f.centralizer f.capDegree))⟩

theorem hasseTransfer {p a : ℕ} {c : Cost} {w : ℝ}
    (hodd : p%2 = 1) (ha : 0 < a) (hd : p ∣ a) (hH : (a:ℝ) ≤ 2*w)
    (kind : TraceParity) (he : kind = .even → a%2 = 0)
    (hw : w ≤ radius c (cap kind)) : (p : ℝ) ≤ traceLimit c := by
  cases kind
  · change w ≤ radius c 12 at hw
    have hl : (p:ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd ha hd
    exact le_trans (by linarith : (p:ℝ) ≤ 2*radius c 12) (le_max_left _ _)
  · change w ≤ radius c 24 at hw
    have hl : 2*(p:ℝ) ≤ a := by exact_mod_cast doubleDivisor hodd hd (he rfl) ha
    exact le_trans (by linarith : (p:ℝ) ≤ radius c 24) (le_max_right _ _)

theorem cosetElimination {P : Type*} [DecidableEq P] {w : P → ℝ}
    {cls : P → Prop} {c : Cost} {p : ℕ} (hp : p%2 = 1)
    (hf : 0 ≤ c.field) (hb : 0 ≤ c.radical) (par : TraceParity)
    (f : FieldData c (cap par)) (bad : Finset P) (hbad : bad.card ≤ c.avoid)
    (gmInput : ShortChebotarev w cls f.disc f.ratio)
    (a : P → ℕ) (hasse : ∀ v ∉ bad, (a v:ℝ) ≤ 2*w v)
    (leading : ∀ v ∉ bad, cls v → 0 < a v)
    (parity : ∀ v ∉ bad, cls v → par = .even → a v % 2 = 0)
    (outer : ∀ v ∉ bad, cls v → p ∣ a v) : (p:ℝ) ≤ traceLimit c := by
  obtain ⟨v,hv,cv,bv⟩ := outsideBad f hf hb gmInput bad hbad
  exact hasseTransfer hp (leading v hv cv) (outer v hv cv) (hasse v hv)
    par (parity v hv cv) bv

/-- Invert a linear plus logarithmic estimate with a tangent at t. -/
theorem invertLog {x a b c t : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 ≤ b)
    (ht : a*b < t) (h : x ≤ a*(c + b*Real.log x)) :
    x ≤ a*t*(c + b*(Real.log t - 1))/(t-a*b) := by
  have ht' := lt_of_le_of_lt (mul_nonneg ha.le hb) ht
  have hl := Real.log_le_sub_one_of_pos (div_pos hx ht')
  rw [Real.log_div hx.ne' ht'.ne'] at hl
  have h1 := (le_div_iff₀ ht').mp (show Real.log x - Real.log t + 1 ≤ x/t by linarith)
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le hb),
    mul_le_mul_of_nonneg_right h ht'.le]

end SerreUniformity.ShortWitness

#print axioms SerreUniformity.ShortWitness.gmMono
#print axioms SerreUniformity.ShortWitness.differentMono
#print axioms SerreUniformity.ShortWitness.outsideBad
#print axioms SerreUniformity.ShortWitness.hasseTransfer
#print axioms SerreUniformity.ShortWitness.cosetElimination
#print axioms SerreUniformity.ShortWitness.invertLog
