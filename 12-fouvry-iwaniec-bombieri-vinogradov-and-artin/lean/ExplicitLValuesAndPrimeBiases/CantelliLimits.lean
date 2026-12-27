import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExplicitLValuesAndPrimeBiases.CantelliLimits

noncomputable def wins (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem lowerPolynomial (x b : ℝ) (hb : 0 ≤ b) :
    2 * b * x - b ^ 2 * x ^ 2 ≤ wins x := by
  unfold wins
  split
  · nlinarith only [sq_nonneg (b * x - 1)]
  · rename_i h
    have hx := le_of_not_gt h
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
      (by positivity))

theorem averageBound {ι : Type} (s : Finset ι) (w X : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (b : ℝ) (hb : 0 ≤ b) :
    2 * b * (∑ i ∈ s, w i * X i) - b ^ 2 * (∑ i ∈ s, w i * X i ^ 2) ≤
      ∑ i ∈ s, w i * wins (X i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  convert mul_le_mul_of_nonneg_left (lowerPolynomial (X i) b hb) (hw i hi) using 1
  ring

theorem optimalSlope (m v : ℝ) (hm : 0 < m) (hv : 0 ≤ v) :
    2 * (m / (m ^ 2 + v)) * m - (m / (m ^ 2 + v)) ^ 2 * (m ^ 2 + v) =
      m ^ 2 / (m ^ 2 + v) := by
  have he : 0 < m ^ 2 + v := by positivity
  field_simp
  ring

theorem empirical {ι : Type} (s : Finset ι) (w X : ι → ℝ) (m v : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < m) (hv : 0 ≤ v)
    (mean : ∑ i ∈ s, w i * X i = m)
    (moment : ∑ i ∈ s, w i * X i ^ 2 = m ^ 2 + v) :
    m ^ 2 / (m ^ 2 + v) ≤ ∑ i ∈ s, w i * wins (X i) := by
  have h := averageBound s w X hw (m / (m ^ 2 + v)) (by positivity)
  rwa [mean, moment, optimalSlope m v hm hv] at h

theorem logarithmicLimit (p first second : ℝ → ℝ) (m v : ℝ)
    (hm : 0 < m) (hv : 0 ≤ v)
    (h₁ : Filter.Tendsto first Filter.atTop (nhds m))
    (h₂ : Filter.Tendsto second Filter.atTop (nhds (m ^ 2 + v)))
    (hp : ∀ᶠ y in Filter.atTop, p y ≤ 1)
    (he : ∀ b : ℝ, 0 ≤ b → ∀ᶠ y in Filter.atTop,
      2 * b * first y - b ^ 2 * second y ≤ p y) :
    m ^ 2 / (m ^ 2 + v) ≤ Filter.liminf p Filter.atTop := by
  let b := m / (m ^ 2 + v)
  have ht := (h₁.const_mul (2 * b)).sub (h₂.const_mul (b ^ 2))
  have h := Filter.liminf_le_liminf (he b (by unfold b; positivity))
    ht.isBoundedUnder_ge (Filter.isBoundedUnder_of_eventually_le hp).isCoboundedUnder_ge
  rw [ht.liminf_eq] at h
  exact (optimalSlope m v hm hv).symm.le.trans h

theorem strictImprovement (m v : ℝ) (hm : 0 < m) (hv : 0 < v) :
    1 - v / m ^ 2 < m ^ 2 / (m ^ 2 + v) := by
  have hp : 0 < m ^ 2 + v := by positivity
  field_simp
  nlinarith only [sq_pos_of_pos hv]

theorem threshold (m v k : ℝ) (hm : 0 < m) (hv : 0 ≤ v) (hk : 0 < k)
    (small : k * v ≤ m ^ 2) :
    k / (k + 1) ≤ m ^ 2 / (m ^ 2 + v) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [small]

end ExplicitLValuesAndPrimeBiases.CantelliLimits
