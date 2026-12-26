import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SamplingLimits

theorem bins {ι : Type} (s : Finset ι) (u : ι → ℝ) :
    (∑ i ∈ s, u i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, u i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) u

theorem sampleBudget (k : ℕ) (hk : 2 ≤ k) :
    2+3*k ≤ 4*k := by omega

theorem spacingThreshold (k d : ℝ) (hk : 2 ≤ k) (hd : 1/3 ≤ d) :
    k ≤ (4*k-2)*d := by
  nlinarith

theorem sixthPower (d : ℝ) :
    (10*d < 3 ↔ d < 3/10) := by constructor <;> intro h <;> linarith

theorem blockGrid (q r : ℝ) (hq : 0 ≤ q) (h : q ≤ r) :
    q^2 ≤ q*r := by nlinarith

theorem blockDecay (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    r/(1+r/q^2)^2 ≤ q^2 := by
  rw [div_le_iff₀ (by positivity)]
  have t : 0 ≤ r/q^2 := by positivity
  calc
    _ = q^2*(r/q^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem mellinBudget (q X H t : ℝ) (hx : 0 < X)
    (h : q*X ≤ H) (ht : q*t*H ≤ 2*X) (hh : 0 ≤ H) :
    q*(X^2+t*H^2) ≤ 3*H*X := by
  have a := mul_le_mul_of_nonneg_right h hx.le
  have b := mul_le_mul_of_nonneg_right ht hh
  linarith

theorem irrationalBarrier (q m t : ℝ) (hq : 0 < q)
    (h : 1 ≤ q^2*t) :
    2*m ≤ q*(1+t*m^2) := by
  have b := mul_le_mul_of_nonneg_right h (sq_nonneg m)
  apply le_of_mul_le_mul_left _ hq
  nlinarith [sq_nonneg (q-m)]

theorem residualPower (A p : ℝ) (ha : 2 < A) (hp : p < 4) :
    (1-A/2)*(4-p) < 0 :=
  mul_neg_of_neg_of_pos (by linarith) (by linarith)

end SamplingLimits
#print axioms SamplingLimits.bins
#print axioms SamplingLimits.sampleBudget
#print axioms SamplingLimits.spacingThreshold
#print axioms SamplingLimits.sixthPower
#print axioms SamplingLimits.blockGrid
#print axioms SamplingLimits.blockDecay
#print axioms SamplingLimits.mellinBudget
#print axioms SamplingLimits.irrationalBarrier
#print axioms SamplingLimits.residualPower
