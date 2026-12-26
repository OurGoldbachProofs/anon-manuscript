import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace WindowOscillation

/-- A step of the two-polynomial recursion, in real and imaginary coordinates. -/
theorem rotation (a b x y : ℝ) (h : a^2+b^2=1) :
    (a*x-b*y)^2+(b*x+a*y)^2=x^2+y^2 := by
  linear_combination (x^2+y^2)*h

theorem doubled (p q r s a b : ℝ) (h : a^2+b^2=1) :
    (p+(a*r-b*s))^2+(q+(b*r+a*s))^2+
    (p-(a*r-b*s))^2+(q-(b*r+a*s))^2 =
    2*(p^2+q^2+r^2+s^2) := by
  linear_combination 2 * rotation a b r s h

def stage (z : ℕ → ℂ) : ℕ → ℂ × ℂ
  | 0 => (1,1)
  | k+1 =>
    let v := stage z k
    (v.1+z k*v.2, v.1-z k*v.2)

theorem energy (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1) (n : ℕ) :
    ‖(stage z n).1‖^2+‖(stage z n).2‖^2=2*(2:ℝ)^n := by
  induction n with
  | zero => norm_num [stage]
  | succ k ih =>
    rw [stage]
    dsimp only
    rw [parallelogram_law_with_norm ℝ, norm_mul, hz, one_mul, pow_succ (2:ℝ) k]
    linarith

theorem uniformBound (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ = 1) (n : ℕ) :
    ‖(stage z n).1‖^2 ≤ 2*(2:ℝ)^n := by
  rw [← energy z hz n]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem sampleThreshold (m L c w : ℝ) (hm : 0 < m)
    (hw : 0 < w) (hL : 0 < L)
    (h : m*c^2 < L^2*w^2) :
    c < L*w/Real.sqrt m := by
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hm)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, Real.sq_sqrt hm.le, mul_pow]
  simpa [mul_comm] using h

theorem samplingBudget (s : Finset ℕ) (v : ℕ → ℝ) (c L : ℝ)
    (hv : ∀ n ∈ s, c^2 ≤ (v n)^2) (h : ∑ n ∈ s, (v n)^2 ≤ L^2) :
    s.card*c^2 ≤ L^2 := by
  have hh := Finset.sum_le_sum hv
  simpa using hh.trans h

end WindowOscillation

#print axioms WindowOscillation.rotation
#print axioms WindowOscillation.doubled
#print axioms WindowOscillation.energy
#print axioms WindowOscillation.uniformBound
#print axioms WindowOscillation.sampleThreshold
#print axioms WindowOscillation.samplingBudget
