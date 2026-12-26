import ExactOddAsymptotic.Char5.QuinticEnergy
import ExactOddAsymptotic.Char5.QuinticWindow
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Char5.QuinticReduction

variable {ι : Type*}

/-- Contributions of types carrying a small factor, after multiplying out the square. -/
theorem erase_union (n v d : Int) (s : Finset ι) (y : ι → Int) (f : ι → ℝ)
    (cut : 7*d < 13*(n-2*v)) (range_lt : ∀ i ∈ s, y i < v)
    (small : ∀ i ∈ s, d+2*y i < n → f i = 0)
    (shift : ∀ i ∈ s, y i < v → 10*(v-y i) < 3*(n-y i-v) → f i = 0) :
    ∑ i ∈ s, f i = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases QuinticWindow.split_union n v (y i) d cut with h | h
  · exact shift i hi (range_lt i hi) h
  · exact small i hi h

/-- Residual of the two free additive functions in the plain Möbius range. -/
theorem centered (u v c m b : ℝ) :
    (u-b)*(v-b) - (c-b)*(v-b) - (u-c)*(m-b) = (u-c)*(v-m) := by
  ring

theorem low_cancel (u v c b : ℝ) :
    (u-b)*(v-b) - (c-b)*(v-b) - (u-c)*(v-b) = 0 := by ring

/-- A finite version of the free-kernel reduction. Both orientations are
already included in the signed entries. -/
theorem envelope (s : Finset ι) (u v change weight majorant : ι → ℝ)
    (prime c d : ℝ)
    (initial : prime = ∑ i ∈ s, u i * v i * weight i)
    (zeroth : ∑ i ∈ s, weight i = 0)
    (first : ∑ i ∈ s, (u i + v i) * weight i = 0)
    (free : ∑ i ∈ s, change i * weight i = 0)
    (bound : ∀ i ∈ s, |weight i| ≤ majorant i) :
    |prime| ≤ ∑ i ∈ s, |u i * v i - c * (u i + v i) + d - change i| * majorant i := by
  let k (i : ι) := u i * v i - c * (u i + v i) + d - change i
  have hinv : prime = ∑ i ∈ s, k i * weight i := by
    simp only [k, sub_mul, add_mul, mul_assoc]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, mul_zero, sub_zero, add_zero, zeroth, free]
    simp only [add_mul] at first
    rw [first, mul_zero, sub_zero, initial]
    simp only [mul_assoc]
  rw [hinv]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound i hi) (abs_nonneg _)

end ExactOddAsymptotic.Char5.QuinticReduction
