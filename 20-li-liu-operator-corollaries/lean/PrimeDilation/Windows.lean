module
public import PrimeDilation.Grid
@[expose] public section
namespace PrimeDilation

/-- Dyadic dissection of an increment, summed over starting points. -/
theorem mean_charge {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) {B : ℝ} (h : ∀ j ∈ t, ∑ i ∈ s, f i j ≤ B) :
    (∑ i ∈ s, ∑ j ∈ t, f i j) ≤ t.card*B := by
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

theorem annulus {y z : ℝ} (hy : 0 ≤ y) (hz : y ≤ z) :
    2*y-z ≤ y ∧ z-2*z ≤ y := by constructor <;> linarith

theorem short_square {x y m : ℝ} (hm : m ≤ y) :
    x+m+(y-m) = x+y ∧ x+y-2*(y-y/4) = x-y/2 ∧ x+m ≤ x+y := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- A single small parameter dominates the polynomial losses from both
the inverse theorem and summation by parts. -/
theorem inverse_margin {y l : ℝ}
    (hl : 0 < l) (small : 20*l < y-1/3) :
    1/3+2*l < y ∧ 1/3+2*l/3+l < y ∧
    1-y/2+2*l < 1-l ∧ 3*y/4+2*l < y-l ∧ 2*l < y ∧
    1-(y-1/3)/2 < 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith


theorem small_modulus {y l : ℝ} (hl : 0 < l) (small : 20*l < y) :
    1-y/2+6*l ≤ 1-l ∧ 3*y/4+3*l < y-l := by
  constructor <;> linarith

/-- The square of the transform error is paid on blocks of length Y.
Each bad target is charged on a set of centers of measure comparable to Y. -/
theorem center_average {y d k errors : ℝ} (hd : 0 < d) (hk : 0 < k)
    (bessel : errors+y ≤ max (1-d+y) (1+(2*(y-k)+y-2*y))) :
    errors ≤ 1-min d (2*k) ∧ errors < 1 := by
  have ha := min_le_left d (2*k)
  have hb := min_le_right d (2*k)
  rcases le_max_iff.mp bessel with h|h <;> constructor <;> linarith

theorem short_interval {errors γ c : ℝ} (h : errors ≤ 1-c) (long : 1-c < γ) :
    errors-γ ≤ -(γ-1+c) ∧ errors < γ := by constructor <;> linarith

theorem square_root_gate {y M : ℝ}
    (major : 1+M < 2*y) (minor : 2*y-M < 2*y) : 1/2 < y := by linarith

theorem fixed_center {y : ℝ} (h : y ≤ 1/2) :
    2*y ≤ 1 ∧ 3*y ≤ 1+y := by constructor <;> linarith

#print axioms mean_charge
#print axioms annulus
#print axioms short_square
#print axioms inverse_margin
#print axioms small_modulus
#print axioms center_average
#print axioms short_interval
#print axioms square_root_gate
#print axioms fixed_center
end PrimeDilation
