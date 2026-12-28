import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k]

/-- A Bézout calculation for the plane curve zⁿ + t + tᵐ = 0. The exponents
are written as successors twice to keep the divided differences polynomial. -/
theorem gupta_ramification (n m : ℕ) (z t : Polynomial k)
    (h : z ^ (n + 2) + t + t ^ (m + 2) = 0) :
    z ^ (n + 1) ∣ Polynomial.C ((↑(m + 2) : k) - 1) * Polynomial.derivative t := by
  let M : Polynomial k := Polynomial.C (↑(m + 2) : k)
  let N : Polynomial k := Polynomial.C (↑(n + 2) : k)
  let D := Polynomial.derivative t
  let E := Polynomial.derivative z
  let A := 1 - M - M * t ^ (m + 1)
  have hd : N * z ^ (n + 1) * E + D + M * t ^ (m + 1) * D = 0 := by
    have hd' := congrArg Polynomial.derivative h
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, map_zero] at hd'
    exact hd'
  refine ⟨N * E * A + M ^ 2 * t ^ m * z * D, ?_⟩
  rw [Polynomial.C_sub, Polynomial.C_1]
  change (M - 1) * D = _
  calc
    _ = z ^ (n + 1) * (N * E * A + M ^ 2 * t ^ m * z * D) -
        (N * z ^ (n + 1) * E + D + M * t ^ (m + 1) * D) * A -
          M ^ 2 * t ^ m * (z ^ (n + 2) + t + t ^ (m + 2)) * D := by
      dsimp only [A]
      ring
    _ = _ := by rw [hd, h, zero_mul, sub_zero, mul_zero, zero_mul, sub_zero]

/-- For a nonconstant t the degrees satisfy the exact top-weight balance. -/
theorem gupta_curve_balance (n m : ℕ) (z t : Polynomial k)
    (h : z ^ (n + 2) + t + t ^ (m + 2) = 0) (ht : 0 < t.natDegree) :
    (n + 2) * z.natDegree = (m + 2) * t.natDegree := by
  have hlt : t.natDegree < (t ^ (m + 2)).natDegree := by
    rw [Polynomial.natDegree_pow]
    simpa using (Nat.mul_lt_mul_of_pos_right (show 1 < m + 2 by omega) ht)
  rw [add_assoc, ← eq_neg_iff_add_eq_zero] at h
  rw [← Polynomial.natDegree_pow, h, Polynomial.natDegree_neg,
    Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_pow]

end ZariskiCancellationCharZeroDimThree
