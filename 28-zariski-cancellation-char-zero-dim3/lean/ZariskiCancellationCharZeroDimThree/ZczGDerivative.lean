import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {p : ℕ} [CharP k p]

theorem gupta_frobenius_derivative (p : ℕ) [CharP k p] (q : Polynomial k) :
    Polynomial.derivative (q ^ p) = 0 := by
  rw [Polynomial.derivative_pow, CharP.cast_eq_zero k p, map_zero, zero_mul, zero_mul]

/-- On a putative section of the line polynomial the derivative of t must be one. -/
theorem gupta_t_derivative (q t : Polynomial k) (h : q ^ p + t = Polynomial.X) :
    Polynomial.derivative t = 1 := by
  have e := congrArg Polynomial.derivative h
  rwa [Polynomial.derivative_add, gupta_frobenius_derivative, zero_add,
    Polynomial.derivative_X] at e

theorem gupta_positive_degree (t : Polynomial k) (ht : Polynomial.derivative t = 1) :
    0 < t.natDegree := by
  apply Nat.pos_of_ne_zero
  intro he
  rw [Polynomial.eq_C_of_natDegree_eq_zero he, Polynomial.derivative_C] at ht
  exact zero_ne_one ht

/-- Inseparability gives the upper bound in a hypothetical section. -/
theorem gupta_section_bound (q t : Polynomial k) (h : q ^ p + t = Polynomial.X) :
    p * q.natDegree ≤ t.natDegree := by
  have ht := gupta_positive_degree t (gupta_t_derivative q t h)
  have hd := Polynomial.natDegree_sub_le (Polynomial.X : Polynomial k) t
  rwa [← eq_sub_of_add_eq h, Polynomial.natDegree_pow, Polynomial.natDegree_X,
    max_eq_right ht] at hd

end ZariskiCancellationCharZeroDimThree
