import ZariskiCancellationCharZeroDimThree.ZczGRamification

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] [CharZero k]

/-- A polynomial curve in the zero fiber must be constant in the t-direction.
The argument works for all exponents at least two. -/
theorem gupta_char_zero_rigidity (n m : ℕ) (z t : Polynomial k)
    (h : z ^ (n + 2) + t + t ^ (m + 2) = 0) : t.natDegree = 0 := by
  by_contra ht
  have ht' := Nat.pos_of_ne_zero ht
  have hc : (↑(m + 2) : k) - 1 ≠ 0 := by
    rw [sub_ne_zero, ← Nat.cast_one (R := k), Ne, Nat.cast_inj]
    omega
  have hd : Polynomial.derivative t ≠ 0 := Polynomial.derivative_eq_zero.not.mpr ht
  have hu := Polynomial.natDegree_le_of_dvd (gupta_ramification n m z t h)
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hd)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc),
    Polynomial.natDegree_derivative] at hu
  have he := gupta_curve_balance n m z t h ht'
  rw [Nat.add_mul, Nat.add_mul m] at he
  rw [Nat.add_mul, one_mul] at hu
  omega

/-- The whole plane curve is rigid against polynomial parametrizations.
This directly excludes lifting the positive-characteristic line construction. -/
theorem gupta_char_zero_constants (n m : ℕ) (z t : Polynomial k)
    (h : z ^ (n + 2) + t + t ^ (m + 2) = 0) :
    z.natDegree = 0 ∧ t.natDegree = 0 := by
  have ht := gupta_char_zero_rigidity n m z t h
  refine ⟨?_, ht⟩
  rw [add_assoc, ← eq_neg_iff_add_eq_zero] at h
  have he := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_neg] at he
  have hl := Polynomial.natDegree_add_le t (t ^ (m + 2))
  rw [Polynomial.natDegree_pow, ht, mul_zero, max_self, ← he] at hl
  exact (Nat.eq_zero_of_le_zero hl |> Nat.mul_eq_zero.mp).resolve_left (by omega)

end ZariskiCancellationCharZeroDimThree
