import ZariskiCancellationCharZeroDimThree.ZczLAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {k σ : Type} [Field k] [CharZero k]

theorem euler_coeff (p : MvPolynomial σ k) (i : σ) (m : σ →₀ ℕ) :
    (MvPolynomial.X i * MvPolynomial.pderiv i p).coeff m = p.coeff m * (m i : k) := by
  classical
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff]
  by_cases h : m i = 0
  · simp [h]
  rw [ite_eq_left h, MvPolynomial.coeff_pderiv, Finsupp.sub_add_single_one_cancel h,
    ← Nat.cast_add_one, Finsupp.tsub_apply, Finsupp.single_eq_same,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]

theorem homogeneous_axis (p : MvPolynomial σ k) (i : σ) (n : ℕ)
    (hp : ∀ j, j ≠ i → MvPolynomial.pderiv j p = 0)
    (he : MvPolynomial.X i * MvPolynomial.pderiv i p = (n : MvPolynomial σ k)*p) :
    p = MvPolynomial.C (p.coeff (Finsupp.single i n))*MvPolynomial.X i^n := by
  classical
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
  split
  · rename_i hm
    rw [hm,mul_one]
  · rename_i hm
    rw [mul_zero]
    by_contra hn
    apply hm
    ext j
    by_cases hj : j = i
    · subst j
      rw [Finsupp.single_eq_same]
      have h := euler_coeff p i m
      rw [he, ← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul, mul_comm] at h
      exact Nat.cast_injective (R := k) (mul_left_cancel₀ hn h)
    · rw [Finsupp.single_eq_of_ne hj]
      by_contra hh
      exact (mul_ne_zero hn (Nat.cast_ne_zero.mpr (Ne.symm hh))) (pderiv_zero_coeff (Ne.symm hh) (hp j hj))

end

end ZariskiCancellationCharZeroDimThree.Cubic
