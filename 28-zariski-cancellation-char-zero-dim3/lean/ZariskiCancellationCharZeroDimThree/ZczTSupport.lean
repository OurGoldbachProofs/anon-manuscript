import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import ZariskiCancellationCharZeroDimThree.ZczLAffine
import Mathlib.Algebra.MvPolynomial.Supported

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Rees

noncomputable section

variable {k σ : Type} [Field k] [CharZero k]

/-- If all transverse partials vanish, a polynomial is univariate in the
remaining axis. This coefficient argument uses characteristic zero. -/
theorem axis_polynomial (p : MvPolynomial σ k) (i : σ)
    (h : ∀ j, j ≠ i → MvPolynomial.pderiv j p = 0) :
    ∃ q : Polynomial k, Polynomial.aeval (MvPolynomial.X i) q = p := by
  have hp : p ∈ MvPolynomial.supported k ({i} : Set σ) := by
    apply MvPolynomial.mem_supported.mpr
    intro j hj
    obtain ⟨d, hd, hj'⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp hj
    have hd' := MvPolynomial.mem_support_iff.mp hd
    have hj0 := Finsupp.mem_support_iff.mp hj'
    by_contra he
    exact (mul_ne_zero hd' (Nat.cast_ne_zero.mpr hj0)) (pderiv_zero_coeff hj0 (h j he))
  rw [MvPolynomial.supported, Set.image_singleton, Algebra.adjoin_singleton_eq_range_aeval] at hp
  exact hp

end

end ZariskiCancellationCharZeroDimThree.Rees
