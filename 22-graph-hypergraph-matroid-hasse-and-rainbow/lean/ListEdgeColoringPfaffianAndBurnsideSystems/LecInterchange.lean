import ListEdgeColoringPfaffianAndBurnsideSystems.LecGlynn
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Minus

theorem transpose_coeff {I E R : Type} [CommRing R] (P : MvPolynomial I (MvPolynomial E R))
    (d : I →₀ ℕ) (e : E →₀ ℕ) :
    (P.coeff d).coeff e = (((MvPolynomial.commAlgEquiv R I E) P).coeff e).coeff d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add a b ha hb => simp [ha, hb, -MvPolynomial.coeff_monomial]
  | monomial u r =>
    induction r using MvPolynomial.induction_on' with
    | add a b ha hb => simp [ha, hb, -MvPolynomial.coeff_monomial]
    | monomial v a =>
      have he : MvPolynomial.commAlgEquiv R I E
          (MvPolynomial.monomial u (MvPolynomial.monomial v a)) =
          MvPolynomial.monomial v (MvPolynomial.monomial u a) := by
        simp [MvPolynomial.commAlgEquiv, MvPolynomial.monomial]
      rw [he]
      by_cases hu : u = d <;> by_cases hv : v = e <;>
        simp [MvPolynomial.coeff_monomial, hu, hv]

end Minus

end Lec
