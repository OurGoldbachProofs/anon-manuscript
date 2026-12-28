import ZariskiCancellationCharZeroDimThree.ZczKNumerator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

theorem chain (D : Vec k R) (g : P k →ₐ[k] R) (p : P k) :
    D (g p) = ∑ i : Fin 4, g (MvPolynomial.pderiv i p) * D (g (MvPolynomial.X i)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, D.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p j hp =>
    simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite g,
      add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, Finset.mul_sum, mul_assoc]

theorem chain_ev (D : Vec k (A k)) (p : P k) :
    D (ev k p) = ev k (MvPolynomial.pderiv 0 p)*D (x k) +
      (ev k (MvPolynomial.pderiv 1 p)*D (y k) +
      (ev k (MvPolynomial.pderiv 2 p)*D (t k) + ev k (MvPolynomial.pderiv 3 p)*D (w k))) := by
  rw [chain D (ev k)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, evX]
  rfl

end

end ZariskiCancellationCharZeroDimThree.Cubic
