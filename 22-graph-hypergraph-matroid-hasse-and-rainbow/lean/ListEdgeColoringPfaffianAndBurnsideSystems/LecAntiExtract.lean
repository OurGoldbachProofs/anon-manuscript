import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiFactor
import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m p : ℕ}

theorem one_coefficient (hp : p = 2 * m + 1) (d : I m ≃ Fin (2 * m))
    (σ : Equiv.Perm (I m)) :
    (coef p d σ * ∏ i, (((2 * m).descFactorial (power d σ i) : MvPolynomial (I m) (ZMod p)) *
      base p i ^ (2 * m - power d σ i))).coeff (Glynn.target (I m) p) =
      fallProduct m p * term d σ := by
  rw [separated, MvPolynomial.coeff_C_mul, exponent_coeff d σ hp, term]
  split
  · rw [mul_one]
    rfl
  rw [mul_zero, mul_zero]

theorem extract_eq (hp : p = 2 * m + 1) (d : I m ≃ Fin (2 * m)) :
    (∑ σ, coef p d σ * ∏ i, (((2 * m).descFactorial (power d σ i) :
      MvPolynomial (I m) (ZMod p)) * base p i ^ (2 * m - power d σ i))).coeff
        (Glynn.target (I m) p) =
      fallProduct m p * ((m.factorial : ZMod p) * 2 ^ m * basic p d) := by
  rw [MvPolynomial.coeff_sum, ← anti_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => one_coefficient hp d σ

theorem extracted [Fact p.Prime] (hp : p = 2 * m + 1) (d : I m ≃ Fin (2 * m)) :
    (∑ σ, coef p d σ * ∏ i, (((2 * m).descFactorial (power d σ i) :
      MvPolynomial (I m) (ZMod p)) * base p i ^ (2 * m - power d σ i))).coeff
        (Glynn.target (I m) p) ≠ 0 := by
  rw [extract_eq hp, ← anti_sum]
  exact mul_ne_zero (fall_nonzero hp) (anti_nonzero hp d)

end Lec.Anti
