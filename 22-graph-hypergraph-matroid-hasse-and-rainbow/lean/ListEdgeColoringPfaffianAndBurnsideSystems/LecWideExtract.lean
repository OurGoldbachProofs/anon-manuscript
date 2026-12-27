import ListEdgeColoringPfaffianAndBurnsideSystems.LecWidePowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Wide

variable {m r p : ℕ}

theorem one_coeff (hp : p = 2 * m + r + 1) (ho : Odd p)
    (d : Anti.I m ≃ Fin (2 * m)) (σ : Equiv.Perm (Anti.I m)) :
    (coef r p d σ * ∏ i, (((p - 1).descFactorial (Anti.power d σ i) :
      MvPolynomial (Anti.I m) (R m r p)) * base r p i ^ (p - 1 - Anti.power d σ i))).coeff
        (Glynn.target (Anti.I m) p) =
      MvPolynomial.C (fallProduct m p * Anti.term d σ) * ∏ a, B m r p a ^ (p + r) := by
  have hlt : 2 * m < p := by omega
  rw [separated, MvPolynomial.coeff_C_mul, exponent_coeff d σ hlt, Anti.term]
  split
  next h =>
    rw [mul_one, collect d σ hp h, same_sign d σ hlt ho]
    rfl
  rw [mul_zero, mul_zero, map_zero, zero_mul]

theorem extracted [Fact p.Prime] (hp : p = 2 * m + r + 1) (ho : Odd p)
    (d : Anti.I m ≃ Fin (2 * m)) :
    ∃ c : ZMod p, c ≠ 0 ∧
    (∑ σ, coef r p d σ * ∏ i, (((p - 1).descFactorial (Anti.power d σ i) :
      MvPolynomial (Anti.I m) (R m r p)) * base r p i ^ (p - 1 - Anti.power d σ i))).coeff
        (Glynn.target (Anti.I m) p) =
      MvPolynomial.C c * ∏ a, B m r p a ^ (p + r) := by
  have hlt : 2 * m < p := by omega
  refine ⟨fallProduct m p * ∑ σ, Anti.term d σ, mul_ne_zero (fall_nonzero hlt) ?_, ?_⟩
  · rw [Anti.anti_nonzero_iff]
    rw [Nat.odd_iff] at ho
    omega
  rw [MvPolynomial.coeff_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => one_coeff hp ho d σ

end Lec.Wide
