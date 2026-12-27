import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideExponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Wide

variable {m r p : ℕ}

def fallProduct (m p : ℕ) : ZMod p :=
  ∏ j : Fin (2 * m), ((p - 1).descFactorial j.val : ZMod p)

theorem fall_nonzero [Fact p.Prime] (hp : 2 * m < p) :
    fallProduct m p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ hj
  have hd : p ∣ (p - 1).descFactorial j.val := (ZMod.natCast_eq_zero_iff _ _).mp hj
  have hf : p ∣ (p - 1).factorial := by
    rw [← Nat.factorial_mul_descFactorial (show j.val ≤ p - 1 by omega)]
    exact dvd_mul_of_dvd_right hd _
  have le := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hf
  omega

variable (r p : ℕ) (d : Anti.I m ≃ Fin (2 * m)) (σ : Equiv.Perm (Anti.I m))

theorem falling_reindex :
    (∏ i : Anti.I m, ((p - 1).descFactorial (Anti.power d σ i) :
      MvPolynomial (Anti.I m) (R m r p))) =
      MvPolynomial.C (MvPolynomial.C (fallProduct m p)) := by
  rw [fallProduct, map_prod, map_prod]
  apply Fintype.prod_equiv (σ.trans d)
  intro i
  rw [map_natCast, map_natCast]
  rfl

theorem base_factor (i : Anti.I m) :
    base r p i = MvPolynomial.C (B m r p i.1 * MvPolynomial.C (Anti.orientation p i)) *
      MvPolynomial.X (Anti.opposite m i) := by
  unfold base Anti.orientation
  split <;> simp only [map_mul, map_neg, map_one] <;> rfl

def factors : R m r p := ∏ i, B m r p i.1 ^ (p - 1 - Anti.power d σ i)

def orientProduct : ZMod p :=
  ∏ i : Anti.I m, Anti.orientation p i ^ (p - 1 - Anti.power d σ i)

theorem diagonal_product :
    (∏ i, base r p i ^ (p - 1 - Anti.power d σ i)) =
      MvPolynomial.C (factors r p d σ * MvPolynomial.C (orientProduct p d σ)) *
      ∏ i, MvPolynomial.X (Anti.opposite m i) ^ (p - 1 - Anti.power d σ i) := by
  simp_rw [base_factor, mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod]
  simp_rw [mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod]
  rfl

theorem rearrange {K : Type} [CommMonoid K] (a b c d e f : K) :
    a * b * (c * (d * e * f)) = c * (a * e) * d * (b * f) := by ac_rfl

theorem separated :
    coef r p d σ * ∏ i, (((p - 1).descFactorial (Anti.power d σ i) :
      MvPolynomial (Anti.I m) (R m r p)) * base r p i ^ (p - 1 - Anti.power d σ i)) =
    MvPolynomial.C (MvPolynomial.C (fallProduct m p * (((Equiv.Perm.sign σ : ℤ) : ZMod p) *
      orientProduct p d σ)) * factors r p d σ) *
        ∏ i, MvPolynomial.X i ^ exponent d σ p i := by
  rw [coef, Finset.prod_mul_distrib, falling_reindex, diagonal_product, ← move_variables]
  simp only [map_mul, map_intCast]
  exact rearrange _ _ _ _ _ _

end Lec.Wide
