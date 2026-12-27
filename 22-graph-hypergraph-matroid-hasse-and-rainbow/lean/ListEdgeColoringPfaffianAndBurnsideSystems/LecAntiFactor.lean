import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiExponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m p : ℕ}

def fallProduct (m p : ℕ) : ZMod p :=
  ∏ j : Fin (2 * m), ((2 * m).descFactorial j.val : ZMod p)

theorem fall_nonzero [Fact p.Prime] (hp : p = 2 * m + 1) :
    fallProduct m p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ hj
  have hd : p ∣ (2 * m).descFactorial j.val := (ZMod.natCast_eq_zero_iff _ _).mp hj
  have hf : p ∣ (2 * m).factorial := by
    rw [← Nat.factorial_mul_descFactorial j.isLt.le]
    exact dvd_mul_of_dvd_right hd _
  have le := (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hf
  omega

variable (p : ℕ) (d : I m ≃ Fin (2 * m)) (σ : Equiv.Perm (I m))

theorem falling_reindex :
    (∏ i : I m, ((2 * m).descFactorial (power d σ i) : MvPolynomial (I m) (ZMod p))) =
      MvPolynomial.C (fallProduct m p) := by
  rw [fallProduct, map_prod]
  apply Fintype.prod_equiv (σ.trans d)
  intro i
  exact (map_natCast _ _).symm

def orientation (i : I m) : ZMod p := if i.2 then -1 else 1

theorem base_factor (i : I m) :
    base p i = MvPolynomial.C (orientation p i) * MvPolynomial.X (opposite m i) := by
  unfold base orientation
  split <;> simp [opposite]

def orientProduct : ZMod p :=
  ∏ a : Fin m, (-1 : ZMod p) ^ (2 * m - power d σ (a, true))

theorem orientation_product :
    (∏ i : I m, orientation p i ^ (2 * m - power d σ i)) = orientProduct p d σ := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  simp [orientation]

theorem diagonal_product :
    (∏ i, base p i ^ (2 * m - power d σ i)) =
      MvPolynomial.C (orientProduct p d σ) *
      ∏ i, MvPolynomial.X (opposite m i) ^ (2 * m - power d σ i) := by
  simp_rw [base_factor, mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, orientation_product]

theorem separated :
    coef p d σ * ∏ i, (((2 * m).descFactorial (power d σ i) : MvPolynomial (I m) (ZMod p)) *
      base p i ^ (2 * m - power d σ i)) =
    MvPolynomial.C (fallProduct m p * (((Equiv.Perm.sign σ : ℤ) : ZMod p) *
      orientProduct p d σ)) * ∏ i, MvPolynomial.X i ^ exponent d σ i := by
  rw [coef, Finset.prod_mul_distrib, falling_reindex, diagonal_product, ← move_variables,
    map_mul, map_mul, map_intCast]
  ac_rfl

end Lec.Anti
