import SolvableDescentAndGrunwaldSystems.SdgLaurent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! A point indicator tests systems that need not be affine in any variable. -/
variable {K I : Type} [Field K] [Fintype K]

noncomputable def zeroTest (f : MvPolynomial I K) :=
  1 - f ^ (Fintype.card K - 1)

theorem zeroTest_fiber (x : I → K) (f : MvPolynomial I K) :
    MvPolynomial.eval x (zeroTest f) ≠ 0 ↔ MvPolynomial.eval x f = 0 := by
  rw [zeroTest,map_sub,map_one,map_pow]
  constructor
  · exact fun h => by_contradiction fun he => h (sub_eq_zero.mpr
      (FiniteField.pow_card_sub_one_eq_one _ he).symm)
  · intro h
    have ho : 1 < Fintype.card K := Fintype.one_lt_card
    rw [h,zero_pow (by omega : Fintype.card K - 1 ≠ 0),sub_zero]
    exact one_ne_zero

theorem test_degree (f : MvPolynomial I K) (i : I) :
    (zeroTest f).degreeOf i ≤ (Fintype.card K - 1) * f.degreeOf i := by
  apply (MvPolynomial.degreeOf_sub_le i _ _).trans
  rw [MvPolynomial.degreeOf_one, max_eq_right (Nat.zero_le _)]
  exact MvPolynomial.degreeOf_pow_le _ _ _

end SolvableDescentAndGrunwaldSystems
