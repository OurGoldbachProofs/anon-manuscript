import KugaSatakeCliffordLifting.KscPlane
import KugaSatakeCliffordLifting.KscSpin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}

variable (p : Plane Q)

theorem jU : (bivector p).val * ι Q p.u = -ι Q p.v := by
  rw [bivector, pairVal, ι_mul_ι_mul_ι, p.perp.polar_eq_zero, p.unitU]
  simp

theorem uJ : ι Q p.u * (bivector p).val = ι Q p.v := by
  rw [bivector, pairVal, ← mul_assoc, ι_sq_scalar, p.unitU, map_one, one_mul]

theorem jV : (bivector p).val * ι Q p.v = ι Q p.u := by
  rw [bivector, pairVal, mul_assoc, ι_sq_scalar, p.unitV, map_one, mul_one]

theorem vJ : ι Q p.v * (bivector p).val = -ι Q p.u := by
  rw [bivector, pairVal, ← mul_assoc, ι_mul_ι_mul_ι, p.perp.symm.polar_eq_zero, p.unitV]
  simp

theorem jFixed (w : V) (hu : Q.IsOrtho p.u w) (hv : Q.IsOrtho p.v w) :
    (bivector p).val * ι Q w = ι Q w * (bivector p).val := by
  rw [bivector, pairVal, mul_assoc, ι_mul_ι_comm_of_isOrtho hv, mul_neg,
    ← mul_assoc, ι_mul_ι_comm_of_isOrtho hu, neg_mul, neg_neg, mul_assoc]

variable [FiniteDimensional K V] [Invertible (2 : K)] (c s : K) (h : c^2+s^2=1)
include h

theorem rotorConjugation (w : V) :
    ι Q (rho Q (circle p c s h) w) =
      (rotor p c s).val * ι Q w * (rotor p c (-s)).val := by
  rw [rhoConj, ← rotorReverse]
  rfl

theorem doubleFirst :
    rho Q (circle p c s h) p.u = (c^2-s^2) • p.u - (2*c*s) • p.v := by
  apply faithful Q
  rw [rotorConjugation]
  simp only [rotor, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, jU, uJ, vJ,
    neg_mul, map_sub, map_smul]
  module

theorem doubleSecond :
    rho Q (circle p c s h) p.v = (2*c*s) • p.u + (c^2-s^2) • p.v := by
  apply faithful Q
  rw [rotorConjugation]
  simp only [rotor, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, jV, vJ, uJ,
    map_add, map_smul]
  module

theorem fixedPerp (w : V) (hu : Q.IsOrtho p.u w) (hv : Q.IsOrtho p.v w) :
    rho Q (circle p c s h) w = w := by
  apply faithful Q
  have hc : (rotor p c s).val * ι Q w = ι Q w * (rotor p c s).val := by
    simp only [rotor, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, jFixed p w hu hv]
  rw [rotorConjugation, hc, mul_assoc, ← Subalgebra.coe_mul, rotorInverse p c s h,
    Subalgebra.coe_one, mul_one]

theorem doubleEigen (i : K) (hi : i*i = -1) :
    rho Q (circle p c s h) (p.u + i • p.v) = (c+i*s)^2 • (p.u + i • p.v) := by
  rw [map_add, map_smul, doubleFirst, doubleSecond,
    show (c+i*s)^2 = c^2-s^2+i*(2*c*s) by linear_combination s^2*hi]
  simp only [add_smul, smul_add, smul_smul]
  rw [add_mul _ _ i, show i*(2*c*s)*i = -(2*c*s) by rw [mul_right_comm, hi, neg_one_mul]]
  module

end KugaSatakeCliffordLifting
