import ZariskiCancellationCharZeroDimThree.ZczRTransition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

theorem res_high_identity (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k)
    (v : Fin 4 → R)
    (h : MvPolynomial.aeval v (resEquation d (m + 1) (resNormal d G)) = 0) :
    let q := Polynomial.aeval (v 0) d
    q * (q ^ m * v 1 - MvPolynomial.aeval ![v 0,v 2,v 3] G) = v 2 := by
  rw [res_equation_iff, res_eval_normal, pow_succ', mul_assoc] at h
  dsimp only
  rw [mul_sub, h, add_sub_cancel_right]

theorem res_raise_valid (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k)
    (v : Fin 4 → R)
    (h : MvPolynomial.aeval v (resEquation d m (resNext d G)) = 0) :
    MvPolynomial.aeval (resRaise d G v) (resEquation d (m + 1) (resNormal d G)) = 0 := by
  rw [res_equation_iff, res_eval_next] at h
  rw [res_equation_iff, res_eval_normal, pow_succ', mul_assoc]
  change Polynomial.aeval (v 0) d * (Polynomial.aeval (v 0) d ^ m * v 1) = _
  rw [h, mul_add]
  rfl

theorem res_lower_valid (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k)
    (v : Fin 4 → R)
    (h : MvPolynomial.aeval v (resEquation d (m + 1) (resNormal d G)) = 0) :
    MvPolynomial.aeval (resLower d m G v) (resEquation d m (resNext d G)) = 0 := by
  have he := res_high_identity d m G v h
  rw [res_equation_iff, res_eval_next]
  let q := Polynomial.aeval (v 0) d
  let z := q ^ m * v 1 - MvPolynomial.aeval ![v 0,v 2,v 3] G
  let r := MvPolynomial.aeval ![v 0,0,v 3] G
  change q ^ m * v 1 = z + r - r + MvPolynomial.aeval ![v 0,q * (z + r - r),v 3] G
  rw [add_sub_cancel_right, show q * z = v 2 from he]
  exact (sub_add_cancel _ _).symm

theorem res_high_roundtrip (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k)
    (v : Fin 4 → R)
    (h : MvPolynomial.aeval v (resEquation d (m + 1) (resNormal d G)) = 0) :
    resRaise d G (resLower d m G v) = v := by
  let q := Polynomial.aeval (v 0) d
  let z := q ^ m * v 1 - MvPolynomial.aeval ![v 0,v 2,v 3] G
  let r := MvPolynomial.aeval ![v 0,0,v 3] G
  change ![v 0,v 1,q * (z + r - r),v 3] = v
  rw [add_sub_cancel_right, show q * z = v 2 from res_high_identity d m G v h, res_tuple_eta]

theorem res_low_roundtrip (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k)
    (v : Fin 4 → R)
    (h : MvPolynomial.aeval v (resEquation d m (resNext d G)) = 0) :
    resLower d m G (resRaise d G v) = v := by
  rw [res_equation_iff, res_eval_next] at h
  let q := Polynomial.aeval (v 0) d
  let r := MvPolynomial.aeval ![v 0,0,v 3] G
  let g := MvPolynomial.aeval ![v 0,q * (v 2 - r),v 3] G
  change ![v 0,v 1,q ^ m * v 1 - g + r,v 3] = v
  rw [show q ^ m * v 1 = v 2 - r + g from h, add_sub_cancel_right, sub_add_cancel,
    res_tuple_eta]

/-- One step of the reduction, with inverse defined polynomially on
the whole solution functor. -/
noncomputable def resStepEquiv (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k) :
    Charts.Hyp (resEquation d (m + 1) (resNormal d G)) ≃ₐ[k]
      Charts.Hyp (resEquation d m (resNext d G)) :=
  residualPointEquiv _ _ (resRaise d G) (resLower d m G)
    (res_raise_valid d m G) (res_lower_valid d m G)
    (res_raise_natural d G) (res_lower_natural d m G)
    (res_high_roundtrip d m G) (res_low_roundtrip d m G)

end ZariskiCancellationCharZeroDimThree
