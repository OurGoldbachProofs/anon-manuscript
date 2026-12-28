import ZariskiCancellationCharZeroDimThree.ZczRParameter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

/-- The shift removes the universal constant U after scalar extension. -/
noncomputable def resShiftedLift (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 3) (Polynomial k) ≃ₐ[Polynomial k] MvPolynomial (Fin 3) (Polynomial k) :=
  (resExtendEquiv (resLiftEquiv e)).trans (resShiftEquiv (-Polynomial.X))

theorem res_shifted_x (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) :
    resShiftedLift e (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  have h : resExtendEquiv (resLiftEquiv e) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    change resExtendMap (resLiftEquiv e).toAlgHom (MvPolynomial.X 0) = _
    rw [resExtendMap, MvPolynomial.aeval_X]
    change resExtend (resLift e.toAlgHom (MvPolynomial.X 0)) = _
    rw [res_lift_x, res_extend_X]
  rw [resShiftedLift, AlgEquiv.trans_apply, h]
  exact res_shift_x _

theorem res_shifted_plane (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (f : MvPolynomial (Fin 2) k) (he : e f = MvPolynomial.X 0) :
    resShiftedLift e (resExtend (resPlane f) + MvPolynomial.C Polynomial.X) =
      MvPolynomial.X 1 := by
  have hz : resExtendEquiv (resLiftEquiv e) (resExtend (resPlane f)) = MvPolynomial.X 1 := by
    change resExtendMap (resLiftEquiv e).toAlgHom (resExtend (resPlane f)) = _
    rw [res_extend_commute]
    change resExtend (resLift e.toAlgHom (resPlane f)) = _
    rw [res_lift_plane, show e.toAlgHom f = MvPolynomial.X 0 from he, res_plane_z, res_extend_X]
  rw [resShiftedLift, AlgEquiv.trans_apply, map_add, hz]
  have hc : resExtendEquiv (resLiftEquiv e) (MvPolynomial.C Polynomial.X) =
      MvPolynomial.C Polynomial.X := (resExtendEquiv (resLiftEquiv e)).commutes _
  rw [hc]
  change resShift (-Polynomial.X) (MvPolynomial.X 1 + MvPolynomial.C Polynomial.X) = _
  rw [map_add, res_shift_z, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_neg,
    add_assoc, neg_add_cancel, add_zero]

theorem res_shifted_congruence (P : MvPolynomial (Fin 3) k)
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e (resSpecialize P) = MvPolynomial.X 0) :
    MvPolynomial.X 0 ∣ resShiftedLift e (resExtend P + MvPolynomial.C Polynomial.X) -
      MvPolynomial.X 1 := by
  obtain ⟨G, hG⟩ := res_specialize_congruence P
  have hh := congrArg resExtend hG
  rw [map_sub, map_mul, res_extend_X] at hh
  rw [← res_shifted_plane e _ he, ← map_sub, add_sub_add_right_eq_sub, hh, map_mul,
    res_shifted_x]
  exact dvd_mul_right _ _

/-- The generic graph of the modification is polynomial over k[U]. -/
theorem res_generic_fiber (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e (resSpecialize P) = MvPolynomial.X 0) :
    ∃ φ : Charts.Hyp (resGeneric (resEquation Polynomial.X m P)) ≃ₐ[Polynomial k]
      MvPolynomial (Fin 3) (Polynomial k),
      φ (Charts.coord (resGeneric (resEquation Polynomial.X m P)) 0) = MvPolynomial.X 0 := by
  rw [res_generic_equation]
  exact res_over_line_equiv Polynomial.X m (resExtend P + MvPolynomial.C Polynomial.X)
    (resShiftedLift e) (res_shifted_x e) (by rw [Polynomial.aeval_X]; exact res_shifted_congruence P e he)

end ZariskiCancellationCharZeroDimThree
