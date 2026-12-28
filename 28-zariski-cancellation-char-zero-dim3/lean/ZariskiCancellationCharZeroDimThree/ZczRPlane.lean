import ZariskiCancellationCharZeroDimThree.ZczRRectify

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

/-- Extension of the z,t plane to the x,z,t polynomial algebra. -/
noncomputable def resPlane : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 2]

theorem res_plane_z :
    resPlane (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) = MvPolynomial.X 1 := by
  rw [resPlane, MvPolynomial.aeval_X]
  rfl

theorem res_plane_t :
    resPlane (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) = MvPolynomial.X 2 := by
  rw [resPlane, MvPolynomial.aeval_X]
  rfl

noncomputable def resLift (e : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0,
    resPlane (e (MvPolynomial.X 0)), resPlane (e (MvPolynomial.X 1))]

theorem res_lift_x (e : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) :
    resLift e (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  rw [resLift, MvPolynomial.aeval_X]
  rfl

theorem res_lift_plane (e : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k)
    (f : MvPolynomial (Fin 2) k) : resLift e (resPlane f) = resPlane (e f) := by
  have he : (resLift e).comp resPlane = resPlane.comp e := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    fin_cases i
    · change resLift e (resPlane (MvPolynomial.X 0)) = _
      rw [res_plane_z, resLift, MvPolynomial.aeval_X]
      rfl
    · change resLift e (resPlane (MvPolynomial.X 1)) = _
      rw [res_plane_t, resLift, MvPolynomial.aeval_X]
      rfl
  exact AlgHom.congr_fun he f

theorem res_lift_inv (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) :
    (resLift e.toAlgHom).comp (resLift e.symm.toAlgHom) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have h (j : Fin 2) : resLift e.toAlgHom
      (resLift e.symm.toAlgHom (resPlane (MvPolynomial.X j))) = resPlane (MvPolynomial.X j) := by
    rw [res_lift_plane, res_lift_plane]
    exact congrArg resPlane (e.apply_symm_apply _)
  fin_cases i
  · exact (congrArg (resLift e.toAlgHom) (res_lift_x e.symm.toAlgHom)).trans
      (res_lift_x e.toAlgHom)
  · have hz := h 0
    rw [res_plane_z] at hz
    exact hz
  · have ht := h 1
    rw [res_plane_t] at ht
    exact ht

noncomputable def resLiftEquiv (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
  AlgEquiv.ofAlgHom (resLift e.toAlgHom) (resLift e.symm.toAlgHom)
    (res_lift_inv e) (res_lift_inv e.symm)

end ZariskiCancellationCharZeroDimThree
