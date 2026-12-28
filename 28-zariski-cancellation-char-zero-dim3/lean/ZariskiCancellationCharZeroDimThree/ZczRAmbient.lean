import ZariskiCancellationCharZeroDimThree.ZczRGenericFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

/-- Reorder coordinates so that the first is the scalar parameter U. -/
noncomputable def resOrderParameter (k : Type) [CommRing k] :
    MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 3) (Polynomial k) :=
  (MvPolynomial.renameEquiv k (finSuccEquiv 3)).trans
    (MvPolynomial.optionEquivRight k (Fin 3))

theorem res_order_parameter_x :
    resOrderParameter k (MvPolynomial.X 0) = MvPolynomial.C Polynomial.X := by
  rw [resOrderParameter, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finSuccEquiv_zero, MvPolynomial.optionEquivRight_X_none]

theorem res_graph_coordinate (h : MvPolynomial (Fin 4) k)
    (φ : Charts.Hyp (resGeneric h) ≃ₐ[Polynomial k] MvPolynomial (Fin 3) (Polynomial k)) :
    ∃ σ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k, σ h = MvPolynomial.X 0 := by
  refine ⟨((resGenericGraph h).trans (φ.restrictScalars k)).trans (resOrderParameter k).symm, ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, res_order_parameter_x]
  change φ (resGraphForward h h) = _
  rw [res_graph_value]
  exact φ.commutes _

/-- Ambient coordinate theorem. The equation is a
polynomial coordinate in four variables. -/
theorem res_ambient_coordinate (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e (resSpecialize P) = MvPolynomial.X 0) :
    ∃ σ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      σ (resEquation Polynomial.X m P) = MvPolynomial.X 0 := by
  obtain ⟨φ, _⟩ := res_generic_fiber m P e he
  exact res_graph_coordinate _ φ

theorem res_specialize_plane (f : MvPolynomial (Fin 2) k) : resSpecialize (resPlane f) = f := by
  have h : resSpecialize.comp resPlane = AlgHom.id k (MvPolynomial (Fin 2) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    fin_cases i
    · change resSpecialize (resPlane (MvPolynomial.X 0)) = _
      rw [res_plane_z, resSpecialize, MvPolynomial.aeval_X]
      rfl
    · change resSpecialize (resPlane (MvPolynomial.X 1)) = _
      rw [res_plane_t, resSpecialize, MvPolynomial.aeval_X]
      rfl
  exact AlgHom.congr_fun h f

theorem coordinate_modification_ambient (m : ℕ) (f : MvPolynomial (Fin 2) k)
    (g : MvPolynomial (Fin 3) k) (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e f = MvPolynomial.X 0) :
    ∃ σ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      σ (coordinateModification m f g) = MvPolynomial.X 0 := by
  rw [coordinate_modification_eq]
  apply res_ambient_coordinate m _ e
  have hz : resSpecialize (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) = 0 := by
    rw [resSpecialize, MvPolynomial.aeval_X]
    rfl
  rw [map_add, map_mul, hz, zero_mul, add_zero, res_specialize_plane, he]

end ZariskiCancellationCharZeroDimThree
