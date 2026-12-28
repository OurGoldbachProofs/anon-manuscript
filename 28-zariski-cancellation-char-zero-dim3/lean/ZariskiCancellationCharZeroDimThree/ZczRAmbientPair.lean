import ZariskiCancellationCharZeroDimThree.ZczRAmbient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

theorem res_order_first_x :
    resOrderParameter k (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  change resOrderParameter k (MvPolynomial.X (Fin.succ (0 : Fin 3))) = _
  rw [resOrderParameter, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, finSuccEquiv_succ, MvPolynomial.optionEquivRight_X_some]

/-- The first affine coordinate and the defining equation form a
coordinate pair. The final transposition returns x to its original slot. -/
theorem res_coordinate_pair (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e (resSpecialize P) = MvPolynomial.X 0) :
    ∃ σ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      σ (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
      σ (resEquation Polynomial.X m P) = MvPolynomial.X 1 := by
  let h := resEquation Polynomial.X m P
  obtain ⟨φ, hφ⟩ := res_generic_fiber m P e he
  let g := ((resGenericGraph h).trans (φ.restrictScalars k)).trans
    (resOrderParameter k).symm
  have hh : g h = MvPolynomial.X 0 := by
    rw [show g h = (resOrderParameter k).symm (φ (resGraphForward h h)) from rfl,
      AlgEquiv.symm_apply_eq, res_order_parameter_x, res_graph_value]
    exact φ.commutes _
  have hx : g (MvPolynomial.X 0) = MvPolynomial.X 1 := by
    have hg : resGraphForward h (MvPolynomial.X 0) = Charts.coord (resGeneric h) 0 := by
      rw [resGraphForward, AlgHom.comp_apply, res_extend_X]
      rfl
    change (resOrderParameter k).symm (φ (resGraphForward h (MvPolynomial.X 0))) = _
    rw [AlgEquiv.symm_apply_eq, res_order_first_x, hg]
    exact hφ
  refine ⟨g.trans (MvPolynomial.renameEquiv k (Equiv.swap 0 1)), ?_, ?_⟩
  · rw [AlgEquiv.trans_apply, hx, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_right]
  · change g.trans _ h = _
    rw [AlgEquiv.trans_apply, hh, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_left]

theorem coordinate_modification_pair (m : ℕ) (f : MvPolynomial (Fin 2) k)
    (g : MvPolynomial (Fin 3) k) (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e f = MvPolynomial.X 0) :
    ∃ σ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      σ (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
      σ (coordinateModification m f g) = MvPolynomial.X 1 := by
  rw [coordinate_modification_eq]
  apply res_coordinate_pair m _ e
  have hz : resSpecialize (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) = 0 := by
    rw [resSpecialize, MvPolynomial.aeval_X]
    rfl
  rw [map_add, map_mul, hz, zero_mul, add_zero, res_specialize_plane, he]

end ZariskiCancellationCharZeroDimThree
