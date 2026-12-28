import ZariskiCancellationCharZeroDimThree.ZczRThreefold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

/-- Two triangular substitutions on the plane. -/
noncomputable def resShearZ (p : Polynomial k) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0 + Polynomial.aeval (MvPolynomial.X 1) p,MvPolynomial.X 1]

noncomputable def resShearT (q : Polynomial k) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) q]

theorem res_shear_z_left (p : Polynomial k) :
    resShearZ p (MvPolynomial.X 0) = MvPolynomial.X 0 + Polynomial.aeval (MvPolynomial.X 1) p := by
  rw [resShearZ, MvPolynomial.aeval_X]
  rfl

theorem res_shear_z_right (p : Polynomial k) :
    resShearZ p (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  rw [resShearZ, MvPolynomial.aeval_X]
  rfl

theorem res_shear_t_left (p : Polynomial k) :
    resShearT p (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  rw [resShearT, MvPolynomial.aeval_X]
  rfl

theorem res_shear_t_right (p : Polynomial k) :
    resShearT p (MvPolynomial.X 1) = MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) p := by
  rw [resShearT, MvPolynomial.aeval_X]
  rfl

theorem res_shear_z_inv (p q : Polynomial k) (h : p + q = 0) :
    (resShearZ p).comp (resShearZ q) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  fin_cases i
  · change resShearZ p (resShearZ q (MvPolynomial.X 0)) = _
    rw [res_shear_z_left, map_add, res_shear_z_left, ← Polynomial.aeval_algHom_apply,
      res_shear_z_right, add_assoc, ← map_add, h, map_zero, add_zero]
    rfl
  · change resShearZ p (resShearZ q (MvPolynomial.X 1)) = _
    rw [res_shear_z_right, res_shear_z_right]
    rfl

theorem res_shear_t_inv (p q : Polynomial k) (h : p + q = 0) :
    (resShearT p).comp (resShearT q) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  fin_cases i
  · change resShearT p (resShearT q (MvPolynomial.X 0)) = _
    rw [res_shear_t_left, res_shear_t_left]
    rfl
  · change resShearT p (resShearT q (MvPolynomial.X 1)) = _
    rw [res_shear_t_right, map_add, res_shear_t_right, ← Polynomial.aeval_algHom_apply,
      res_shear_t_left, add_assoc, ← map_add, h, map_zero, add_zero]
    rfl

/-- The variable z + p(t + q(z)) can have arbitrarily large degree
in both original coordinates. -/
noncomputable def resNested (p q : Polynomial k) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 +
    Polynomial.aeval (MvPolynomial.X 1 + Polynomial.aeval (MvPolynomial.X 0) q) p

theorem res_nested_coordinate (p q : Polynomial k) : IsPlaneCoordinate (resNested p q) := by
  let e := AlgEquiv.ofAlgHom (resShearZ p) (resShearZ (-p))
    (res_shear_z_inv _ _ (add_neg_cancel p)) (res_shear_z_inv _ _ (neg_add_cancel p))
  let f := AlgEquiv.ofAlgHom (resShearT q) (resShearT (-q))
    (res_shear_t_inv _ _ (add_neg_cancel q)) (res_shear_t_inv _ _ (neg_add_cancel q))
  refine ⟨(e.trans f).symm, (e.trans f).symm_apply_eq.mpr ?_⟩
  change resNested p q = resShearT q (resShearZ p (MvPolynomial.X 0))
  rw [res_shear_z_left, map_add, res_shear_t_left, ← Polynomial.aeval_algHom_apply,
    res_shear_t_right]
  rfl

theorem res_nested_perturbation (m : ℕ) (p q : Polynomial k)
    (g : MvPolynomial (Fin 3) k) :
    ∃ σ : MvPolynomial (Fin 4) k ≃ₐ[k] MvPolynomial (Fin 4) k,
      σ (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
      σ (coordinateModification m (resNested p q) g) = MvPolynomial.X 1 := by
  obtain ⟨e, he⟩ := res_nested_coordinate p q
  exact coordinate_modification_pair m _ g e he

end ZariskiCancellationCharZeroDimThree
