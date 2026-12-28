import ZariskiCancellationCharZeroDimThree.ZczRExtend

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

theorem res_embed_eq_rename (P : MvPolynomial (Fin 3) k) :
    MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 2,MvPolynomial.X 3] P =
      MvPolynomial.rename ![(0 : Fin 4),2,3] P := by
  have h : MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 2,MvPolynomial.X 3] =
      MvPolynomial.rename (R := k) ![(0 : Fin 4),2,3] := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, MvPolynomial.rename_X]
    fin_cases i <;> rfl
  exact AlgHom.congr_fun h P

/-- Replacing P by P+U turns the hypersurface into the generic graph of
its equation over the polynomial parameter ring. -/
theorem res_generic_equation (m : ℕ) (P : MvPolynomial (Fin 3) k) :
    resGeneric (resEquation Polynomial.X m P) =
      resEquation Polynomial.X m (resExtend P + MvPolynomial.C Polynomial.X) := by
  simp only [resGeneric, resEquation, Polynomial.aeval_X, map_sub, map_mul, map_pow,
    res_extend_X, map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    res_embed_eq_rename, res_extend_rename, sub_add_eq_sub_sub]

noncomputable def resShift (u : k) : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0,MvPolynomial.X 1 + MvPolynomial.C u,MvPolynomial.X 2]

theorem res_shift_x (u : k) : resShift u (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  rw [resShift, MvPolynomial.aeval_X]
  rfl

theorem res_shift_z (u : k) :
    resShift u (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.C u := by
  rw [resShift, MvPolynomial.aeval_X]
  rfl

theorem res_shift_t (u : k) : resShift u (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  rw [resShift, MvPolynomial.aeval_X]
  rfl

theorem res_shift_inverse (u v : k) (h : u + v = 0) :
    (resShift u).comp (resShift v) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  fin_cases i
  · change resShift u (resShift v (MvPolynomial.X 0)) = _
    rw [res_shift_x, res_shift_x]
    rfl
  · change resShift u (resShift v (MvPolynomial.X 1)) = _
    rw [res_shift_z, map_add, res_shift_z, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, add_assoc,
      ← map_add, h, map_zero, add_zero]
    rfl
  · change resShift u (resShift v (MvPolynomial.X 2)) = _
    rw [res_shift_t, res_shift_t]
    rfl

noncomputable def resShiftEquiv (u : k) :
    MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
  AlgEquiv.ofAlgHom (resShift u) (resShift (-u)) (res_shift_inverse _ _ (add_neg_cancel u))
    (res_shift_inverse _ _ (neg_add_cancel u))

end ZariskiCancellationCharZeroDimThree
