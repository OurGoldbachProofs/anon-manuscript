import ZariskiCancellationCharZeroDimThree.ZczRGenericGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ : Type} [CommRing k]

/-- Scalar extension of a polynomial substitution by a free parameter. -/
noncomputable def resExtendMap (e : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) :
    MvPolynomial σ (Polynomial k) →ₐ[Polynomial k] MvPolynomial σ (Polynomial k) :=
  MvPolynomial.aeval fun i => resExtend (e (MvPolynomial.X i))

theorem res_extend_commute (e : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (P : MvPolynomial σ k) : resExtendMap e (resExtend P) = resExtend (e P) := by
  have he : ((resExtendMap e).restrictScalars k).comp resExtend = resExtend.comp e := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, res_extend_X, AlgHom.comp_apply]
    exact MvPolynomial.aeval_X _ _
  exact AlgHom.congr_fun he P

theorem res_extend_inv (e : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) :
    (resExtendMap e.toAlgHom).comp (resExtendMap e.symm.toAlgHom) =
      AlgHom.id (Polynomial k) _ := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  change resExtendMap e.toAlgHom (MvPolynomial.aeval _ (MvPolynomial.X i)) = _
  rw [MvPolynomial.aeval_X, res_extend_commute]
  change resExtend (e (e.symm (MvPolynomial.X i))) = _
  rw [e.apply_symm_apply, res_extend_X]

noncomputable def resExtendEquiv (e : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) :
    MvPolynomial σ (Polynomial k) ≃ₐ[Polynomial k] MvPolynomial σ (Polynomial k) :=
  AlgEquiv.ofAlgHom (resExtendMap e.toAlgHom) (resExtendMap e.symm.toAlgHom)
    (res_extend_inv e) (res_extend_inv e.symm)

theorem res_extend_rename {τ : Type} (f : σ → τ) (P : MvPolynomial σ k) :
    resExtend (MvPolynomial.rename f P) = MvPolynomial.rename f (resExtend P) := by
  have he : resExtend.comp (MvPolynomial.rename f) =
      ((MvPolynomial.rename f).restrictScalars k).comp
        (resExtend (σ := σ) (k := k)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, res_extend_X, AlgHom.comp_apply, res_extend_X]
    exact (MvPolynomial.rename_X _ _).symm
  exact AlgHom.congr_fun he P

end ZariskiCancellationCharZeroDimThree
