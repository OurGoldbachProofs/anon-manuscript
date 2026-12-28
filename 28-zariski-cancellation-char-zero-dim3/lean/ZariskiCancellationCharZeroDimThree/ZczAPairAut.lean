import ZariskiCancellationCharZeroDimThree.ZczAPair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ : Type*} [Field k] [DecidableEq σ] {i j : σ}

theorem aeh_pairSub_comp (h : i ≠ j)
    (g : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) :
    (aeh_pairSub i j g).comp (aeh_pairSub i j g.symm) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  by_cases hi : s = i
  · subst s
    have hu : aeh_pairSub i j g.symm (MvPolynomial.X i) =
        aeh_pair k i j (g.symm (MvPolynomial.X 0)) := by simp [aeh_pairSub]
    rw [hu, aeh_pairSub_apply h, AlgEquiv.apply_symm_apply]
    exact MvPolynomial.aeval_X _ _
  by_cases hj : s = j
  · subst s
    have hv : aeh_pairSub i j g.symm (MvPolynomial.X j) =
        aeh_pair k i j (g.symm (MvPolynomial.X 1)) := by simp [aeh_pairSub, hi]
    rw [hv, aeh_pairSub_apply h, AlgEquiv.apply_symm_apply]
    exact MvPolynomial.aeval_X _ _
  · simp [aeh_pairSub, hi, hj]

noncomputable def aeh_pairAut (h : i ≠ j)
    (g : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) :
    MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (aeh_pairSub i j g) (aeh_pairSub i j g.symm)
    (aeh_pairSub_comp h g) (aeh_pairSub_comp h g.symm)

end ZariskiCancellationCharZeroDimThree
