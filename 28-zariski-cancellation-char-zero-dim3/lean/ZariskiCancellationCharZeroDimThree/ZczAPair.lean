import ZariskiCancellationCharZeroDimThree.ZczAPlaneCoordinate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ : Type*} [Field k]

/-- Inclusion of a polynomial plane determined by a pair of ambient variables. -/
noncomputable def aeh_pair (k : Type*) [Field k] (i j : σ) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval ![MvPolynomial.X i, MvPolynomial.X j]

theorem aeh_pair_injective (k : Type*) [Field k] {i j : σ} (h : i ≠ j) :
    Function.Injective (aeh_pair k i j) := by
  classical
  let f : MvPolynomial σ k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval (fun s => if s = i then MvPolynomial.X 0 else MvPolynomial.X 1)
  have hf : f.comp (aeh_pair k i j) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro r
    fin_cases r <;> simp [f, aeh_pair, h.symm]
  exact Function.LeftInverse.injective (g := f) fun x => DFunLike.congr_fun hf x

/-- Extend a plane automorphism by fixing all other coordinates. -/
noncomputable def aeh_pairSub [DecidableEq σ] (i j : σ)
    (g : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun s => if s = i then aeh_pair k i j (g (MvPolynomial.X 0))
    else if s = j then aeh_pair k i j (g (MvPolynomial.X 1)) else MvPolynomial.X s)

theorem aeh_pairSub_apply [DecidableEq σ] {i j : σ} (h : i ≠ j)
    (g : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) (p : MvPolynomial (Fin 2) k) :
    aeh_pairSub i j g (aeh_pair k i j p) = aeh_pair k i j (g p) := by
  have he : (aeh_pairSub i j g).comp (aeh_pair k i j) =
      (aeh_pair k i j).comp g.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro r
    fin_cases r <;> simp [aeh_pairSub, aeh_pair, h.symm]
  exact DFunLike.congr_fun he p

end ZariskiCancellationCharZeroDimThree
