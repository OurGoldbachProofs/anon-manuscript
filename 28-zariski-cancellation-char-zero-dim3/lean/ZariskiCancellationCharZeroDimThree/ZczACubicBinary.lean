import ZariskiCancellationCharZeroDimThree.ZczAPairAut
import ZariskiCancellationCharZeroDimThree.ZczACubicPlane
import ZariskiCancellationCharZeroDimThree.ZczACubicUnary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [Field k] [CharZero k] {σ : Type*}

/-- In every affine presentation of the Koras–Russell cylinder the distinguished
function x cannot belong to a plane spanned by two ambient coordinates. -/
theorem aeh_cubic_no_pair (e : Cubic.A k ≃ₐ[k] MvPolynomial σ k)
    {i j : σ} (hij : i ≠ j) (f : MvPolynomial (Fin 2) k) :
    e (Cubic.x k) ≠ aeh_pair k i j f := by
  classical
  intro hx
  have : IsDomain (Cubic.A k) := e.injective.isDomain e
  let r := e.symm.toAlgHom.comp (aeh_pair k i j)
  have hr : Function.Injective r := e.symm.injective.comp (aeh_pair_injective k hij)
  have hf : r f = Cubic.x k := e.symm_apply_eq.mpr hx.symm
  obtain ⟨g, hg⟩ := aeh_cubic_plane r hr f hf
  apply aeh_cubic_no_coordinate (e.trans (aeh_pairAut hij g)) i
  rw [AlgEquiv.trans_apply, hx]
  change aeh_pairSub i j g (aeh_pair k i j f) = _
  rw [aeh_pairSub_apply hij, hg]
  exact MvPolynomial.aeval_X _ _

/-- The statement also allows a repeated variable, i.e. a univariate expression. -/
theorem aeh_cubic_no_binary (e : Cubic.A k ≃ₐ[k] MvPolynomial σ k)
    (i j : σ) (f : MvPolynomial (Fin 2) k) :
    e (Cubic.x k) ≠ MvPolynomial.aeval ![MvPolynomial.X i, MvPolynomial.X j] f := by
  by_cases h : i = j
  · subst j
    let p : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
      MvPolynomial.aeval (fun _ => Polynomial.X)
    have he : MvPolynomial.aeval (R := k) ![MvPolynomial.X (R := k) i, MvPolynomial.X (R := k) i] =
        (Polynomial.aeval (MvPolynomial.X i)).comp p := by
      apply MvPolynomial.algHom_ext
      intro a
      fin_cases a <;> simp [p]
    rw [he, AlgHom.comp_apply]
    exact aeh_cubic_no_unary e i _
  · exact aeh_cubic_no_pair e h f

end ZariskiCancellationCharZeroDimThree
