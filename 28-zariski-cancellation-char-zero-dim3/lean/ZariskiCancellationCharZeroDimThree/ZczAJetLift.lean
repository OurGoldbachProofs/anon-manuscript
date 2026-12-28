import ZariskiCancellationCharZeroDimThree.ZczACusp
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A dual number is always the image of a polynomial, with the chosen
representative zero at the origin of the dual-number ring. -/
noncomputable def aeh_jetRep (a : DualNumber k) : Polynomial k :=
  Polynomial.C a.fst + Polynomial.X * Polynomial.C a.snd

theorem aeh_jetRep_eval (a : DualNumber k) :
    Polynomial.aeval (DualNumber.eps : DualNumber k) (aeh_jetRep a) = a := by
  rw [aeh_jetRep, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
  rw [mul_comm, ← Algebra.smul_def, ← DualNumber.inr_eq_smul_eps]
  exact TrivSqZeroExt.inl_fst_add_inr_snd_eq a

/-- Every first jet in an affine algebra has a polynomial lift simultaneously
preserving the vanishing of every coordinate that vanishes on the jet. -/
theorem aeh_lift_coordinates (e : A ≃ₐ[k] MvPolynomial σ k)
    (v : A →ₐ[k] DualNumber k) :
    ∃ f : A →ₐ[k] Polynomial k, (∀ a, Polynomial.aeval (DualNumber.eps : DualNumber k) (f a) = v a)
      ∧ ∀ a i, e a = MvPolynomial.X i → v a = 0 → f a = 0 := by
  let g : MvPolynomial σ k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval (fun i => aeh_jetRep (v (e.symm (MvPolynomial.X i))))
  have he : (Polynomial.aeval (DualNumber.eps : DualNumber k)).comp g =
      v.comp e.symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    dsimp only [g]
    rw [MvPolynomial.aeval_X, aeh_jetRep_eval]
    rfl
  refine ⟨g.comp e.toAlgHom, fun a => ?_, fun a i h hi => ?_⟩
  · simpa using DFunLike.congr_fun he (e a)
  · simp [g, h, e.symm_apply_eq.mpr h.symm, aeh_jetRep, hi]

end ZariskiCancellationCharZeroDimThree
