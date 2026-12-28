import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Equiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ : Type*} [Field k]

/-- The polynomial segment between any two points of affine space. It remains
in every coordinate hyperplane containing its endpoints. -/
theorem gupta_line_path (p q : MvPolynomial σ k →ₐ[k] k) :
    ∃ f : MvPolynomial σ k →ₐ[k] Polynomial k,
      (Polynomial.aeval (0 : k)).comp f = p ∧ (Polynomial.aeval (1 : k)).comp f = q ∧
      ∀ i, p (MvPolynomial.X i) = 0 → q (MvPolynomial.X i) = 0 → f (MvPolynomial.X i) = 0 := by
  let r : σ → Polynomial k := fun i =>
    (1 - Polynomial.X) * Polynomial.C (p (MvPolynomial.X i)) +
      Polynomial.X * Polynomial.C (q (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval r, MvPolynomial.algHom_ext ?_, MvPolynomial.algHom_ext ?_, ?_⟩
  · intro i
    simp [r]
  · intro i
    simp [r]
  · intro i hp hq
    simp [r, hp, hq]

variable {A : Type*} [CommRing A] [Algebra k A]

/-- Polynomial paths can be pulled back through an alleged polynomial chart. -/
theorem gupta_chart_path (e : A ≃ₐ[k] MvPolynomial σ k) (p q : A →ₐ[k] k) :
    ∃ f : A →ₐ[k] Polynomial k,
      (∀ a, Polynomial.aeval (0 : k) (f a) = p a) ∧
      (∀ a, Polynomial.aeval (1 : k) (f a) = q a) ∧
      ∀ x i, e x = MvPolynomial.X i → p x = 0 → q x = 0 → f x = 0 := by
  obtain ⟨f, hf, hg, hx⟩ := gupta_line_path (p.comp e.symm.toAlgHom) (q.comp e.symm.toAlgHom)
  refine ⟨f.comp e.toAlgHom, ?_, ?_, ?_⟩
  · intro a
    simpa using DFunLike.congr_fun hf (e a)
  · intro a
    simpa using DFunLike.congr_fun hg (e a)
  · intro x i he hp hq
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, he]
    apply hx i
    · simp [← he, hp]
    · simp [← he, hq]

end ZariskiCancellationCharZeroDimThree
