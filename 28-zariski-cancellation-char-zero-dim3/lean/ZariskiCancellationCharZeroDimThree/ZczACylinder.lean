import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
variable {σ : Type*}

/-- The inclusion of the unknown coefficient algebra into the given affine space. -/
noncomputable def aeh_embedding (e : Polynomial A ≃ₐ[k] MvPolynomial σ k) :
    A →ₐ[k] MvPolynomial σ k :=
  e.toAlgHom.comp Polynomial.CAlgHom

theorem aeh_embedding_injective (e : Polynomial A ≃ₐ[k] MvPolynomial σ k) :
    Function.Injective (aeh_embedding e) :=
  e.injective.comp Polynomial.C_injective

/-- The cylinder hypothesis already guarantees integrality of the base. -/
theorem aeh_domain (e : Polynomial A ≃ₐ[k] MvPolynomial σ k) : IsDomain A :=
  (aeh_embedding_injective e).isDomain (aeh_embedding e)

/-- Evaluation at the origin of the added line descends Noetherianity. -/
theorem aeh_noetherian [Finite σ] (e : Polynomial A ≃ₐ[k] MvPolynomial σ k) :
    IsNoetherianRing A := by
  let : IsNoetherianRing (Polynomial A) :=
    isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  exact isNoetherianRing_of_surjective _ _ (Polynomial.evalRingHom (0 : A))
    (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)

end ZariskiCancellationCharZeroDimThree
