import CentralSimpleAlgebrasAndCubics.CentralTensor
import CentralSimpleAlgebrasAndCubics.CentralModules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Central

/-! The bimodule proof of the Skolem–Noether theorem. -/

open TensorProduct Module MulOpposite

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

/-- The left action is transported by the given algebra homomorphism. -/
noncomputable def bimodule (φ : B →ₐ[F] A) : B ⊗[F] Aᵐᵒᵖ →ₐ[F] End F A :=
  (AlgHom.mulLeftRight F A).comp (Algebra.TensorProduct.map φ (AlgHom.id F Aᵐᵒᵖ))

@[simp] lemma bimodule_apply (φ : B →ₐ[F] A) (b : B) (a : Aᵐᵒᵖ) (x : A) :
    bimodule φ (b ⊗ₜ[F] a) x = φ b * x * a.unop := by
  simp [bimodule]

theorem bimoduleSimple (F A B : Type*) [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    [IsSimpleRing A] [Algebra.IsCentral F A] [IsSimpleRing B] :
    IsSimpleRing (B ⊗[F] Aᵐᵒᵖ) :=
  IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm F Aᵐᵒᵖ B).toRingEquiv
    (simpleTensor F Aᵐᵒᵖ B)

lemma unit_of_right_linear (e : A ≃ₗ[F] A) (h : ∀ x : A, e x = e 1 * x) :
    ∃ u : Aˣ, (u : A) = e 1 := by
  have hu : e 1 * e.symm 1 = 1 := (h _).symm.trans (e.apply_symm_apply _)
  have hv : e.symm 1 * e 1 = 1 := by
    apply e.injective
    rw [h (e.symm 1 * e 1), ← mul_assoc, hu, one_mul]
  exact ⟨⟨e 1, e.symm 1, hu, hv⟩, rfl⟩

/-- Skolem–Noether, including noncentral simple source algebras. -/
theorem skolemNoether [FiniteDimensional F A] [FiniteDimensional F B] [IsSimpleRing A]
    [Algebra.IsCentral F A] [IsSimpleRing B] (φ ψ : B →ₐ[F] A) :
    ∃ u : Aˣ, ∀ b, ψ b = (u : A) * φ b * ↑u⁻¹ := by
  have := bimoduleSimple F A B
  obtain ⟨e, he⟩ := intertwine (bimodule φ) (bimodule ψ)
  have h (x : A) : e x = e 1 * x := by
    simpa using he ((1 : B) ⊗ₜ[F] op x) 1
  obtain ⟨u, hu⟩ := unit_of_right_linear e h
  refine ⟨u, fun b => ?_⟩
  have hb : e (φ b) = ψ b * e 1 := by
    simpa using he (b ⊗ₜ[F] (1 : Aᵐᵒᵖ)) 1
  rw [hu, ← h (φ b), hb, ← hu, mul_assoc, u.mul_inv, mul_one]

theorem automorphismInner [FiniteDimensional F A] [IsSimpleRing A] [Algebra.IsCentral F A]
    (σ : A ≃ₐ[F] A) : ∃ u : Aˣ, ∀ a, σ a = (u : A) * a * ↑u⁻¹ :=
  skolemNoether (AlgHom.id F A) σ.toAlgHom

theorem matrixInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι F ≃ₐ[F] Matrix ι ι F) :
    ∃ u : (Matrix ι ι F)ˣ, ∀ a, σ a = (u : Matrix ι ι F) * a * (↑u⁻¹ : Matrix ι ι F) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨1, fun a => Subsingleton.elim _ _⟩
  | inr h => exact automorphismInner σ

end Central
end CentralSimpleAlgebrasAndCubics
