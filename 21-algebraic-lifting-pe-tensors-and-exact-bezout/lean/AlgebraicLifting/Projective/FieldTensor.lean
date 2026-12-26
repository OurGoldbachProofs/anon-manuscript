import AlgebraicLifting.Projective.FieldChange

/-! # Tensor-product description and length preservation at isolated rational points -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

open scoped TensorProduct

variable {ι K L : Type} [Field K] [Field L] [Algebra K L]
  {f : ι → MvPolynomial ι K} {x : ι → K}

theorem tensor_equiv_of_coordinates {g : ι → MvPolynomial ι L} {y : ι → L}
    (φ : L ⊗[K] localIntersection f x →ₐ[L] localIntersection g y)
    (ψ : localIntersection g y →ₐ[L] L ⊗[K] localIntersection f x)
    (hφ : ∀ i, φ (1 ⊗ₜ[K] localReduction f x (X i)) = localReduction g y (X i))
    (hψ : ∀ i, ψ (localReduction g y (X i)) = 1 ⊗ₜ[K] localReduction f x (X i)) :
    ∃ e : L ⊗[K] localIntersection f x ≃ₐ[L] localIntersection g y,
      ∀ i, e (1 ⊗ₜ[K] localReduction f x (X i)) = localReduction g y (X i) := by
  let _ : CommRing (L ⊗[K] localIntersection f x) :=
    Algebra.TensorProduct.instCommRing (R := K) (A := L) (B := localIntersection f x)
  have h₁ : φ.comp ψ = AlgHom.id L (localIntersection g y) := by
    refine local_ext (f := g) (x := y) (R := localIntersection g y)
      (φ := φ.comp ψ) (ψ := AlgHom.id _ _) ?_
    intro i
    rw [AlgHom.comp_apply, hψ, hφ, AlgHom.id_apply]
  have h₂ : ψ.comp φ = AlgHom.id L (L ⊗[K] localIntersection f x) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro z
      change ψ (φ (algebraMap L (L ⊗[K] localIntersection f x) z)) =
        algebraMap L (L ⊗[K] localIntersection f x) z
      rw [AlgHom.commutes, AlgHom.commutes]
    refine local_ext (f := f) (x := x) (R := L ⊗[K] localIntersection f x) ?_
    intro i
    change ψ (φ (1 ⊗ₜ[K] localReduction f x (X i))) = 1 ⊗ₜ[K] localReduction f x (X i)
    rw [hφ,hψ]
  exact ⟨AlgEquiv.ofAlgHom φ ψ h₁ h₂, hφ⟩

variable [Fintype ι]

/-- No separability hypothesis on the extension is needed. -/
theorem local_tensor_equiv (L : Type) [Field L] [Algebra K L] (h : IsIsolatedZero f x) :
    ∃ e : L ⊗[K] localIntersection f x ≃ₐ[L] extendedLocal L f x, ∀ i,
      e (1 ⊗ₜ[K] localReduction f x (X i)) =
        localReduction (extendRows L f) (algebraMap K L ∘ x) (X i) := by
  let _ : CommRing (L ⊗[K] localIntersection f x) :=
    Algebra.TensorProduct.instCommRing (R := K) (A := L) (B := localIntersection f x)
  obtain ⟨φ,hφ⟩ := tensor_to_local L f x
  obtain ⟨ψ,hψ⟩ := extend_local_hom L (R := L ⊗[K] localIntersection f x) h
    Algebra.TensorProduct.includeRight
  exact tensor_equiv_of_coordinates (f := f) (x := x) (g := extendRows L f)
    (y := algebraMap K L ∘ x) φ ψ hφ hψ

theorem isolated_scalar_extension (L : Type) [Field L] [Algebra K L] (h : IsIsolatedZero f x) :
    IsIsolatedZero (extendRows L f) (algebraMap K L ∘ x) := by
  let _ : CommRing (L ⊗[K] localIntersection f x) :=
    Algebra.TensorProduct.instCommRing (R := K) (A := L) (B := localIntersection f x)
  let g := extendRows L f
  let y := algebraMap K L ∘ x
  obtain ⟨φ,hφ⟩ := tensor_to_local L f x
  let u : localIntersection f x →ₐ[K] L ⊗[K] localIntersection f x :=
    Algebra.TensorProduct.includeRight
  have hz (i) : eval y (g i) = 0 := by
    rw [show g i = MvPolynomial.map (algebraMap K L) (f i) from rfl,
      Core.mapPoint, h.1, map_zero]
  refine isolated_of_nil hz (nil_of_coordinates (x := y)
    (R := localIntersection g y) (localReduction g y) ?_)
  intro i
  have hn := ((local_nil h (p := X i - C (x i)) (by simp)).map u).map φ
  rw [map_sub, map_sub, map_sub, algHom_C, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K L (L ⊗[K] localIntersection f x), AlgHom.commutes] at hn
  change IsNilpotent (φ (1 ⊗ₜ[K] localReduction f x (X i)) -
    algebraMap L (extendedLocal L f x) (y i)) at hn
  rw [hφ] at hn
  rw [map_sub, algHom_C]
  exact hn

theorem multiplicity_scalar_extension (L : Type) [Field L] [Algebra K L]
    (h : IsIsolatedZero f x) :
    multiplicity (extendRows L f) (algebraMap K L ∘ x) = multiplicity f x := by
  obtain ⟨e,_⟩ := local_tensor_equiv L h
  exact e.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange

end AlgebraicLifting.Projective
