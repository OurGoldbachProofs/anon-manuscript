import AlgebraicLifting.Projective.LocalLift
import AlgebraicLifting.Core.Selection

/-! # Local intersections under base change of the ground field -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Projective

open MvPolynomial MixedVolume

open scoped TensorProduct

variable {ι K L : Type} [Field K] [Field L] [Algebra K L]
  {f : ι → MvPolynomial ι K} {x : ι → K}

abbrev extendRows (L : Type) [Field L] [Algebra K L] (f : ι → MvPolynomial ι K) :=
  fun i => MvPolynomial.map (algebraMap K L) (f i)

abbrev extendedLocal (L : Type) [Field L] [Algebra K L]
    (f : ι → MvPolynomial ι K) (x : ι → K) :=
  localIntersection (extendRows L f) (algebraMap K L ∘ x)

theorem tensor_lift_local {R : Type} [CommRing R] [Algebra L R]
    (q : MvPolynomial ι L →ₐ[L] R)
    (hq : ∀ p, eval (algebraMap K L ∘ x) p ≠ 0 → IsUnit (q p))
    (hrow : ∀ i, q (extendRows L f i) = 0) :
    ∃ ψ : L ⊗[K] localIntersection f x →ₐ[L] R, ∀ i,
      ψ (1 ⊗ₜ[K] localReduction f x (X i)) = q (X i) := by
  let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
  have _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : MvPolynomial ι K →ₐ[K] R := aeval (q ∘ X)
  have he (p) : φ p = q (MvPolynomial.map (algebraMap K L) p) := by
    exact (aeval_map_algebraMap L (q ∘ X) p).symm.trans
      (DFunLike.congr_fun (aeval_unique q).symm _)
  have hu (p) (hp : eval x p ≠ 0) : IsUnit (φ p) := by
    rw [he]
    exact hq _ (by rw [Core.mapPoint]; exact (map_ne_zero _).mpr hp)
  have hz (i) : φ (f i) = 0 := by
    rw [he]
    exact hrow i
  obtain ⟨u,hu'⟩ := local_lift (f := f) (x := x) (R := R) φ hu hz
  let ψ := Algebra.TensorProduct.lift (Algebra.ofId L R) u (fun _ _ => Commute.all _ _)
  refine ⟨ψ, fun i => ?_⟩
  rw [show ψ (1 ⊗ₜ[K] localReduction f x (X i)) =
    Algebra.ofId L R 1 * u (localReduction f x (X i)) from
      Algebra.TensorProduct.lift_tmul _ _ _ _ _, map_one, one_mul, hu', he, map_X]

/-- Scalar extension of the polynomial coordinates supplies a canonical
map from the tensor product to the new local intersection. -/
theorem tensor_to_local (L : Type) [Field L] [Algebra K L]
    (f : ι → MvPolynomial ι K) (x : ι → K) :
    ∃ ψ : L ⊗[K] localIntersection f x →ₐ[L] extendedLocal L f x, ∀ i,
      ψ (1 ⊗ₜ[K] localReduction f x (X i)) =
        localReduction (extendRows L f) (algebraMap K L ∘ x) (X i) :=
  tensor_lift_local (R := extendedLocal L f x) (f := f) (x := x)
    (localReduction (extendRows L f) (algebraMap K L ∘ x))
    (fun _ h => local_unit _ h)
    (local_row _ _)

variable [Fintype ι]

theorem units_of_nil_coordinates {R : Type} [CommRing R] [Algebra L R]
    {y : ι → L} (φ : MvPolynomial ι L →ₐ[L] R)
    (hn : ∀ i, IsNilpotent (φ (X i - C (y i))))
    (p : MvPolynomial ι L) (hp : eval y p ≠ 0) : IsUnit (φ p) := by
  have hn' := nil_of_coordinates φ hn (p - C (eval y p)) (by simp)
  rw [map_sub, algHom_C] at hn'
  have hu := (isUnit_iff_ne_zero.mpr hp).map (algebraMap L R)
  simpa only [sub_add_cancel] using hn'.isUnit_add_right_of_commute hu (Commute.all _ _)

/-- Extension to any algebra on which the original local algebra acts.
Nilpotent coordinate differences keep all new denominators invertible. -/
theorem extend_local_hom (L : Type) [Field L] [Algebra K L]
    {R : Type} [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R]
    (h : IsIsolatedZero f x) (u : localIntersection f x →ₐ[K] R) :
    ∃ ψ : extendedLocal L f x →ₐ[L] R, ∀ i,
      ψ (localReduction (extendRows L f) (algebraMap K L ∘ x) (X i)) =
        u (localReduction f x (X i)) := by
  let φ := u.comp (localReduction f x)
  let v := aeval (R := L) (φ ∘ X)
  have he (p : MvPolynomial ι K) : v (MvPolynomial.map (algebraMap K L) p) = φ p := by
    exact (aeval_map_algebraMap L (φ ∘ X) p).trans (DFunLike.congr_fun (aeval_unique φ).symm _)
  have hn (i) : IsNilpotent (v (X i - C ((algebraMap K L ∘ x) i))) := by
    have e := he (X i - C (x i))
    rw [map_sub, map_C, map_X] at e
    rw [Function.comp_apply, e]
    exact (local_nil h (p := X i - C (x i)) (by simp)).map u
  have hz (i) : v (extendRows L f i) = 0 := by
    rw [extendRows, he, AlgHom.comp_apply, local_row, map_zero]
  obtain ⟨ψ,hψ⟩ := local_lift (x := algebraMap K L ∘ x) (f := extendRows L f) v
    (units_of_nil_coordinates v hn) hz
  exact ⟨ψ,fun i => (hψ _).trans (aeval_X _ i)⟩

end AlgebraicLifting.Projective
