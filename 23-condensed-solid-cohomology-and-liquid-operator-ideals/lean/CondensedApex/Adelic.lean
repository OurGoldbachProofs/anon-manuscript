import CondensedApex.LocalFactor
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Adelic
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)

open CondensedDeepExt.Solid CondensedFrontier.Tensor
attribute [local instance] HasDerivedCategory.standard

lemma null_localization (X : DSolid) (h : ∀ i : ℕ, i ≠ 0 → IsIso (i • 𝟙 X)) :
    IsIso (X ◁ fromHeart.map (Null.map adeleUnit)) := by
  let _ := (solidLeft X).shift
  have := (solidLeft X).triangulated
  have : Lsolid.IsLeftAdjoint := ⟨_,⟨derivedReflection⟩⟩
  have : (tensorLeft X).IsLeftAdjoint := ⟨_,⟨solidAdjunction X⟩⟩
  have := CondensedAnalytic.LiquidTheory.derived_null_sums ℕ
  let F := Null.mapDerivedCategory ⋙ Lsolid ⋙ tensorLeft X
  have hw (i : ℕ) : IsIso (factorialBase i • 𝟙 (F.obj ((singleFunctor A 0).obj (disc ℤ)))) := by
    let W := Lsolid.obj (Null.mapDerivedCategory.obj ((singleFunctor A 0).obj (disc ℤ)))
    have := h _ (factorial_ne i)
    change IsIso (factorialBase i • 𝟙 ((tensorRight W).obj X))
    rw [← (tensorRight W).map_id,← (tensorRight W).map_nsmul]
    infer_instance
  have hr := telescope_derived rational_sequence summand_relation F hw
  rw [summand_zero_rational] at hr
  have hs : IsIso (F.map ((singleFunctor A 0).map adeleUnit)) := by
    rw [adeleUnit,Functor.map_comp,Functor.map_comp]
    infer_instance
  let e := Functor.isoWhiskerRight (Null.mapDerivedCategorySingleFunctor 0)
    (Lsolid ⋙ tensorLeft X)
  have hn := e.hom.naturality adeleUnit
  change IsIso ((Null ⋙ singleFunctor A 0 ⋙ Lsolid ⋙ tensorLeft X).map adeleUnit)
  have h₁ : IsIso ((singleFunctor A 0 ⋙ Null.mapDerivedCategory ⋙ Lsolid ⋙ tensorLeft X).map
      adeleUnit) := hs
  rw [show (Null ⋙ singleFunctor A 0 ⋙ Lsolid ⋙ tensorLeft X).map adeleUnit =
    e.inv.app Z ≫ (singleFunctor A 0 ⋙ Null.mapDerivedCategory ⋙ Lsolid ⋙ tensorLeft X).map
      adeleUnit ≫ e.hom.app _ from by
      erw [hn,e.inv_hom_id_app_assoc]; rfl]
  infer_instance

def adeles_fraction : D₀ integers ⊗ D₀ (disc ℚ) ≅ D₀ adeles :=
  have h := fun i hi => scalar_map (functor_scalar Null i (adele_mul_iso i hi))
  have z : IsZero (D₀ (disc ℚ) ⊗ D₀ (cZero (disc RatModInt))) :=
    (covanish _ (adele_base_exact.map_of_exact Null)).mpr
      (null_localization _ (fun j hj => scalar_map (rational_mul_iso j hj)))
  β_ _ _ ≪≫ killThird _ (adele_exact_h.map_of_exact Null) z ≪≫ β_ _ _ ≪≫ scalarCancel _ h

def finite_place (p : Nat.Primes) :
    D₀ adeles ⊗ D₀ (Adic p.val) ≅ D₀ (rational p.val) :=
  (adeles_fraction.symm ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ β_ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ (integral_place p ⊗ᵢ Iso.refl _) ≪≫
      ((integral_absorb p.2.two_le).symm ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _ ≪≫
        (Iso.refl _ ⊗ᵢ adicRational p.2) ≪≫ integral_field p.2.two_le

theorem places (p : Nat.Primes) :
    Nonempty (C integers (isLightSolid_ihom _ _ (completion_solid factorial_lower)) ⊗ Hp p.2 ≅
      C (integral p.val) (integral_solid p.2.two_le)) ∧
    Nonempty (C adeles (isLightSolid_ihom _ _ adele_solid) ⊗ Hp p.2 ≅
      C (rational p.val) (rational_solid p.2.two_le)) :=
  ⟨⟨asHeart _ _ _ (integral_place p)⟩,⟨asHeart _ _ _ (finite_place p)⟩⟩

end CondensedApex.Adelic
