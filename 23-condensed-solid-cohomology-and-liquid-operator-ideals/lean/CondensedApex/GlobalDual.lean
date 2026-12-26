import CondensedApex.FactorialDual
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Adelic
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
local notation "U" => D₀ ProdZ
local notation "H" => ProfiniteIntegers
variable {X Y : A} {w : ℕ → ℕ}

/-- The orthogonality survives every shifted power test. -/
lemma test (X : A) (hx : IsLightSolid X) (hu : Divisible X) (n : ℤ) :
    Subsingleton ((D₀ X ⊗ U)⟦-n⟧ ⟶ D₀ H) := by
  let B := (Solid.coeff (D₀ X) 0).obj ProdZ
  have hb : IsLightSolid B := (isDerivedLightSolid_iff_homology _).mp (D₀ X ⊗ U).property 0
  have hb' : Divisible B := fun i => functor_scalar (rightDegree ProdZ) _ (hu i)
  let e : D₀ X ⊗ U ≅ C B hb :=
    Tensor.atHeart _ hb (fun _ hn => off_zero hx hn) (Iso.refl B) ≪≫ reflectIso _ hb
  have := no_maps hb (completion_solid factorial_lower) n
    (fun m _ => orthogonal factorial_lower hb' m)
  exact (((shiftFunctor DSolid (-n)).mapIso e).homCongr
    (reflectIso _ (completion_solid factorial_lower))).injective.subsingleton

lemma global_restrict : IsIso (premap (fromHeart.map (Null.map (diagonal factorialBase))) (D₀ H)) := by
  apply premap_test
  intro n
  let X := cZero AdelicQuotient
  have hx : IsLightSolid X := isLightSolid_ihom _ _ (circle_solid factorial_lower)
  let _ := (solidRight (U⟦-n⟧)).shift
  have := (solidRight (U⟦-n⟧)).triangulated
  let F := Lsolid ⋙ tensorRight (U⟦-n⟧)
  let _ := (solidLeft (D₀ X)).shift
  let e := ((tensorLeft (D₀ X)).commShiftIso (-n)).app U
  let b := (shiftFunctor DSolid (-1:ℤ)).mapIso e ≪≫
    ((shiftFunctorAdd' DSolid (-n) (-1) (-(n+1)) (by omega)).app _).symm
  have h := (diagonal_sequence factorial_lower).map_of_exact Null
  apply first_test _ (F.map_distinguished _ h.singleTriangle_distinguished)
  · exact ⟨fun _ _ => (e.homCongr (Iso.refl (D₀ H))).injective
      ((test X hx divisible_null n).elim _ _)⟩
  · exact ⟨fun _ _ => (b.homCongr (Iso.refl (D₀ H))).injective
      ((test X hx divisible_null (n+1)).elim _ _)⟩

def internal_profinite : (ihom (D₀ integers)).obj (D₀ H) ≅ family (D₀ H) :=
  @asIso _ _ _ _ _ global_restrict ≪≫ changeInput (fromHeart.mapIso finiteUnit.symm) _

theorem product_profinite (V : DSolid) :
    Function.Bijective (fun f : V ⟶ (ihom (D₀ integers)).obj (D₀ H) =>
      fun i => f ≫ internal_profinite.hom ≫ sumProjection (D₀ H) i) := by
  have he := (isIso_iff_yoneda_map_bijective _).mp internal_profinite.isIso_hom V
  convert (sum_represented (D₀ H) V).comp he using 1
  funext f i
  exact (Category.assoc _ _ _).symm

end CondensedApex.Adelic
