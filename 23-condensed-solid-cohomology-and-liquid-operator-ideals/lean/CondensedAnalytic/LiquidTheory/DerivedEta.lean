import CondensedAnalytic.LiquidTheory.DerivedSolidify
import CondensedAnalytic.LiquidTheory.QuotientVanish
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-! Solidification of the integer Dirac map in the full unbounded
derived category. Both quotient terms are killed, without assuming an
Ext computation. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ
open DerivedCategory DerivedCondensed.Light DerivedCondensed.Examples
open Pretriangulated

lemma lower_exact :
    (ShortComplex.mk boundedDirac toSmall (cokernel.condition _)).ShortExact where
  exact := ShortComplex.exact_cokernel _

lemma upper_exact :
    (ShortComplex.mk incl quotientMap incl_zero).ShortExact where
  exact := ShortComplex.exact_kernel _

theorem exact_inverts {A D : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (G : DerivedCategory A ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
    {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) {h : f ≫ g = 0}
    (hs : (ShortComplex.mk f g h).ShortExact)
    (hz : IsZero (G.obj ((singleFunctor A 0).obj Z))) :
    IsIso (G.map ((singleFunctor A 0).map f)) :=
  (Triangle.isZero₃_iff_isIso₁ _
    (G.map_distinguished _ hs.singleTriangle_distinguished)).mp hz

variable [HasDerivedCategory LightCondAb]

abbrev fromHeart : LightCondAb ⥤ DSolid := singleFunctor LightCondAb 0 ⋙ Lsolid

theorem invert_single_of_derived {F G : LightCondAb ⥤ LightCondAb}
    [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] (τ : F ⟶ G)
    (A : LightCondAb) (h : IsIso (Lsolid.map (τ.mapDerivedCategory.app
      ((singleFunctor LightCondAb 0).obj A)))) :
    IsIso (fromHeart.map (τ.app A)) := by
  rw [NatTrans.mapDerivedCategory_app_singleFunctor_obj, Lsolid.map_comp, Lsolid.map_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ _
    (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _ h)

theorem fromHeart_diff (A : LightCondAb) :
    IsIso (fromHeart.map (difference ▷ A)) :=
  invert_single_of_derived ((tensoringLeft LightCondAb).map (nullSeqSolidOp ℤ))
    A (inverts_tensorDifferential _)

theorem kills_smallQuot : IsZero (fromHeart.obj SmallQuot) :=
  small_zero fromHeart (fromHeart_diff _)

theorem kills_bigQuot : IsZero (fromHeart.obj Big) :=
  big_zero fromHeart (fromHeart_diff _)

theorem derived_eta : IsIso (fromHeart.map eta) := by
  have h₁ := exact_inverts Lsolid boundedDirac toSmall lower_exact kills_smallQuot
  have h₂ := exact_inverts Lsolid incl quotientMap upper_exact kills_bigQuot
  rw [← boundedDirac_incl, fromHeart.map_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- Universality against every complex of the full derived solid locus. -/
theorem derived_universal (K : DerivedCategory LightCondAb) (hK : IsDerivedLightSolid K) :
    Function.Bijective (fun g : (singleFunctor LightCondAb 0).obj Q ⟶ K =>
      (singleFunctor LightCondAb 0).map eta ≫ g) :=
  (derived_inverts_iff _).mp derived_eta K hK

def solidSequence : DSolid := ⟨(singleFunctor LightCondAb 0).obj Q, prodZ_isDerivedLightSolid 0⟩

def derivedNullIso : fromHeart.obj P ≅ solidSequence :=
  have := derived_eta
  let a := asIso (fromHeart.map eta)
  let b := asIso (derivedReflection.counit.app solidSequence)
  a ≪≫ b

theorem derivedNullIso_unit :
    derivedReflection.unit.app ((singleFunctor LightCondAb 0).obj P) ≫
      embedSolid.map derivedNullIso.hom = (singleFunctor LightCondAb 0).map eta := by
  let f := (singleFunctor LightCondAb 0).map eta
  have hn := derivedReflection.unit.naturality f
  let A := (singleFunctor LightCondAb 0).obj P
  change f ≫ derivedReflection.unit.app (embedSolid.obj solidSequence) =
    derivedReflection.unit.app A ≫ embedSolid.map (Lsolid.map f) at hn
  change derivedReflection.unit.app A ≫
    embedSolid.map (Lsolid.map f ≫ derivedReflection.counit.app solidSequence) = f
  erw [Functor.map_comp, ← Category.assoc, ← hn, Category.assoc]
  exact (congrArg (f ≫ ·) (derivedReflection.right_triangle_components solidSequence)).trans
    (Category.comp_id _)

end CondensedAnalytic.LiquidTheory.Dirac
