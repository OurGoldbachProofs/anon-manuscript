import CondensedAnalytic.LiquidTheory.TriReflection
import CondensedAnalytic.LiquidTheory.CompactNull

/-! The unbounded triangulated left adjoint for light solidification
over ℤ. The shift, counit and natural test maps are those of Phase A. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory DerivedCategory
open DerivedCondensed.Light

namespace CondensedAnalytic.LiquidTheory

section
variable [HasDerivedCategory LightCondAb]

abbrev DSolid := (derivedLightSolidProperty ℤ).FullSubcategory

abbrev embedSolid : DSolid ⥤ DerivedCategory LightCondAb := (derivedLightSolidProperty ℤ).ι

abbrev tensorDifferential :=
  ((tensoringLeft LightCondAb).map (nullSeqSolidOp ℤ)).mapDerivedCategory

theorem tensor_test (X : DerivedCategory LightCondAb) :
    (derivedLightSolidProperty ℤ).isLocal (tensorDifferential.app X) :=
  fun M hM => ((isDerivedEndoLocal_iff_hom_bijective (nullSeqSolidOp ℤ) M).mp hM) X

instance derivedReflective : embedSolid.IsRightAdjoint := by
  have := light_derived_sums ℕ
  have := derived_null_sums ℕ
  exact Telescope.inclusion_right (derivedLightSolidProperty ℤ) (derivedTensorNullSeqAdjunction ℤ)
    tensorDifferential (derivedInternalHomPre (nullSeqSolidOp ℤ))
    tensor_test (fun _ h => h)
    (derivedTensorInternalHomAdjunction_pre_mate (nullSeqSolidOp ℤ))

def Lsolid : DerivedCategory LightCondAb ⥤ DSolid := embedSolid.leftAdjoint

def derivedReflection : Lsolid ⊣ embedSolid := Adjunction.ofIsRightAdjoint embedSolid

instance LsolidShift : Lsolid.CommShift ℤ := derivedReflection.leftAdjointCommShift ℤ

instance derivedReflectionShift : derivedReflection.CommShift ℤ :=
  derivedReflection.commShift_of_rightAdjoint ℤ

instance LsolidTriangulated : Lsolid.IsTriangulated :=
  derivedReflection.isTriangulated_leftAdjoint

theorem reflectionExact : derivedReflection.IsTriangulated :=
  Adjunction.IsTriangulated.mk'' _

theorem derived_unit_local (X : DerivedCategory LightCondAb) :
    (derivedLightSolidProperty ℤ).isLocal (derivedReflection.unit.app X) :=
  fun M hM => ObjectProperty.isLocal_adj_unit_app derivedReflection X M ⟨⟨M,hM⟩,rfl⟩

theorem derived_inverts_iff {X Y : DerivedCategory LightCondAb} (u : X ⟶ Y) :
    IsIso (Lsolid.map u) ↔ (derivedLightSolidProperty ℤ).isLocal u := by
  rw [← ObjectProperty.isLocal_iff_isIso_map derivedReflection u]
  exact ⟨fun h M hM => h M ⟨⟨M,hM⟩,rfl⟩, by rintro h _ ⟨N,rfl⟩; exact h _ N.2⟩

theorem inverts_tensorDifferential (X : DerivedCategory LightCondAb) :
    IsIso (Lsolid.map (tensorDifferential.app X)) :=
  (derived_inverts_iff _).mpr (tensor_test X)

def solidCounit : embedSolid ⋙ Lsolid ≅ 𝟭 DSolid := asIso derivedReflection.counit

end
end CondensedAnalytic.LiquidTheory
