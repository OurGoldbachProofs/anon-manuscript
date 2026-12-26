import CondensedFrontier.TensorNull

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

variable {p : ℕ}

/-- The null functor commutes with the free telescope used to invert p. -/
lemma invert_null (hp : 2 ≤ p) (X : DSolid) (h : IsIso (p • 𝟙 X)) :
    IsIso (X ◁ fromHeart.map (Null.map (localUnit p))) := by
  let _ := (solidLeft X).shift
  have := (solidLeft X).triangulated
  have : Lsolid.IsLeftAdjoint := ⟨_,⟨derivedReflection⟩⟩
  have : (tensorLeft X).IsLeftAdjoint := ⟨_,⟨solidAdjunction X⟩⟩
  have := CondensedAnalytic.LiquidTheory.derived_null_sums ℕ
  let F := Null.mapDerivedCategory ⋙ Lsolid ⋙ tensorLeft X
  have hw (i : ℕ) : IsIso (p • 𝟙 (F.obj ((singleFunctor A 0).obj (disc ℤ)))) := by
    let W := Lsolid.obj (Null.mapDerivedCategory.obj ((singleFunctor A 0).obj (disc ℤ)))
    let R := tensorRight W
    let _ := (solidRight W).shift
    have := (solidRight W).triangulated
    change IsIso (p • 𝟙 (R.obj X))
    rw [← R.map_id,← R.map_nsmul]
    infer_instance
  have hr := telescope_derived (w := fun _ => p) (loc_sequence hp) (loc_step hp) F hw
  rw [loc_begin hp] at hr
  have hs : IsIso (F.map ((singleFunctor A 0).map (localUnit p))) := by
    rw [localUnit,Functor.map_comp,Functor.map_comp]
    infer_instance
  let e := Functor.isoWhiskerRight (Null.mapDerivedCategorySingleFunctor 0)
    (Lsolid ⋙ tensorLeft X)
  have hn := e.hom.naturality (localUnit p)
  have hi : IsIso ((Null ⋙ singleFunctor A 0 ⋙ Lsolid ⋙ tensorLeft X).map (localUnit p)) := by
    have h₁ : IsIso ((singleFunctor A 0 ⋙ Null.mapDerivedCategory ⋙ Lsolid ⋙ tensorLeft X).map
        (localUnit p)) := hs
    rw [show (Null ⋙ singleFunctor A 0 ⋙ Lsolid ⋙ tensorLeft X).map (localUnit p) =
      e.inv.app Z ≫ (singleFunctor A 0 ⋙ Null.mapDerivedCategory ⋙ Lsolid ⋙ tensorLeft X).map
        (localUnit p) ≫ e.hom.app _ from by
        erw [hn,e.inv_hom_id_app_assoc]; rfl]
    infer_instance
  exact hi

lemma invert_primary (hp : 2 ≤ p) :
    IsZero (D₀ (disc (Loc p)) ⊗ D₀ (cZero (disc (Primary p)))) :=
  (covanish _ ((local_base_exact p).map_of_exact Null)).mpr
    (invert_null hp _ (scalar_map (discrete_mul_iso (loc_mul hp))))

def invert_integral (hp : 2 ≤ p) :
    D₀ (integral p) ⊗ D₀ (disc (Loc p)) ≅ D₀ (rational p) :=
  have h : IsIso (p • 𝟙 (rational p)) := by
    have := local_mul_iso hp
    have e := Functor.map_isIso Null (p • 𝟙 (LocalField p))
    rw [Functor.map_nsmul,Null.map_id] at e
    exact e
  have := loc_tensor_invert hp _ (scalar_map h)
  β_ _ _ ≪≫ killThird _ ((local_exact_h p).map_of_exact Null) (invert_primary hp) ≪≫
    β_ _ _ ≪≫ (asIso (D₀ (rational p) ◁ fromHeart.map (localUnit p))).symm ≪≫ cancelUnit _

def integral_field (hp : 2 ≤ p) :
    D₀ (integral p) ⊗ D₀ (LocalField p) ≅ D₀ (rational p) :=
  (Iso.refl _ ⊗ᵢ (invertPrime hp).symm) ≪≫ (α_ _ _ _).symm ≪≫
    (integral_absorb hp ⊗ᵢ Iso.refl _) ≪≫ invert_integral hp

end CondensedFrontier.Tensor
