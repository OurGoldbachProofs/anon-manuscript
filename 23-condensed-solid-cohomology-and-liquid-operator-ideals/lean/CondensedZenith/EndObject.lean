import CondensedZenith.EndKernel
import CondensedZenith.EndExact
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedApex.Division CategoryTheory.Abelian
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Endomorphism
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard copies_limits copies_colimits power_add
variable {p : ℕ} {X Y : A}

local notation "U" => D₀ ProdZ
open CategoryTheory.Pretriangulated

def comparison (hp : 2 ≤ p) : D₀ (ringObject hp) ⟶ dual p (corona p) :=
  (lift_over hp (fromHeart.map (kernel.ι (restrictToGenerators hp)) ≫ (series_model hp).inv)
    (by rw [Category.assoc]; exact (restrict_zero hp _).mp (kernel.condition _))).choose

lemma comparison_apply (hp : 2 ≤ p) :
    comparison hp ≫ restrictB p ≫ (series_model hp).hom =
      fromHeart.map (kernel.ι (restrictToGenerators hp)) := by
  have e := (lift_over hp (fromHeart.map (kernel.ι (restrictToGenerators hp)) ≫
    (series_model hp).inv) (by rw [Category.assoc]; exact (restrict_zero hp _).mp (kernel.condition _))).choose_spec
  change _ = comparison hp ≫ restrictB p at e
  rw [← Category.assoc,← e,Category.assoc,Iso.inv_hom_id,Category.comp_id]

lemma comparison_zero (hp : 2 ≤ p) :
    Function.Bijective (fun u : U ⟶ D₀ (ringObject hp) => u ≫ comparison hp) := by
  constructor
  · intro u v h
    obtain ⟨g,rfl⟩ := (arrows (solid_ring hp) (X := ProdZ)).surjective u
    obtain ⟨k,rfl⟩ := (arrows (solid_ring hp) (X := ProdZ)).surjective v
    apply congrArg
    apply (cancel_mono (kernel.ι (restrictToGenerators hp))).mp
    apply (arrows (null_solid hp)).injective
    change _ ≫ comparison hp = _ ≫ comparison hp at h
    rw [arrows_apply,arrows_apply,fromHeart.map_comp,fromHeart.map_comp,← comparison_apply,
      ← arrows_apply (solid_ring hp) g,← arrows_apply (solid_ring hp) k,
      ← Category.assoc,← Category.assoc,h,Category.assoc,Category.assoc]
  intro x
  obtain ⟨g,hg⟩ := (arrows (null_solid hp) (X := ProdZ)).surjective
    (x ≫ restrictB p ≫ (series_model hp).hom)
  rw [arrows_apply] at hg
  have hz : g ≫ restrictToGenerators hp = 0 := by
    rw [restrict_zero,hg,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,restrictB,
      ← pre_comp,← fromHeart.map_comp]
    have hv : embedding p ≫ ontoQ p = 0 := cokernel.condition _
    rw [hv,fromHeart.map_zero,pre_zero,comp_zero]
  refine ⟨fromHeart.map (kernel.lift _ g hz),?_⟩
  apply injective hp (Iso.refl _)
  apply (cancel_mono (series_model hp).hom).mp
  change ((_ ≫ _) ≫ _) ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc,Category.assoc,comparison_apply,← fromHeart.map_comp,
    kernel.lift_ι,hg,Category.assoc]

theorem comparison_iso (hp : 2 ≤ p) : IsIso (comparison hp) := by
  apply iso_test
  intro n
  by_cases hn : n = 0
  · subst n
    rw [neg_zero]
    let e := (shiftFunctorZero DSolid ℤ).app U
    apply bij_square _ _ (e.symm.homCongr (Iso.refl _)) (e.symm.homCongr (Iso.refl _))
      _ (comparison_zero hp)
    intro t
    simp [Iso.homCongr_apply]
  exact ⟨fun _ _ _ => (off (solid_ring hp) n hn).elim _ _,
    fun _ => ⟨0,(outside hp n hn).elim _ _⟩⟩

/-- The internal endomorphism object of the quotient in the solid derived category. -/
def internal_end (hp : 2 ≤ p) :
    (ihom (atQ hp)).obj (atQ hp) ≅ C (ringObject hp) (solid_ring hp) :=
  changeInput (reflectIso _ _).symm _ ≪≫ (ihom _).mapIso (reflectIso _ _).symm ≪≫
    (@asIso _ _ _ _ _ (comparison_iso hp)).symm ≪≫ reflectIso _ _

theorem self_ext (hp : 2 ≤ p) (n : ℕ) :
    Subsingleton (Ext.{0} (corona p) (corona p) (n+1)) :=
  have := integerExt (ringObject hp) n
  (CondensedApex.Field.identify (corona_solid hp) (corona_solid hp) (solid_ring hp)
    (@asIso _ _ _ _ _ (comparison_iso hp)).symm (n+1)).injective.subsingleton

theorem external_end (hp : 2 ≤ p) :
    SingleHom (corona p) (corona p) 0 (corona p ⟶ corona p) :=
  (pure_zero (AddEquiv.refl _) (self_ext hp)).single

end CondensedZenith.Endomorphism
