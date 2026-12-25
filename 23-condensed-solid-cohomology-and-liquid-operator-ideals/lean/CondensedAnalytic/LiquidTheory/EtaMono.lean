import CondensedAnalytic.LiquidTheory.AtomSeparation

/-! Separate free sections after pulling them back to the image sieve
of the raw presheaf. This step cannot be replaced by a pointwise check
on an arbitrary light sheaf. -/
noncomputable section
open CategoryTheory Limits Opposite LiquidNullSequence
namespace CondensedAnalytic.LiquidTheory.Atoms

local notation "J" => coherentTopology LightProfinite
local notation "S" => LiquidNullSequence.Seq

abbrev raw (X : LightProfinite.{0}) := X.toCondensed.obj ⋙ ModuleCat.free ℤ

def evaluateRaw (T X : LightProfinite.{0}) : ((T ⟶ X) →₀ ℤ) →+ (Fr T ⟶ Fr X) :=
  (freeSectionEquiv T (Fr X)).symm.toAddMonoidHom.comp
    ((toSheafify J (raw X)).app (op T)).hom.toAddMonoidHom

lemma free_generator {T X : LightProfinite.{0}} (a : T ⟶ X) :
    evaluateRaw T X (Finsupp.single a 1) = FrMap a := by
  apply (freeSectionEquiv T (Fr X)).injective
  change freeSectionEquiv T (Fr X) ((freeSectionEquiv T (Fr X)).symm
    ((toSheafify J (raw X)).app (op T) (Finsupp.single a 1))) = _
  erw [AddEquiv.apply_symm_apply]
  let adj := LightCondensed.freeForgetAdjunction ℤ
  have ha : adj.homEquiv T.toCondensed (Fr X) (FrMap a) =
      lightProfiniteToLightCondSet.map a ≫ adj.unit.app X.toCondensed := by
    have h := adj.homEquiv_naturality_left (lightProfiniteToLightCondSet.map a)
      (𝟙 ((LightCondensed.free ℤ).obj X.toCondensed))
    rw [Category.comp_id, Adjunction.homEquiv_id] at h
    exact h
  change _ = (coherentTopology LightProfinite.{0}).yonedaEquiv
    (adj.homEquiv T.toCondensed (Fr X) (FrMap a))
  erw [ha, GrothendieckTopology.yonedaEquiv_apply, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app]
  unfold adj LightCondensed.freeForgetAdjunction
  erw [Sheaf.adjunction_unit_app_hom]
  change _ = ((toSheafify J (raw X)).app (op T)) (Finsupp.single (𝟙 T ≫ a) 1)
  rw [Category.id_comp]

lemma raw_packet (T : LightProfinite.{0}) (z : (T ⟶ S) →₀ ℤ) :
    evaluateRaw T S z ≫ cokernel.π base = packet z.support z (fun a => a) := by
  have hz : (∑ a ∈ z.support, z a • Finsupp.single a (1 : ℤ)) = z := by
    simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.sum_single z
  calc
    _ = evaluateRaw T S (∑ a ∈ z.support, z a • Finsupp.single a (1 : ℤ)) ≫
        cokernel.π base := by rw [hz]
    _ = _ := by
      rw [map_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_zsmul, Preadditive.zsmul_comp, free_generator]

lemma check_raw {T X : LightProfinite.{0}} {M : LightCondAb} (f : Fr T ⟶ Fr X)
    (u : Fr T ⟶ M)
    (h : ∀ {U : LightProfinite.{0}} (p : U ⟶ T) (z : (U ⟶ X) →₀ ℤ),
      FrMap p ≫ f = evaluateRaw U X z → FrMap p ≫ u = 0) : u = 0 := by
  apply (freeSectionEquiv T M).injective
  let x := freeSectionEquiv T (Fr X) f
  let q := toSheafify J (raw X)
  have hs := Presheaf.imageSieve_mem J q (U := op T) x
  apply M.property.isSeparated T _ hs
  intro U p hp
  obtain ⟨z,hz⟩ := hp
  have he : FrMap p ≫ f = evaluateRaw U X z := by
    apply (freeSectionEquiv U (Fr X)).injective
    rw [freeSectionEquiv_natural]
    exact hz.symm.trans ((freeSectionEquiv U (Fr X)).apply_symm_apply _).symm
  rw [← freeSectionEquiv_natural, ← freeSectionEquiv_natural, h p z he, comp_zero]

lemma section_zero {T : LightProfinite.{0}} (u : Fr T ⟶ P) (h : u ≫ eta = 0) : u = 0 := by
  apply check_raw (u ≫ Smash.σ) u
  intro U p z hz
  have he : FrMap p ≫ u = packet z.support z (fun a => a) := by
    rw [← raw_packet, ← hz, Category.assoc, Category.assoc, Smash.splitπ, Category.comp_id]
  rw [he]
  apply packet_separated
  rw [← he, Category.assoc, h, comp_zero]

instance eta_mono : Mono eta := by
  apply (Preadditive.mono_iff_cancel_zero _).mpr
  intro M f hf
  apply hom_ext_freeSections
  intro T u
  rw [comp_zero]
  exact section_zero _ (by rw [Category.assoc, hf, comp_zero])

end CondensedAnalytic.LiquidTheory.Atoms
