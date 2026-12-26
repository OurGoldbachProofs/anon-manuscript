import CondensedFrontier.TensorSeries
import DetectionAPI

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI DetectionAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Internal
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory.Pretriangulated
local notation "U" => D₀ ProdZ
variable {p : ℕ}

section
variable {E F V W : Type*}

lemma bij_square (u : E → F) (v : V → W)
    (a : E ≃ V) (b : F ≃ W)
    (h : ∀ t, b (u t) = v (a t)) (hu : Function.Bijective u) : Function.Bijective v := by
  rw [← Function.Bijective.of_comp_iff v a.bijective]
  rw [show v ∘ a = b ∘ u from funext fun t => (h t).symm]
  exact b.bijective.comp hu

end

variable {X Y : DSolid}

lemma generated (X : DSolid) (h : ∀ n : ℤ, Subsingleton (U ⟶ X⟦n⟧)) : IsZero X := by
  have hz : IsZero (embedSolid.obj X) := by
    apply local_generated _ X.property
    intro n
    let e := pointIso ≪≫ (embedSolid.mapIso powerIso).symm
    have := h n
    let t := (derivedLightSolidProperty ℤ).fullyFaithfulι.homEquiv (X := U) (Y := X⟦n⟧)
    exact (t.trans (e.symm.homCongr ((embedSolid.commShiftIso n).app X))).symm.injective.subsingleton
  exact (IsZero.iff_id_eq_zero _).mpr (embedSolid.map_injective (hz.eq_of_tgt _ _))

abbrev back (n : ℤ) (X Y : DSolid) : (X⟦-n⟧ ⟶ Y) ≃ (X ⟶ Y⟦n⟧) :=
  (shiftEquiv DSolid n).symm.toAdjunction.homEquiv X Y

lemma iso_test (f : X ⟶ Y) (h : ∀ n : ℤ, Function.Bijective
    (fun u : U⟦-n⟧ ⟶ X => u ≫ f)) : IsIso f := by
  have hs (n : ℤ) : Function.Bijective (fun u : U ⟶ X⟦n⟧ => u ≫ f⟦n⟧') :=
    bij_square _ _ (back n U X) (back n U Y)
      (fun u => (shiftEquiv DSolid n).symm.toAdjunction.homEquiv_naturality_right u f) (h n)
  obtain ⟨W,u,v,ht,hw⟩ := DetectionAPI.cone U f hs
  exact (Triangle.isZero₃_iff_isIso₁ _ ht).mp (generated W hw)

end CondensedFrontier.Internal
