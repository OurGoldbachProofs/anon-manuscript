import CondensedApex.ShiftDual
import CondensedFrontier.TensorField
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.Field
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedDeepExt.Solid hiding coord assemble assemble_coord
open CondensedFrontier.Internal DetectionAPI
attribute [local instance] HasDerivedCategory.standard
local notation "I" => (𝟙_ DSolid)
local notation "P₀" => LiquidNullSequence.Free Point
variable {p : ℕ} {X Y : A}

variable {E V B W : DSolid}

lemma swap_iso (u : B ⟶ E) (h : IsIso (E ◁ u)) : IsIso (u ▷ E) := by
  have he := BraidedCategory.braiding_naturality_right E u
  rw [show u ▷ E = (β_ E B).inv ≫ (E ◁ u) ≫ (β_ E E).hom from by
    rw [he,Iso.inv_hom_id_assoc]]
  infer_instance

lemma faithful_on_target (u : B ⟶ E) (e : B ≅ I) (hv : IsIso (V ◁ u))
    (f g : W ⟶ V) (he : f ▷ E = g ▷ E) : f = g := by
  have t : f ▷ B = g ▷ B := by
    apply (cancel_mono (V ◁ u)).mp
    rw [← whisker_exchange,← whisker_exchange,he]
  have t' : f ▷ I = g ▷ I := by
    apply (cancel_epi (W ◁ e.hom)).mp
    rw [whisker_exchange,whisker_exchange,t]
  apply (cancel_epi (ρ_ W).hom).mp
  rw [← rightUnitor_naturality,← rightUnitor_naturality,t']

lemma scalar_bij (u : B ⟶ E) (e : B ≅ I) (hu : IsIso (E ◁ u)) (hv : IsIso (V ◁ u))
    (W : DSolid) :
    Function.Bijective (fun f : E ⊗ W ⟶ V => (u ▷ W) ≫ f) := by
  have := swap_iso u hu
  constructor
  · intro f g h
    apply faithful_on_target u e hv
    have hi : IsIso ((u ▷ W) ▷ E) := by
      have ha : IsIso (u ▷ (W ⊗ E)) := by
        have hb : IsIso (u ▷ (E ⊗ W)) := by
          have t := associator_naturality_left u E W
          have : IsIso ((α_ B E W).hom ≫ u ▷ (E ⊗ W)) := by rw [← t]; infer_instance
          exact IsIso.of_isIso_comp_left (α_ B E W).hom _
        have : IsIso (B ◁ (β_ E W).hom ≫ u ▷ (W ⊗ E)) := by
          rw [whisker_exchange]; infer_instance
        exact IsIso.of_isIso_comp_left (B ◁ (β_ E W).hom) _
      have : IsIso (((u ▷ W) ▷ E) ≫ (α_ E W E).hom) := by
        rw [associator_naturality_left]; infer_instance
      exact IsIso.of_isIso_comp_right _ (α_ E W E).hom
    apply (cancel_epi ((u ▷ W) ▷ E)).mp
    change (u ▷ W) ≫ f = (u ▷ W) ≫ g at h
    rw [← comp_whiskerRight,← comp_whiskerRight,h]
  intro f
  let t := (λ_ W).inv ≫ (e.inv ▷ W) ≫ f
  refine ⟨(β_ E W).hom ≫ (t ▷ E) ≫ inv (V ◁ u) ≫ V ◁ e.hom ≫ (ρ_ V).hom,?_⟩
  change (u ▷ W) ≫ _ = _
  rw [← Category.assoc,BraidedCategory.braiding_naturality_left,Category.assoc,
    ← Category.assoc (W ◁ u),whisker_exchange,Category.assoc,IsIso.hom_inv_id_assoc,
    ← Category.assoc (t ▷ B),← whisker_exchange,Category.assoc,rightUnitor_naturality,
    ← Category.assoc,← BraidedCategory.braiding_naturality_left,Category.assoc,
    braiding_tensorUnit_left]
  unfold t
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,← comp_whiskerRight,e.hom_inv_id,id_whiskerRight,Category.id_comp]

def scalarDual (u : B ⟶ E) (e : B ≅ I) (hu : IsIso (E ◁ u)) (hv : IsIso (V ◁ u)) :
    (ihom E).obj V ≅ V :=
  have := premap_test u V (fun _ => scalar_bij u e hu hv _)
  asIso (premap u V) ≪≫ changeInput e _ ≪≫ dualUnit _

end CondensedApex.Field
