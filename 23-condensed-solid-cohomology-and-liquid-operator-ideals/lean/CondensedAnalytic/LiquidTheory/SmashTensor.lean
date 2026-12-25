import CondensedAnalytic.LiquidTheory.Smash
import CondensedAnalytic.LiquidTheory.Tensor

/-! The free reduced object of the pointed smash product. -/
noncomputable section
open CategoryTheory Limits LiquidNullSequence MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open DerivedCondensed.Light
namespace CondensedAnalytic.LiquidTheory.Smash

local notation "S" => LiquidNullSequence.Seq

abbrev π : Fr S ⟶ P := cokernel.π base
abbrev σ : P ⟶ Fr S := (nullSeqQuotientModRetract ℤ).i

lemma splitπ : σ ≫ π = 𝟙 P := (nullSeqQuotientModRetract ℤ).retract

lemma reduceπ : π ≫ σ = 𝟙 (Fr S) - FrMap kill := by
  unfold FrMap kill
  rw [Functor.map_comp]
  exact cokernel.π_desc _ _ _

lemma killπ : FrMap kill ≫ π = 0 := by
  unfold FrMap kill
  rw [Functor.map_comp, Category.assoc, cokernel.condition, comp_zero]

def reduce : Fr Square ⟶ P ⊗ P := δ freeProfinite S S ≫ (π ⊗ₘ π)

def includeBoth : P ⊗ P ⟶ Fr Square := (σ ⊗ₘ σ) ≫ μ freeProfinite S S

lemma split_reduce : includeBoth ≫ reduce = 𝟙 (P ⊗ P) := by
  rw [includeBoth, reduce, Category.assoc, μ_δ_assoc, tensorHom_comp_tensorHom,
    splitπ, id_tensorHom_id]

instance reduce_epi : Epi reduce where
  left_cancellation f g e := by
    rw [← Category.id_comp f, ← Category.id_comp g, ← split_reduce,
      Category.assoc, Category.assoc, e]

lemma reduce_first : FrMap first ≫ reduce = 0 := by
  have hz : ((0 : Fr S ⟶ P) ▷ Fr S) = 0 := (tensorRight (Fr S)).map_zero _ _
  unfold FrMap first reduce
  rw [← Category.assoc, ← δ_natural_left, Category.assoc, tensorHom_def,
    ← Category.assoc (freeProfinite.map kill ▷ _), ← comp_whiskerRight, killπ, hz,
    zero_comp, comp_zero]

lemma reduce_second : FrMap second ≫ reduce = 0 := by
  have hz : (Fr S ◁ (0 : Fr S ⟶ P)) = 0 := (tensorLeft (Fr S)).map_zero _ _
  unfold FrMap second reduce
  rw [← Category.assoc, ← δ_natural_right, Category.assoc, tensorHom_def',
    ← Category.assoc (Fr S ◁ _), ← whiskerLeft_comp, killπ, hz, zero_comp, comp_zero]

lemma reduce_include {M : LightCondAb} (u : Fr Square ⟶ M)
    (hl : FrMap first ≫ u = 0) (hr : FrMap second ≫ u = 0) :
    reduce ≫ includeBoth ≫ u = u := by
  have := tensorFreeAdditive S
  have h₁ : (𝟙 (Fr S) - FrMap kill) ▷ Fr S = 𝟙 (Fr S ⊗ Fr S) - FrMap kill ▷ Fr S := by
    change (tensorRight (Fr S)).map (𝟙 _ - _) = _
    rw [Functor.map_sub, CategoryTheory.Functor.map_id]
    rfl
  have h₂ : Fr S ◁ (𝟙 (Fr S) - FrMap kill) = 𝟙 (Fr S ⊗ Fr S) - Fr S ◁ FrMap kill := by
    change (tensorLeft (Fr S)).map (𝟙 _ - _) = _
    rw [Functor.map_sub, CategoryTheory.Functor.map_id]
    rfl
  have h₃ : (FrMap kill ▷ Fr S) ≫ μ freeProfinite S S ≫ u = 0 := by
    rw [← Category.assoc, μ_natural_left, Category.assoc, hl, comp_zero]
  have h₄ : (Fr S ◁ FrMap kill) ≫ μ freeProfinite S S ≫ u = 0 := by
    rw [← Category.assoc, μ_natural_right, Category.assoc, hr, comp_zero]
  rw [reduce, includeBoth, Category.assoc, Category.assoc, ← Category.assoc (π ⊗ₘ π),
    tensorHom_comp_tensorHom, reduceπ, tensorHom_def, h₁, h₂, Category.assoc]
  simp only [Preadditive.sub_comp, Category.id_comp, h₄, sub_zero, h₃, δ_μ_assoc]

def flattened : Fr Square ⟶ P := FrMap collapse ≫ π

lemma flat_zero {X : LightProfinite.{0}} (i : X ⟶ Square)
    (hi : ∀ x, collapse (i x) = OnePoint.infty) : FrMap i ≫ flattened = 0 := by
  let z : X ⟶ Point := CompHausLike.ofHom _ ⟨fun _ => PUnit.unit, continuous_const⟩
  have hz : i ≫ collapse = z ≫ point OnePoint.infty := ConcreteCategory.hom_ext _ _ hi
  unfold flattened FrMap
  rw [← Category.assoc, ← Functor.map_comp, hz, Functor.map_comp, Category.assoc,
    cokernel.condition, comp_zero]

def forward : P ⊗ P ⟶ P := includeBoth ≫ flattened

theorem forward_eq : reduce ≫ forward = flattened :=
  reduce_include _ (flat_zero _ collapse_first) (flat_zero _ collapse_second)

def expanded : Fr S ⟶ P ⊗ P := (descend reduce reduce_first reduce_second).choose

lemma expanded_eq : FrMap collapse ≫ expanded = reduce :=
  (descend reduce reduce_first reduce_second).choose_spec.1

lemma base_expanded : base ≫ expanded = 0 := by
  let i : Point ⟶ Square := CompHausLike.ofHom _
    ⟨fun _ => (OnePoint.infty,OnePoint.infty), continuous_const⟩
  have hi : i ≫ collapse = point OnePoint.infty := ConcreteCategory.hom_ext _ _ fun _ => rfl
  change freeProfinite.map (point OnePoint.infty) ≫ expanded = 0
  rw [← hi, Functor.map_comp, Category.assoc, expanded_eq]
  exact vanishing _ reduce_first reduce_second i (fun _ => rfl)

def backwardMap : P ⟶ P ⊗ P := cokernel.desc base expanded base_expanded

lemma backward_eq : flattened ≫ backwardMap = reduce := by
  rw [flattened, Category.assoc, backwardMap, cokernel.π_desc, expanded_eq]

instance flat_epi : Epi flattened := by
  have : Epi (FrMap collapse) := epi_freeMap _ surj
  unfold flattened
  infer_instance

def smashIso : P ⊗ P ≅ P where
  hom := forward
  inv := backwardMap
  hom_inv_id := by
    apply (cancel_epi reduce).mp
    rw [← Category.assoc, forward_eq, backward_eq, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi flattened).mp
    rw [← Category.assoc, backward_eq, forward_eq, Category.comp_id]

/-- The solid tensor square of the countable power of ℤ. -/
def solidSquare :
    (show SolidMon from solidProd) ⊗ (show SolidMon from solidProd) ≅
    (show SolidMon from solidProd) :=
  let e : monoidalReflection.obj P ≅ (show SolidMon from solidProd) := solidifyNull
  (e.symm ⊗ᵢ e.symm) ≪≫ μIso monoidalReflection P P ≪≫
    monoidalReflection.mapIso smashIso ≪≫ e

end CondensedAnalytic.LiquidTheory.Smash
