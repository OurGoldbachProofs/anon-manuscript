import CondensedAnalytic.LiquidTheory.CoherentColimits
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Adjunction.Reflective

/-! Orthogonal reflection in the category of light condensed abelian groups.
The family is indexed by a small skeleton; the local condition is internal. -/
noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Cardinal
open LiquidNullSequence DerivedCondensed.Examples DerivedCondensed.Light

namespace CondensedAnalytic.LiquidTheory

attribute [local instance] fact_isRegular_aleph0

abbrev reps := SmallModel.{0} LightProfinite.{0}

abbrev reprS (i : reps) := (equivSmallModel.{0} LightProfinite.{0}).inverse.obj i

def tests : MorphismProperty LightCondAb :=
  MorphismProperty.ofHoms fun i : reps => nullSeqSolidOp ℤ ▷ LiquidNullSequence.Free (reprS i)

def solid : ObjectProperty LightCondAb := fun M => IsLightSolid M

theorem tests_local : tests.isLocal = solid := by
  ext M
  constructor
  · intro h
    apply iso_pre_of_points
    intro S
    let E := equivSmallModel.{0} LightProfinite.{0}
    let i := E.functor.obj S
    let a : LiquidNullSequence.Free S ≅ LiquidNullSequence.Free (reprS i) :=
      freeProfinite.mapIso (E.unitIso.app S)
    let b := (tensorLeft P).mapIso a
    have hp : Function.Bijective
        (fun g : P ⊗ LiquidNullSequence.Free (reprS i) ⟶ M =>
          (nullSeqSolidOp ℤ ▷ LiquidNullSequence.Free (reprS i)) ≫ g) :=
      h _ (MorphismProperty.ofHoms.mk i)
    let e := b.homCongr (Iso.refl M)
    refine bijective_via e e ?_ hp
    intro g
    change b.inv ≫ ((nullSeqSolidOp ℤ ▷ _) ≫ g) ≫ 𝟙 M =
      (nullSeqSolidOp ℤ ▷ _) ≫ b.inv ≫ g ≫ 𝟙 M
    change (P ◁ a.inv) ≫ _ = (nullSeqSolidOp ℤ ▷ _) ≫ (P ◁ a.inv) ≫ _
    exact (congrArg ((P ◁ a.inv) ≫ ·) (Category.assoc (nullSeqSolidOp ℤ ▷ _) g (𝟙 M))).trans
      (whisker_exchange_assoc (nullSeqSolidOp ℤ) a.inv (g ≫ 𝟙 M))
  · rintro h _ _ _ ⟨i⟩
    exact pre_bijective_of_iso _ _ h

instance inclusion_right : solid.ι.IsRightAdjoint := by
  rw [← tests_local]
  have : MorphismProperty.IsSmall.{0} tests := by unfold tests; infer_instance
  have : HasColimitsOfSize.{0, 0} LightCondAb := IsGrothendieckAbelian.hasColimits _
  apply tests.isRightAdjoint_ι_isLocal ℵ₀
  rintro _ _ _ ⟨i⟩
  exact ⟨probe_finitelyPresentable _, probe_finitelyPresentable _⟩

abbrev Solid := solid.FullSubcategory

def solidify : LightCondAb ⥤ Solid := solid.ι.leftAdjoint

def reflection : solidify ⊣ solid.ι := Adjunction.ofIsRightAdjoint solid.ι

abbrev forgetSolid : Solid ⥤ LightCondAb := solid.ι

/-- A genuine natural reflection on the whole heart. -/
theorem unit_local (X : LightCondAb) : solid.isLocal (reflection.unit.app X) := by
  intro M hM
  exact ObjectProperty.isLocal_adj_unit_app reflection X M ⟨⟨M, hM⟩, rfl⟩

theorem inverts_iff {X Y : LightCondAb} (f : X ⟶ Y) :
    IsIso (solidify.map f) ↔ solid.isLocal f := by
  rw [← ObjectProperty.isLocal_iff_isIso_map reflection f]
  exact ⟨fun h M hM => h M ⟨⟨M,hM⟩, rfl⟩, by rintro h _ ⟨N,rfl⟩; exact h _ N.2⟩

theorem inverts_eta : IsIso (solidify.map unitSequence) :=
  (inverts_iff _).2 (fun _ hM => unitSequence_universal hM)

def solidProd : Solid := ⟨prodZLight, prodZ_isLightSolid⟩

/-- The isomorphism remembers the prescribed map from the null-sequence object. -/
def solidifyNull : solidify.obj P ≅ solidProd :=
  have := inverts_eta
  let a := asIso (solidify.map unitSequence)
  let b := asIso (reflection.counit.app solidProd)
  a ≪≫ b

theorem reflected_map_unit {X : LightCondAb} {Y : Solid} (f : X ⟶ solid.ι.obj Y) :
    reflection.unit.app X ≫ solid.ι.map (solidify.map f ≫ reflection.counit.app Y) = f := by
  have hn := reflection.unit.naturality f
  change f ≫ reflection.unit.app (solid.ι.obj Y) =
    reflection.unit.app X ≫ solid.ι.map (solidify.map f) at hn
  rw [Functor.map_comp, ← Category.assoc, ← hn, Category.assoc]
  exact (congrArg (f ≫ ·) (reflection.right_triangle_components Y)).trans (Category.comp_id f)

theorem solidifyNull_unit :
    reflection.unit.app P ≫ forgetSolid.map solidifyNull.hom = unitSequence :=
  reflected_map_unit (Y := solidProd) unitSequence

end CondensedAnalytic.LiquidTheory
