import CondensedAnalytic.LiquidTheory.Doubling

/-! Two universal vanishing criteria. Only additivity and inversion of
the tested difference are required in the target category. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ

section
variable {C : Type*} [Category* C] [Preadditive C] {M N : C}

/-- Write A=(1−s)b. The subdivision relation gives (1−s)jb=A
and hence jb=b. Evaluation at the root now annihilates A. -/
lemma binary_vanish (s j : N ⟶ N) (a : N ⟶ M) (e : M ⟶ N)
    (hd : IsIso (𝟙 N - s)) (h₀ : e ≫ a = 𝟙 M) (he : e ≫ j = e ≫ s)
    (hj : (𝟙 N - s) ≫ j = j ≫ (𝟙 N - s) + (j ≫ s) ≫ (𝟙 N - s))
    (h : j ≫ a + (j ≫ s) ≫ a = a) : IsZero M := by
  let b := inv (𝟙 N - s) ≫ a
  have hb : (𝟙 N - s) ≫ b = a := IsIso.hom_inv_id_assoc _ _
  have hjb : j ≫ b = b := by
    apply (cancel_epi (𝟙 N - s)).mp
    rw [← Category.assoc, hj, Preadditive.add_comp, Category.assoc, Category.assoc (j ≫ s),
      hb, h]
  rw [IsZero.iff_id_eq_zero, ← h₀, ← hb, Preadditive.sub_comp, Category.id_comp,
    Preadditive.comp_sub, ← Category.assoc e s b, ← he, Category.assoc e j b, hjb, sub_self]

end

lemma shift_head (X : LightCondAb) :
    head X ≫ branch ▷ X = head X ≫ shift ▷ X := by
  rw [head, Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, zero_branch]

section
variable {C : Type*} [Category* C] [Preadditive C] (F : LightCondAb ⥤ C) [F.Additive]

theorem small_zero (hf : IsIso (F.map (difference ▷ SmallQuot))) :
    IsZero (F.obj SmallQuot) := by
  have hz : F.map smallAction = 0 := by
    apply (cancel_epi (F.map (difference ▷ SmallQuot))).mp
    rw [← F.map_comp, small_fixed, F.map_zero, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← small_head, F.map_comp, hz, comp_zero]

lemma tensor_difference (X : LightCondAb) :
    difference ▷ X = 𝟙 (P ⊗ X) - shift ▷ X := by
  let T := tensorRight X
  have : T.Additive := Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X)
  change T.map (𝟙 P - shift) = _
  rw [T.map_sub, T.map_id]
  rfl

lemma tensor_branch (X : LightCondAb) :
    difference ▷ X ≫ branch ▷ X =
      branch ▷ X ≫ difference ▷ X + (branch ▷ X ≫ shift ▷ X) ≫ difference ▷ X := by
  have : (tensorRight X).Additive := Functor.additive_of_iso
    (BraidedCategory.tensorLeftIsoTensorRight X)
  rw [← comp_whiskerRight, branch_diff]
  change (tensorRight X).map (_ + _) = _
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  rfl

theorem big_zero (hf : IsIso (F.map (difference ▷ Big))) : IsZero (F.obj Big) := by
  have hD : 𝟙 (F.obj (P ⊗ Big)) - F.map (shift ▷ Big) = F.map (difference ▷ Big) := by
    rw [tensor_difference, F.map_sub, F.map_id]
  apply binary_vanish (F.map (shift ▷ Big)) (F.map (branch ▷ Big))
    (F.map bigAction) (F.map (head Big))
  · rw [hD]
    exact hf
  · rw [← F.map_comp, big_head, F.map_id]
  · rw [← F.map_comp, ← F.map_comp, shift_head]
  · rw [hD, ← F.map_comp, tensor_branch, F.map_add, F.map_comp, F.map_comp, F.map_comp]
  · rw [← F.map_comp, ← F.map_comp (branch ▷ Big), ← F.map_comp,
      ← F.map_add, ← comp_whiskerRight, action_children]

end
end CondensedAnalytic.LiquidTheory.Dirac
