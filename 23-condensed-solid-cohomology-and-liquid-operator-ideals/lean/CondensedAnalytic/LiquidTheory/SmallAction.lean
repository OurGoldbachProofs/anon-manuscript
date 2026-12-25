import CondensedAnalytic.LiquidTheory.MaskedTail

/-! The quotient of the bounded product by the reduced free sequence
admits a null family of operators fixed by the shift, with first term
the identity. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ

section
variable {A B D : LightCondAb} (i : A ⟶ B) (a : P ⊗ B ⟶ D) (h : P ◁ i ≫ a = 0)

def descendTensor : P ⊗ cokernel i ⟶ D :=
  (PreservesCokernel.iso (tensorLeft P) i).hom ≫ cokernel.desc ((tensorLeft P).map i) a h

@[reassoc]
lemma descendTensor_eq :
    P ◁ cokernel.π i ≫ descendTensor i a h = a := by
  change (tensorLeft P).map (cokernel.π i) ≫ _ = _
  rw [descendTensor, ← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

lemma tensor_epi [Epi i] : Epi (P ◁ i) := (tensorLeft P).map_epi i

end

lemma kills_small {A : LightCondAb} (f : A ⟶ Bdd)
    (h : f ≫ incl ≫ cokernel.π eta = 0) : f ≫ toSmall = 0 := by
  have hk := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel eta)
  obtain ⟨g,hg⟩ := KernelFork.IsLimit.lift' hk (f ≫ incl) ((Category.assoc _ _ _).trans h)
  change g ≫ eta = f ≫ incl at hg
  have he : f = g ≫ boundedDirac := by
    apply (cancel_mono incl).mp
    rw [Category.assoc, boundedDirac_incl, hg]
  rw [he, Category.assoc, cokernel.condition boundedDirac, comp_zero]

lemma small_cut : difference ▷ Bdd ≫ boundedTail ≫ toSmall = 0 := by
  have := test_epi cover
  apply (cancel_epi (test cover)).mp
  rw [comp_zero, ← Category.assoc, ← Category.assoc]
  apply kills_small
  rw [Category.assoc, Category.assoc, boundedTail_incl_assoc,
    ← whisker_exchange_assoc, ← Category.assoc, test_map, cover_incl]
  rw [← Category.assoc (difference ▷ Q), ← Category.assoc,
    show difference ▷ Q ≫ tail = diagonal from rfl, diagonal_cube,
    Category.assoc, cokernel.condition, comp_zero]

lemma small_desc_condition : P ◁ boundedDirac ≫ boundedTail ≫ toSmall = 0 := by
  have := test_epi (cokernel.π base)
  apply (cancel_epi (test (cokernel.π base))).mp
  rw [comp_zero, ← Category.assoc, test_map, ← Category.assoc]
  apply kills_small
  rw [Category.assoc, boundedTail_incl_assoc, ← Category.assoc, test_map,
    Category.assoc (cokernel.π base), boundedDirac_incl, eta_π, ← Category.assoc,
    tail_dirac, Category.assoc, cokernel.condition, comp_zero]

def smallAction : P ⊗ SmallQuot ⟶ SmallQuot :=
  descendTensor _ _ small_desc_condition

lemma small_def : P ◁ toSmall ≫ smallAction = boundedTail ≫ toSmall :=
  descendTensor_eq _ _ _

theorem small_fixed : difference ▷ SmallQuot ≫ smallAction = 0 := by
  have := tensor_epi toSmall
  apply (cancel_epi (P ◁ toSmall)).mp
  rw [whisker_exchange_assoc, small_def, small_cut, comp_zero]

theorem small_head : head SmallQuot ≫ smallAction = 𝟙 SmallQuot := by
  apply (cancel_epi toSmall).mp
  rw [head_natural_assoc, small_def, ← Category.assoc, boundedTail_head,
    Category.id_comp, Category.comp_id]

end CondensedAnalytic.LiquidTheory.Dirac
