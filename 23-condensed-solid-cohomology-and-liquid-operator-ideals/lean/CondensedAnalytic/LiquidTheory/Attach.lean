import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Localization.Bousfield

/-! Attach a formal inverse to one map, then annihilate a relation
through its cone. The target class need only be shift-stable. -/
noncomputable section
open CategoryTheory Limits Pretriangulated
namespace CondensedAnalytic.LiquidTheory.Telescope

variable {C : Type*} [Category* C] [HasShift C ℤ]

variable {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
  {A B X Y Z : C}

theorem shift_surj {f : A ⟶ B}
    (h : ∀ M, P M → Function.Surjective (fun g : B ⟶ M => f ≫ g))
    (hZ : P Z) (u : A⟦(1 : ℤ)⟧ ⟶ Z) : ∃ v, u = f⟦(1 : ℤ)⟧' ≫ v := by
  let e := (shiftEquiv C (1 : ℤ)).toAdjunction
  obtain ⟨w, hw⟩ := h _ (P.le_shift (-(1 : ℤ)) Z hZ) (e.homEquiv _ _ u)
  refine ⟨(e.homEquiv _ _).symm w, ?_⟩
  apply (e.homEquiv _ _).injective
  change _ = e.homEquiv A Z ((shiftEquiv C (1 : ℤ)).functor.map f ≫ _)
  erw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
  exact hw.symm

variable [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem cancel_leg (T : Triangle C) (ht : T ∈ distTriang _)
    (h : ∀ M, P M → Function.Surjective (fun g : T.obj₂ ⟶ M => T.mor₁ ≫ g))
    (hZ : P Z) (u : T.obj₃ ⟶ Z) (hu : T.mor₂ ≫ u = 0) : u = 0 := by
  obtain ⟨w, hw⟩ := T.yoneda_exact₃ ht u hu
  obtain ⟨v,hv⟩ := shift_surj h hZ w
  rw [hw, hv, ← Category.assoc, comp_distTriang_mor_zero₃₁ T ht, zero_comp]

theorem orthogonal (T : Triangle C) (ht : T ∈ distTriang _) (h : P.isLocal T.mor₁)
    (hZ : P Z) (u : T.obj₃ ⟶ Z) : u = 0 := by
  apply cancel_leg T ht (fun M hM => (h M hM).surjective) hZ
  apply (h Z hZ).injective
  change T.mor₁ ≫ T.mor₂ ≫ u = T.mor₁ ≫ 0
  rw [← Category.assoc, comp_distTriang_mor_zero₁₂ T ht, zero_comp, comp_zero]

theorem kill {f : A ⟶ B} (hf : P.isLocal f) {u : B ⟶ X} (hz : f ≫ u = 0) :
    ∃ (Y : C) (j : X ⟶ Y), P.isLocal j ∧ u ≫ j = 0 := by
  obtain ⟨T,g,d,ht⟩ := distinguished_cocone_triangle f
  obtain ⟨v,hv⟩ := Triangle.yoneda_exact₂ _ ht u hz
  obtain ⟨Y,j,e,hy⟩ := distinguished_cocone_triangle v
  have zero (M : C) (hm : P M) (a : T ⟶ M) : a = 0 := orthogonal _ ht hf hm a
  refine ⟨Y,j,?_,?_⟩
  · intro M hm
    constructor
    · intro a b hab
      apply sub_eq_zero.mp
      apply cancel_leg _ hy (P := P) ?_ hm
      · exact (Preadditive.comp_sub j a b).trans (sub_eq_zero.mpr hab)
      · intro N hn f
        exact ⟨0, (comp_zero : v ≫ 0 = (0 : T ⟶ N)).trans (zero N hn f).symm⟩
    · intro a
      obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ hy a (zero M hm (v ≫ a))
      exact ⟨b,hb.symm⟩
  · change u = g ≫ v at hv
    have hw : v ≫ j = 0 := comp_distTriang_mor_zero₁₂ _ hy
    rw [hv, Category.assoc, hw, comp_zero]

section
variable [HasBinaryBiproducts C]

theorem adjoin {f : A ⟶ B} (hf : P.isLocal f) (u : A ⟶ X) :
    ∃ (Y : C) (j : X ⟶ Y) (v : B ⟶ Y), P.isLocal j ∧ u ≫ j = f ≫ v := by
  let a := biprod.lift u (-f)
  obtain ⟨Y,b,d,ht⟩ := distinguished_cocone_triangle a
  let j : X ⟶ Y := biprod.inl ≫ b
  let v : B ⟶ Y := biprod.inr ≫ b
  have relation : u ≫ j = f ≫ v := by
    have h : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ ht
    have hb : b = biprod.desc j v := biprod.hom_ext' _ _
      (biprod.inl_desc _ _).symm (biprod.inr_desc _ _).symm
    unfold a at h
    rw [hb, biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg,
      sub_eq_zero] at h
    exact h
  refine ⟨Y, j, v, ?_, relation⟩
  intro M hm
  constructor
  · intro g g' he
    change j ≫ g = j ≫ g' at he
    have he' : v ≫ g = v ≫ g' := by
      apply (hf M hm).injective
      change f ≫ v ≫ g = f ≫ v ≫ g'
      rw [← Category.assoc f v g, ← Category.assoc f v g', ← relation, Category.assoc u j g,
        Category.assoc u j g', he]
    apply sub_eq_zero.mp
    refine cancel_leg _ ht (P := P) ?_ hm (g - g') ?_
    · intro N hN w
      obtain ⟨q,hq⟩ := (hf N hN).surjective (-w)
      refine ⟨biprod.desc 0 q, ?_⟩
      change biprod.lift u (-f) ≫ biprod.desc 0 q = w
      change f ≫ q = -w at hq
      rw [biprod.lift_desc, comp_zero, zero_add, Preadditive.neg_comp, hq, neg_neg]
    · change b ≫ (g - g') = 0
      apply biprod.hom_ext'
      · rw [← Category.assoc, Preadditive.comp_sub, comp_zero]
        exact sub_eq_zero.mpr he
      · rw [← Category.assoc, Preadditive.comp_sub, comp_zero]
        exact sub_eq_zero.mpr he'
  · intro w
    obtain ⟨q,hq⟩ := (hf M hm).surjective (u ≫ w)
    have hw : a ≫ biprod.desc w q = 0 := by
      change f ≫ q = u ≫ w at hq
      unfold a
      rw [biprod.lift_desc, Preadditive.neg_comp, hq, add_neg_cancel]
    obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ _ ht (biprod.desc w q) hw
    change biprod.desc w q = b ≫ g at hg
    exact ⟨g, (Category.assoc _ _ _).trans ((congrArg (biprod.inl ≫ ·) hg.symm).trans
      (biprod.inl_desc _ _))⟩

end
end CondensedAnalytic.LiquidTheory.Telescope
