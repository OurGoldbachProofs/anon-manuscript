import CondensedAnalytic.LiquidTheory.Attach
import Mathlib.CategoryTheory.Adjunction.Additive

/-! One forward step of orthogonal reflection. The intermediate map
divides by the specified endomorphism on one side. Killing its defect
gives coherent division on both sides, already in the triangulated category. -/
noncomputable section
open CategoryTheory Limits Pretriangulated
namespace CondensedAnalytic.LiquidTheory.Telescope

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
  {D : Type*} [Category* D] [Preadditive D]
  {F : D ⥤ C} {G : C ⥤ D} (e : F ⊣ G) (s : F ⟶ F) (t : G ⟶ G)
  (h : ∀ X, P.isLocal (s.app X))
  (mate : ∀ X Y (g : F.obj X ⟶ Y),
    e.homEquiv X Y (s.app X ≫ g) = e.homEquiv X Y g ≫ t.app Y)

include e s h mate in
theorem annihilate [F.Additive] {A : D} {X : C} (g : A ⟶ G.obj X) (hg : g ≫ t.app X = 0) :
    ∃ (Y : C) (j : X ⟶ Y), P.isLocal j ∧ g ≫ G.map j = 0 := by
  let f := (e.homEquiv A X).symm g
  have hf : e.homEquiv A X f = g := (e.homEquiv A X).apply_symm_apply _
  have hk : s.app A ≫ f = 0 := by
    apply (e.homEquiv A X).injective
    rw [mate, hf, hg, e.homAddEquiv_zero]
  obtain ⟨Y,j,hj,he⟩ := kill (h A) hk
  refine ⟨Y, j, hj, ?_⟩
  rw [← hf, ← e.homEquiv_naturality_right, he, e.homAddEquiv_zero]

variable [HasBinaryBiproducts C]

omit [Preadditive D] in
include e s h mate in
theorem divide (X : C) :
    ∃ (Y : C) (i : X ⟶ Y) (v : G.obj X ⟶ G.obj Y),
      P.isLocal i ∧ v ≫ t.app Y = G.map i := by
  let u := (e.homEquiv (G.obj X) X).symm (𝟙 _)
  obtain ⟨Y,i,v,hi,hv⟩ := adjoin (h (G.obj X)) u
  refine ⟨Y, i, e.homEquiv _ _ v, hi, ?_⟩
  rw [← mate, ← hv, e.homEquiv_naturality_right]
  simp only [u, Equiv.apply_symm_apply, Category.id_comp]

include e s h mate in
theorem coherent_division [F.Additive] (X : C) :
    ∃ (Y : C) (i : X ⟶ Y) (v : G.obj X ⟶ G.obj Y),
      P.isLocal i ∧ v ≫ t.app Y = G.map i ∧ t.app X ≫ v = G.map i := by
  obtain ⟨Y,i,v,hi,hv⟩ := divide e s t h mate X
  have hz : (t.app X ≫ v - G.map i) ≫ t.app Y = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hv, t.naturality i, sub_self]
  obtain ⟨Z,j,hj,he⟩ := annihilate e s t h mate _ hz
  refine ⟨Z, i ≫ j, v ≫ G.map j, P.isLocal.comp_mem _ _ hi hj, ?_, ?_⟩
  · rw [Category.assoc, t.naturality j, ← Category.assoc, hv, G.map_comp]
  · rw [G.map_comp, ← Category.assoc]
    exact sub_eq_zero.mp ((Preadditive.sub_comp _ _ _).symm.trans he)

end CondensedAnalytic.LiquidTheory.Telescope
