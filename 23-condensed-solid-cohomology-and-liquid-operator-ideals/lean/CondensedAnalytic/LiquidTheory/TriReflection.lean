import CondensedAnalytic.LiquidTheory.Divide
import CondensedAnalytic.LiquidTheory.TelescopeInversion
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-! A sequential orthogonal-reflection theorem in a pretriangulated
category. The use of chosen triangles is objectwise. Functoriality
comes from the universal property after the iteration. -/
noncomputable section
open CategoryTheory Limits Opposite Pretriangulated
namespace CondensedAnalytic.LiquidTheory.Telescope

section
variable {C : Type*} [Category* C] (P : ObjectProperty C)

def representing {A B : C} (u : A ⟶ B) (hu : P.isLocal u) (hb : P B) :
    (P.ι ⋙ coyoneda.obj (op A)).CorepresentableBy ⟨B,hb⟩ where
  homEquiv {Y} := (P.fullyFaithfulι.homEquiv (X := ⟨B,hb⟩) (Y := Y)).trans
    (Equiv.ofBijective _ (hu Y.obj Y.property))
  homEquiv_comp g f := (Category.assoc u f.hom g.hom).symm

theorem reflective (h : ∀ A, ∃ (B : C) (u : A ⟶ B), P.isLocal u ∧ P B) :
    P.ι.IsRightAdjoint := by
  rw [Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top]
  ext A
  obtain ⟨B,u,hu,hb⟩ := h A
  exact iff_true_intro (representing P u hu hb).isCorepresentable

end

section
variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C]
  (P : ObjectProperty C) [P.IsStableUnderShift ℤ]
  {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproductsOfShape ℕ D]
  {F : D ⥤ C} {G : C ⥤ D} [F.Additive] [G.Additive] [G.CommShift ℤ] [G.IsTriangulated]
  [PreservesColimitsOfShape (Discrete ℕ) G]
  (e : F ⊣ G) (s : F ⟶ F) (t : G ⟶ G) [NatTrans.CommShift t ℤ]
  (tests : ∀ X, P.isLocal (s.app X))
  (detect : ∀ X, IsIso (t.app X) → P X)
  (mate : ∀ X Y (g : F.obj X ⟶ Y),
    e.homEquiv X Y (s.app X ≫ g) = e.homEquiv X Y g ≫ t.app Y)

include e s t tests detect mate in
theorem exists_reflection (A : C) :
    ∃ (B : C) (u : A ⟶ B), P.isLocal u ∧ P B := by
  choose N i v hi hv hw using (fun X => coherent_division e s t tests mate X)
  let X := Nat.rec (motive := fun _ => C) A (fun _ Y => N Y)
  let f : ∀ n, X n ⟶ X (n+1) := fun n => i (X n)
  let w : ∀ n, G.obj (X n) ⟶ G.obj (X (n+1)) := fun n => v (X n)
  obtain ⟨B,g,d,ht⟩ := distinguished_cocone_triangle (boundary f)
  refine ⟨B,Sigma.ι X 0 ≫ g, telescope_map f (P := P) (fun n => hi (X n)) ht,
    detect _ ?_⟩
  exact invert f w t (fun n => hv (X n)) (fun n => hw (X n)) ht

include e s t tests detect mate in
theorem inclusion_right : P.ι.IsRightAdjoint :=
  reflective P (exists_reflection P e s t tests detect mate)

end
end CondensedAnalytic.LiquidTheory.Telescope
