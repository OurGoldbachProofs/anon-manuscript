import CondensedAnalytic.LiquidTheory.EtaMono
import Mathlib.CategoryTheory.Adjunction.Additive

/-! Assemble natural additive families on compact tests into maps
out of P ⊗ A. We record evaluation at zero and parameter change. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ

variable {A B : LightCondAb} {T U : LightProfinite.{0}}

def test (a : Fr T ⟶ A) : Fr (S ⊗ T) ⟶ P ⊗ A :=
  sectionProjection T ≫ P ◁ a

theorem test_ext {f g : P ⊗ A ⟶ B} (h : ∀ (T : LightProfinite.{0}) (a : Fr T ⟶ A),
    test a ≫ f = test a ≫ g) : f = g := by
  apply curry_injective
  apply hom_ext_freeSections
  intro T a
  rw [← curry_natural_left, ← curry_natural_left]
  have e := h T a
  rw [test, Category.assoc, Category.assoc] at e
  exact congrArg curry ((cancel_epi (sectionProjection T)).mp e)

@[reassoc]
lemma test_map (a : Fr T ⟶ A) (f : A ⟶ B) : test a ≫ P ◁ f = test (a ≫ f) := by
  rw [test, test, Category.assoc, whiskerLeft_comp]

@[reassoc]
lemma change_parameter (i : U ⟶ T) :
    sectionProjection U ≫ P ◁ FrMap i = FrMap (S ◁ i) ≫ sectionProjection T := by
  unfold sectionProjection FrMap
  rw [Category.assoc, ← whisker_exchange, ← Category.assoc, δ_natural_right, Category.assoc]

def basisZero : 𝟙_ LightCondAb ⟶ P :=
  ε freeProfinite ≫ FrMap (point (OnePoint.some 0)) ≫ cokernel.π base

def head (A : LightCondAb) : A ⟶ P ⊗ A := (λ_ A).inv ≫ basisZero ▷ A

@[reassoc]
lemma head_natural (f : A ⟶ B) : f ≫ head B = head A ≫ P ◁ f := by
  rw [head, head, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    whisker_exchange, Category.assoc]

def slice (T : LightProfinite.{0}) (t : S) : T ⟶ S ⊗ T :=
  (λ_ T).inv ≫ point t ▷ T

lemma slice_apply (t : S) (x : T) : slice T t x = (t,x) := rfl

lemma slice_infty (T : LightProfinite.{0}) {g : Fr (S ⊗ T) ⟶ B}
    (h : FrMap (slice T OnePoint.infty) ≫ g = 0) :
    FrMap (point OnePoint.infty ▷ T) ≫ g = 0 := by
  apply (cancel_epi (freeProfinite.map (λ_ T).inv)).mp
  rw [comp_zero, ← Category.assoc]
  unfold FrMap slice at h
  rw [Functor.map_comp] at h
  exact h

lemma head_free (T : LightProfinite.{0}) :
    head (Fr T) = FrMap (slice T (OnePoint.some 0)) ≫ sectionProjection T := by
  unfold head basisZero slice FrMap sectionProjection
  rw [Functor.map_comp, ← left_unitality_inv, Category.assoc, Category.assoc,
    Category.assoc, ← Category.assoc (freeProfinite.map (point _ ▷ T)),
    ← δ_natural_left, Category.assoc (δ freeProfinite Point T)]
  erw [μ_δ_assoc]
  rw [comp_whiskerRight (ε freeProfinite) _ _,
    comp_whiskerRight (freeProfinite.map (point (OnePoint.some 0))) (cokernel.π base) _]

lemma head_test (a : Fr T ⟶ A) :
    a ≫ head A = FrMap (slice T (OnePoint.some 0)) ≫ test a := by
  rw [head_natural, head_free, test, Category.assoc]

structure Family (A B : LightCondAb) where
  act : ∀ T : LightProfinite.{0}, (Fr T ⟶ A) →+ (Fr (S ⊗ T) ⟶ B)
  null : ∀ T a, FrMap (slice T OnePoint.infty) ≫ act T a = 0
  nat : ∀ {T U : LightProfinite.{0}} (i : U ⟶ T) (a : Fr T ⟶ A),
    act U (FrMap i ≫ a) = FrMap (S ◁ i) ≫ act T a

namespace Family
variable (H : Family A B)

def localMap (T : LightProfinite.{0}) : (Fr T ⟶ A) →+ (P ⊗ Fr T ⟶ B) where
  toFun a := sectionFactor T ⟨H.act T a, slice_infty T (H.null T a)⟩
  map_zero' := by
    apply (cancel_epi (sectionProjection T)).mp
    rw [projection_factor, comp_zero]
    exact map_zero _
  map_add' a b := by
    apply (cancel_epi (sectionProjection T)).mp
    rw [projection_factor, Preadditive.comp_add, projection_factor, projection_factor]
    exact map_add _ _ _

lemma local_proj (T : LightProfinite.{0}) (a : Fr T ⟶ A) :
    sectionProjection T ≫ H.localMap T a = H.act T a :=
  projection_factor _ ⟨_, slice_infty _ (H.null _ _)⟩

def curried (T : LightProfinite.{0}) : (Fr T ⟶ A) →+ (Fr T ⟶ (ihom P).obj B) :=
  ((ihom.adjunction P).homAddEquiv (Fr T) B).toAddMonoidHom.comp (H.localMap T)

lemma curried_nat (i : U ⟶ T) (a : Fr T ⟶ A) :
    H.curried U (FrMap i ≫ a) = FrMap i ≫ H.curried T a := by
  change curry (H.localMap U _) = FrMap i ≫ curry (H.localMap T _)
  rw [← curry_natural_left]
  apply congrArg curry
  apply (cancel_epi (sectionProjection U)).mp
  rw [local_proj, ← Category.assoc, change_parameter, Category.assoc, local_proj, H.nat]

def morphism : P ⊗ A ⟶ B := uncurry (homOfFreeSections H.curried H.curried_nat)

@[reassoc]
theorem spec (a : Fr T ⟶ A) : test a ≫ H.morphism = H.act T a := by
  rw [test, morphism, Category.assoc, ← uncurry_natural_left, homOfFreeSections_spec]
  change sectionProjection _ ≫ uncurry (curry (H.localMap T a)) = _
  rw [uncurry_curry, local_proj]

end Family
end CondensedAnalytic.LiquidTheory.Dirac
