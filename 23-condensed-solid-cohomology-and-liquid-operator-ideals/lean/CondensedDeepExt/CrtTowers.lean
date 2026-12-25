import CondensedDeepExt.CrtAdeleColimit
import Mathlib.CategoryTheory.Functor.OfSequence

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
namespace CondensedDeepExt

abbrev factorialDiagram (X : LightCondAb) : ℕ ⥤ LightCondAb :=
  Functor.ofSequence (X := fun _ => X) (fun n => factorialBase n • 𝟙 X)

variable {X Y : LightCondAb}

lemma factorial_cocone_step (s : Cocone (factorialDiagram X)) (n : ℕ) :
    (s.ι.app n : X ⟶ s.pt) = factorialBase n • (s.ι.app (n+1) : X ⟶ s.pt) := by
  have h := s.w (homOfLE (n.le_add_right 1))
  erw [show (factorialDiagram X).map (homOfLE (n.le_add_right 1)) = factorialBase n • 𝟙 X from
    Functor.ofSequence_map_homOfLE_succ _ _, Preadditive.nsmul_comp, Category.id_comp] at h
  exact h.symm

def factorialCocone (x : ℕ → (X ⟶ Y)) (hx : ∀ n, x n = factorialBase n • x (n+1)) :
    Cocone (factorialDiagram X) where
  pt := Y
  ι := NatTrans.ofSequence x (by
    intro n
    erw [show (factorialDiagram X).map (homOfLE (n.le_add_right 1)) = factorialBase n • 𝟙 X from
      Functor.ofSequence_map_homOfLE_succ _ _, Preadditive.nsmul_comp, Category.id_comp,
      Functor.const_obj_map, Category.comp_id, hx n]
    rfl)

def factorialColimit (x : ℕ → (X ⟶ Y)) (hx : ∀ n, x n = factorialBase n • x (n+1))
    (h : ∀ {M : LightCondAb} (y : ℕ → (X ⟶ M)), (∀ n, y n = factorialBase n • y (n+1)) →
      ∃! f : Y ⟶ M, ∀ n, x n ≫ f = y n) : IsColimit (factorialCocone x hx) where
  desc s := (h s.ι.app (factorial_cocone_step s)).exists.choose
  fac s n := (h s.ι.app (factorial_cocone_step s)).exists.choose_spec n
  uniq s _ he := (h s.ι.app (factorial_cocone_step s)).unique he
    (h s.ι.app (factorial_cocone_step s)).exists.choose_spec

def rationalIsColimit : IsColimit (factorialCocone rationalStage rational_stage_step) :=
  factorialColimit _ _ rational_colimit

def adeleIsColimit : IsColimit (factorialCocone adeleStage adele_stage_step) :=
  factorialColimit _ _ adele_colimit

def rationalColimitIso : colimit (factorialDiagram (disc ℤ)) ≅ disc ℚ :=
  colimit.isoColimitCocone ⟨_, rationalIsColimit⟩

def adeleColimitIso : colimit (factorialDiagram ProfiniteIntegers) ≅ FiniteAdeles :=
  colimit.isoColimitCocone ⟨_, adeleIsColimit⟩

lemma rationalColimitIso_stage (n : ℕ) :
    colimit.ι (factorialDiagram (disc ℤ)) n ≫ rationalColimitIso.hom = rationalStage n :=
  colimit.isoColimitCocone_ι_hom ⟨_, rationalIsColimit⟩ n

lemma adeleColimitIso_stage (n : ℕ) :
    colimit.ι (factorialDiagram ProfiniteIntegers) n ≫ adeleColimitIso.hom = adeleStage n :=
  colimit.isoColimitCocone_ι_hom ⟨_, adeleIsColimit⟩ n

end CondensedDeepExt
