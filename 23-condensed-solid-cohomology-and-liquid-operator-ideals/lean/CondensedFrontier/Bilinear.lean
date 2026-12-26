import CondensedFrontier.Iterated
import CondensedFrontier.Cover
import CondensedFrontier.FlatAdic

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open DerivedCondensed.Light SolidDerivedAPI NullSequenceAPI
open LiquidNullSequence CondensedDeep CondensedDeepExt CondensedDeepExt.Solid
namespace CondensedFrontier.Tensor
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
variable [HasDerivedCategory LightCondAb]

open Scale CategoryTheory.Functor
variable {p : ℕ} {X Y V W : A}

abbrev total := embedSolid ⋙ homologyFunctor A 0
abbrev bilinear : A ⥤ A ⥤ A :=
  fromHeart ⋙ tensoringLeft DSolid ⋙
    (whiskeringLeft A DSolid DSolid).obj fromHeart ⋙ (whiskeringRight A DSolid A).obj total

abbrev pairAt (X Y : A) := (bilinear.obj X).obj Y

def exchange (X : A) : bilinear.flip.obj X ≅ Solid.coeff (D₀ X) 0 :=
  NatIso.ofComponents (fun Y => total.mapIso (β_ (D₀ Y) (D₀ X))) (by
    intro Y V f
    change total.map (fromHeart.map f ▷ D₀ X) ≫ total.map (β_ (D₀ V) (D₀ X)).hom =
      total.map (β_ (D₀ Y) (D₀ X)).hom ≫ total.map (D₀ X ◁ fromHeart.map f)
    rw [← total.map_comp,← total.map_comp,BraidedCategory.braiding_naturality_left])

abbrev tensorDiagram (hp : 2 ≤ p) := uncurry.obj (Iterated.rows bilinear (stages hp))

def tensorColimit (hp : Nat.Prime p) :
    IsColimit (Iterated.pair bilinear (cone hp.two_le)) := by
  apply Iterated.joint bilinear _ (Scale.union hp.two_le)
  · have := series_flat hp
    have := coeff_preserves (J := Weight) (series p)
    intro i
    exact inferInstanceAs (PreservesColimit (stages hp.two_le)
      (Solid.coeff (D₀ (series p)) 0))
  · have := integral_flat hp
    have := coeff_preserves (J := Weight) (integral p)
    have := preservesColimitsOfShape_of_natIso (J := Weight) (exchange (integral p)).symm
    exact inferInstanceAs (PreservesColimit (stages hp.two_le) (bilinear.flip.obj (integral p)))

def actPair (f : X ⟶ Y) (g : V ⟶ W) : pairAt X V ⟶ pairAt Y W :=
  total.map (fromHeart.map f ⊗ₘ fromHeart.map g)

lemma tensor_map (hp : 2 ≤ p) {a b : Weight × Weight} (f : a ⟶ b) :
    (tensorDiagram hp).map f = actPair (step p a.1 b.1) (step p a.2 b.2) := by
  let u := fromHeart.map (step p a.1 b.1)
  let v := fromHeart.map (step p a.2 b.2)
  change total.map (u ▷ D₀ (series p)) ≫ total.map (D₀ (series p) ◁ v) = total.map (u ⊗ₘ v)
  rw [MonoidalCategory.tensorHom_def,total.map_comp]

end CondensedFrontier.Tensor
