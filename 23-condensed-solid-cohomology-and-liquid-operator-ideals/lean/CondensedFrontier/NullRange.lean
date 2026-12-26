import CondensedFrontier.Basis

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

open MonoidalClosed
local notation "S" => LiquidNullSequence.Seq
variable {X : A} {p : ℕ}
attribute [local instance] copies_limits copies_colimits power_add

theorem points_null (h : IsLightSolid X) (v : ℕ → Points X) :
    (∃ u : Points (nullObject X), ∀ i, u ≫ item X i = v i) ↔
      ∃ g : ProdZ ⟶ X, ∀ i, dirac i ≫ g = v i := by
  constructor
  · rintro ⟨u,hu⟩
    let w := freeProfinite.map (ρ_ S).inv ≫ sectionProjection Point ≫ uncurry u
    have hw : base ≫ w = 0 := by
      have he : point OnePoint.infty ≫ (ρ_ S).inv =
          pointPair Point ≫ (point OnePoint.infty ▷ Point) :=
        ConcreteCategory.hom_ext _ _ fun _ => rfl
      unfold w base
      rw [← Category.assoc,← freeProfinite.map_comp,he,freeProfinite.map_comp,
        Category.assoc]
      rw [← Category.assoc (freeProfinite.map (point OnePoint.infty ▷ Point)),projection_zero,
        zero_comp,comp_zero]
    obtain ⟨g,hg⟩ := (unitSequence_universal h).surjective (cokernel.desc base w hw)
    change eta ≫ g = _ at hg
    refine ⟨g,fun i => ?_⟩
    have hs : point (OnePoint.some i) ≫ (ρ_ S).inv = Dirac.slice Point (OnePoint.some i) :=
      ConcreteCategory.hom_ext _ _ fun _ => rfl
    rw [← hu,read_item,dirac,Category.assoc,← eta_π,Category.assoc,hg,cokernel.π_desc]
    unfold w
    rw [← Category.assoc,← freeProfinite.map_comp,hs]
  · rintro ⟨g,hg⟩
    refine ⟨curry (sectionFactor Point (paramNull Point (eta ≫ g))),fun i => ?_⟩
    have hs : Dirac.slice Point (OnePoint.some i) ≫ seqFst Point = point (OnePoint.some i) :=
      ConcreteCategory.hom_ext _ _ fun _ => rfl
    rw [← hg,read_item,uncurry_curry,projection_factor]
    unfold FrMap paramNull dirac
    dsimp only
    rw [← Category.assoc,← freeProfinite.map_comp,hs,← Category.assoc _ eta,eta_π,
      Category.assoc]

def weights (hp : 2 ≤ p) : (integral p ⟶ Adic p) ≃+ (ℕ → Points (Adic p)) :=
  (onGenerators hp).trans (observe _)

lemma include_basis_eq (p i : ℕ) :
    (basis i ≫ generators p) ≫ includeSeq (Adic p) =
      dirac i ≫ powerFunctor.map (diagonal (fixedBase p)) := by
  let d := diagonal (fixedBase p)
  let s : cZero Z ⟶ productSpace Z := includeSeq Z
  let t : integral p ⟶ series p := includeSeq (Adic p)
  have hh : Null.map d ≫ t = s ≫ powerFunctor.map d := include_natural _
  have he : basis i ≫ finiteUnit.hom ≫ s = dirac i := basis_finite i
  change (basis i ≫ finiteUnit.hom ≫ Null.map d) ≫ t = _
  rw [Category.assoc,Category.assoc,hh,← Category.assoc finiteUnit.hom,
    ← Category.assoc (basis i),he]

lemma restrict_weight (hp : 2 ≤ p) (f : series p ⟶ Adic p) (i : ℕ) :
    weights hp (includeSeq (Adic p) ≫ f) i =
      dirac i ≫ scalarHom hp powerFunctor f := by
  change observe _ (onGenerators hp _) i = _
  let t : integral p ⟶ series p := includeSeq (Adic p)
  change observe _ (onGenerators hp (t ≫ f)) i = _
  have he : (basis i ≫ generators p) ≫ t = _ := include_basis_eq p i
  rw [observe_apply,onGenerators_apply,scalarHom_apply,← Category.assoc (basis i),
    ← Category.assoc,he,Category.assoc]

end CondensedFrontier
