import CondensedFrontier.Sequence

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier.Scale
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

variable {p : ℕ} {T : LightProfinite.{0}}
variable {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ A}
variable (c : Cocone F) (hm : ∀ j, Mono (c.ι.app j))
  (hs : ∀ (U : LightProfinite.{0}) (x : Fr U ⟶ c.pt), ∃ j, ∃ u, u ≫ c.ι.app j = x)

open IsFiltered

include hm in
lemma independent (s : Cocone F) {i j : J} {U : A}
    (u : U ⟶ F.obj i) (v : U ⟶ F.obj j) (h : u ≫ c.ι.app i = v ≫ c.ι.app j) :
    u ≫ s.ι.app i = v ≫ s.ι.app j := by
  have := hm (IsFiltered.max i j)
  let a := leftToMax i j
  let b := rightToMax i j
  have e : u ≫ F.map a = v ≫ F.map b := by
    apply (cancel_mono (c.ι.app (IsFiltered.max i j))).mp
    rw [Category.assoc,Category.assoc,c.w,c.w,h]
  rw [← s.w a,← s.w b,← Category.assoc,e,Category.assoc]

def evalLeg (s : Cocone F) (T : LightProfinite.{0}) (v : Fr T ⟶ c.pt) :
    Fr T ⟶ s.pt :=
  let j := (hs T v).choose
  (hs T v).choose_spec.choose ≫ s.ι.app j

include hm in
lemma evalLeg_spec (s : Cocone F) {i : J} (u : Fr T ⟶ F.obj i) :
    evalLeg c hs s T (u ≫ c.ι.app i) = u ≫ s.ι.app i :=
  independent c hm s _ _ (hs T _).choose_spec.choose_spec
def evalSum (s : Cocone F) (T : LightProfinite.{0}) :
    (Fr T ⟶ c.pt) →+ (Fr T ⟶ s.pt) :=
  AddMonoidHom.mk' (evalLeg c hs s T) (by
    intro x y
    obtain ⟨i,u,rfl⟩ := hs T x
    obtain ⟨j,v,rfl⟩ := hs T y
    let a := leftToMax i j
    let b := rightToMax i j
    rw [← c.w a,← c.w b,← Category.assoc,← Category.assoc v,
      ← Preadditive.add_comp,evalLeg_spec c hm,evalLeg_spec c hm,evalLeg_spec c hm,
      Preadditive.add_comp])

include hm in
lemma eval_pull (s : Cocone F) {U : LightProfinite.{0}} (q : U ⟶ T) (x : Fr T ⟶ c.pt) :
    evalSum c hm hs s U (freeProfinite.map q ≫ x) = freeProfinite.map q ≫ evalSum c hm hs s T x := by
  obtain ⟨i,u,rfl⟩ := hs T x
  change evalLeg c hs s U _ = _ ≫ evalLeg c hs s T _
  rw [← Category.assoc,evalLeg_spec c hm,evalLeg_spec c hm,Category.assoc]

def bySections : IsColimit c where
  desc s := homOfFreeSections (evalSum c hm hs s) (eval_pull c hm hs s)
  fac s i := by
    apply hom_ext_freeSections
    intro U v
    rw [← Category.assoc,homOfFreeSections_spec]
    exact evalLeg_spec c hm hs s v
  uniq s f hf := by
    apply hom_ext_freeSections
    intro U v
    obtain ⟨i,u,rfl⟩ := hs U v
    rw [homOfFreeSections_spec,Category.assoc,hf]
    exact (evalLeg_spec c hm hs s u).symm

end CondensedFrontier.Scale
