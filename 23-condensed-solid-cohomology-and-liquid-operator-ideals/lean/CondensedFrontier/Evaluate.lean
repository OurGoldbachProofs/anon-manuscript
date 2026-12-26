import CondensedFrontier.Sequence
import CondensedAnalytic.LiquidTheory.NullFamily

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open LiquidNullSequence DerivedCondensed.Light CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt
namespace CondensedFrontier
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
local notation "Fr" => LiquidNullSequence.Free

open MonoidalClosed
abbrev nullObject (X : A) := (ihom P).obj X
local notation "S" => LiquidNullSequence.Seq
variable {T U : LightProfinite.{0}} {X Y : A} {B : Type} [AddCommGroup B]

def unpack (T : LightProfinite.{0}) (X : A) :
    (Fr T ⟶ nullObject X) ≃+ (P ⊗ Fr T ⟶ X) :=
  by
    have : (tensorLeft P).Additive := inferInstanceAs (tensorLeft (nullSeqQuotientMod ℤ)).Additive
    exact ((ihom.adjunction P).homAddEquiv _ _).symm

def sample (X : A) (i : ℕ) (T : LightProfinite.{0}) :
    (Fr T ⟶ nullObject X) →+ (Fr T ⟶ X) :=
  AddMonoidHom.mk' (fun f => FrMap (Dirac.slice T (OnePoint.some i)) ≫
    sectionProjection T ≫ unpack T X f) (by
      intro f g
      rw [map_add,Preadditive.comp_add,Preadditive.comp_add])

lemma sample_pull (X : A) (i : ℕ) (g : U ⟶ T) (f : Fr T ⟶ nullObject X) :
    sample X i U (freeProfinite.map g ≫ f) = freeProfinite.map g ≫ sample X i T f := by
  let t := OnePoint.some i
  have hs : Dirac.slice U t ≫ (S ◁ g) = g ≫ Dirac.slice T t :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  change FrMap (Dirac.slice U t) ≫ sectionProjection U ≫ uncurry (FrMap g ≫ f) =
    FrMap g ≫ FrMap (Dirac.slice T t) ≫ sectionProjection T ≫ uncurry f
  rw [uncurry_natural_left, ← Category.assoc (sectionProjection U), Dirac.change_parameter g,Category.assoc (FrMap (S ◁ g)), ← Category.assoc]
  unfold FrMap
  rw [← freeProfinite.map_comp, hs,freeProfinite.map_comp,Category.assoc]

def item (X : A) (i : ℕ) : nullObject X ⟶ X :=
  homOfFreeSections (sample X i) (sample_pull X i)

lemma read_item (i : ℕ) (f : Fr T ⟶ nullObject X) :
    f ≫ item X i = FrMap (Dirac.slice T (OnePoint.some i)) ≫
      sectionProjection T ≫ uncurry f := homOfFreeSections_spec (sample X i) (sample_pull X i) T f

lemma item_natural (i : ℕ) (g : X ⟶ Y) :
    (ihom P).map g ≫ item Y i = item X i ≫ g := by
  apply hom_ext_freeSections
  intro T f
  rw [← Category.assoc,← Category.assoc,read_item,read_item]
  rw [uncurry_natural_right,Category.assoc,Category.assoc]

def includeSeq (X : A) : nullObject X ⟶ productSpace X := assemble (item X)

lemma include_natural (g : X ⟶ Y) :
    (ihom P).map g ≫ includeSeq Y = includeSeq X ≫ powerFunctor.map g := by
  apply Pi.hom_ext
  intro i
  change _ ≫ coord _ i = _ ≫ coord _ i
  unfold includeSeq
  rw [Category.assoc,Category.assoc,power_coord,← Category.assoc (assemble _),
    assemble_coord,assemble_coord,item_natural]

lemma read_discrete (i : ℕ) (f : Fr T ⟶ nullObject (disc B)) (t : T) :
    readLC T (f ≫ item _ i) t = readFamily (uncurry f) (t, OnePoint.some i) := by
  rw [read_item]
  exact readLC_pull (Dirac.slice T (OnePoint.some i)) _ _

lemma discrete_ext {V : A} {f g : V ⟶ nullObject (disc B)}
    (h : ∀ i, f ≫ item _ i = g ≫ item _ i) : f = g := by
  apply hom_ext_freeSections
  intro T a
  apply uncurry_injective
  apply family_ext
  intro t i
  rw [← read_discrete,← read_discrete,Category.assoc,Category.assoc,h]

lemma integral_mono {p : ℕ} (hp : 2 ≤ p) : Mono (includeSeq (Adic p)) := by
  constructor
  intro V f g h
  have he (i : ℕ) : f ≫ item _ i = g ≫ item _ i := by
    have e := congrArg (fun k => k ≫ coord (Adic p) i) h
    unfold includeSeq at e
    rwa [Category.assoc,Category.assoc,assemble_coord] at e
  apply uncurry_injective
  apply reduction_ext (w := fixedBase p) (fun _ => hp)
  intro n
  rw [← uncurry_natural_right,← uncurry_natural_right]
  apply congrArg uncurry
  apply discrete_ext
  intro i
  rw [Category.assoc,Category.assoc,item_natural,← Category.assoc,← Category.assoc,he]

end CondensedFrontier
