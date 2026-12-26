import CondensedApex.Adelic
import CondensedFrontier.Cover
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier
namespace CondensedApex.IntegralCover
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
open CondensedFrontier.Scale CondensedApex.Adelic
local notation "H" => ProfiniteIntegers
local notation "Pr" => Nat.Primes
abbrev B (p : Pr) := series p.val
abbrev C₀ (p : Pr) := integral p.val

/-- Independent precision functions for each finite place. -/
structure Index where
  val : Pr → Weight

instance indexOrder : Preorder Index where
  le a b := ∀ p, a.val p ≤ b.val p
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k p := (h p).trans (k p)

instance indexFiltered : IsFiltered Index where
  nonempty := ⟨⟨fun _ => ⟨id,fun n => ⟨n,fun _ => id⟩⟩⟩⟩
  cocone_objs a b := ⟨⟨fun p => common (a.val p) (b.val p)⟩,
    homOfLE (fun _ _ => min_le_left _ _),homOfLE (fun _ _ => min_le_right _ _),trivial⟩
  cocone_maps _ _ _ _ := ⟨_,𝟙 _,Subsingleton.elim _ _⟩

def change {a b : Index} (f : a ⟶ b) (p : Pr) : a.val p ⟶ b.val p :=
  homOfLE (leOfHom f p)

def productStages : Index ⥤ A where
  obj _ := ∏ᶜ B
  map f := Pi.lift (f := B) (fun p =>
    Pi.π B p ≫ (stages p.2.two_le).map (change f p))
  map_id a := by
    apply Pi.hom_ext
    intro p
    erw [Pi.lift_comp_π,show change (𝟙 a) p = 𝟙 _ from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id,Category.comp_id]
  map_comp f g := by
    apply Pi.hom_ext
    intro p
    rw [Pi.lift_comp_π,Category.assoc,Pi.lift_comp_π]
    erw [← Category.assoc _ (Pi.π B p),Pi.lift_comp_π,
      Category.assoc (Pi.π B p),← CategoryTheory.Functor.map_comp]
    exact congrArg (fun z => Pi.π B p ≫ (stages p.2.two_le).map z) (Subsingleton.elim _ _)

def productCover : Cocone productStages where
  pt := ∏ᶜ C₀
  ι :=
    { app a := Pi.lift (f := C₀) (fun p =>
        Pi.π B p ≫ (cone p.2.two_le).ι.app (a.val p))
      naturality := by
        intro a b f
        apply Pi.hom_ext
        intro p
        change (_ ≫ _) ≫ Pi.π C₀ p = (_ ≫ 𝟙 _) ≫ Pi.π C₀ p
        erw [Category.comp_id,Category.assoc,Pi.lift_comp_π,Pi.lift_comp_π,← Category.assoc]
        dsimp only [productStages]
        erw [Pi.lift_comp_π,Category.assoc,Cocone.w] }

lemma projection (a : Index) (p : Pr) :
    productCover.ι.app a ≫ Pi.π C₀ p = Pi.π B p ≫ leg p.2.two_le (a.val p) :=
  Pi.lift_comp_π _ _

lemma product_mono (a : Index) : Mono (productCover.ι.app a) := by
  constructor
  intro T u v h
  apply Pi.hom_ext (f := B)
  intro p
  have := leg_mono p.2.two_le (a.val p)
  apply (cancel_mono (leg p.2.two_le (a.val p))).mp
  erw [Category.assoc,Category.assoc,← projection,← Category.assoc,h,Category.assoc]

def product_union : IsColimit productCover := by
  apply bySections _ product_mono
  intro T x
  choose a u hu using fun p : Pr => represent p.2.two_le (x ≫ Pi.π C₀ p)
  refine ⟨⟨a⟩,Pi.lift (f := B) u,?_⟩
  apply Pi.hom_ext (f := C₀)
  intro p
  erw [Category.assoc,projection,← Category.assoc,Pi.lift_comp_π]
  exact hu p

def nullProduct : integers ≅ ∏ᶜ C₀ :=
  Null.mapIso Crt.profiniteIso ≪≫ PreservesProduct.iso Null Crt.factors

def stageProduct : productSpace H ≅ ∏ᶜ B :=
  have : PreservesLimitsOfShape (Discrete Pr) copies :=
    preservesLimitsOfShape_of_natIso copiesIso
  powerFunctor.mapIso Crt.profiniteIso ≪≫ PreservesProduct.iso powerFunctor Crt.factors

end CondensedApex.IntegralCover
