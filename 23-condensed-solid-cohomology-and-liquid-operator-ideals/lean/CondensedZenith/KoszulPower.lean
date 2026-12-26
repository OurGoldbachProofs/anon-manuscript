import CondensedZenith.KoszulActions
import CondensedZenith.KoszulBlocks

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedFrontier CondensedApex.Division
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {X : A} {p d : ℕ}

lemma exact_prefix (X : A) (d : ℕ) :
    (ShortComplex.mk (shiftIter X d) (prefixMap X d) (shift_prefix X d)).ShortExact := by
  have m : Mono (shiftIter X d) := mono_of_mono_fac (shift_drop X d)
  refine ShortComplex.shortExact_of_iso ?_ (short_quotient m)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (quotientShift X d)
    (by simp) (by simp [quotientShift])

lemma prefix_natural (f : X ⟶ X) (d : ℕ) :
    powerFunctor.map f ≫ prefixMap X d = prefixMap X d ≫ diagonalMap d f := by
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc,prefixMap,biproduct.lift_π,power_coord,Category.assoc,diagonalMap,
    biproduct.map_π,← Category.assoc,biproduct.lift_π]

/-- The iterated product, with the first variable on the outer index. -/
abbrev plane (p : ℕ) := productSpace (series p)

def outer (g : Fin d → (series p ⟶ series p)) : plane p ⟶ plane p :=
  shiftIter (series p) d + p • lowerTerms g

def correctionIso (hp : 2 ≤ p) (g : Fin d → (series p ⟶ series p)) :
    plane p ≅ plane p :=
  let a := CondensedApex.Division.drop (series p) d ≫ lowerTerms g
  have hi : IsIso (𝟙 (plane p) + p • a) := by
    simpa only [smul_neg,sub_neg_eq_add] using
      CondensedApex.Division.geometric (product_complete (product_complete (adic_complete hp))) (-a)
  asIso (𝟙 _ + p • a)

lemma correction_hom (hp : 2 ≤ p) (g : Fin d → (series p ⟶ series p)) :
    (correctionIso hp g).hom = 𝟙 (plane p) +
      p • (CondensedApex.Division.drop (series p) d ≫ lowerTerms g) := rfl

lemma outer_factor (hp : 2 ≤ p) (g : Fin d → (series p ⟶ series p)) :
    shiftIter (series p) d ≫ (correctionIso hp g).hom = outer g := by
  rw [correction_hom,Preadditive.comp_add,Category.comp_id,Preadditive.comp_nsmul,
    ← Category.assoc,shift_drop,Category.id_comp,outer]

def remainder (hp : 2 ≤ p) (g : Fin d → (series p ⟶ series p)) :
    plane p ⟶ block (series p) d :=
  (correctionIso hp g).inv ≫ prefixMap (series p) d

lemma outer_zero (hp : 2 ≤ p) (g : Fin d → (series p ⟶ series p)) :
    outer g ≫ remainder hp g = 0 := by
  rw [← outer_factor hp,remainder,Category.assoc,Iso.hom_inv_id_assoc,shift_prefix]

theorem outer_exact (hp : 2 ≤ p) (g : Fin d → (series p ⟶ series p)) :
    (ShortComplex.mk (outer g) (remainder hp g) (outer_zero hp g)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ (exact_prefix (series p) d)
  exact ShortComplex.isoMk (Iso.refl _) (correctionIso hp g) (Iso.refl _)
    (by simp [outer_factor]) (by simp [remainder])

variable {g : Fin d → (series p ⟶ series p)} {f : series p ⟶ series p}

lemma outer_commutes (h : ∀ i, g i ≫ f = f ≫ g i) :
    outer g ≫ powerFunctor.map f = powerFunctor.map f ≫ outer g := by
  rw [outer,Preadditive.add_comp,Preadditive.comp_add,Preadditive.nsmul_comp,
    Preadditive.comp_nsmul,shift_natural,lower_natural h]

lemma remainder_natural (hp : 2 ≤ p) (h : ∀ i, g i ≫ f = f ≫ g i) :
    powerFunctor.map f ≫ remainder hp g = remainder hp g ≫ diagonalMap d f := by
  have hc : (correctionIso hp g).hom ≫ powerFunctor.map f =
      powerFunctor.map f ≫ (correctionIso hp g).hom := by
    erw [correction_hom,Preadditive.add_comp,Preadditive.comp_add,Preadditive.nsmul_comp,
      Preadditive.comp_nsmul,Category.id_comp,Category.assoc,
      lower_natural h,← Category.assoc,drop_natural,Category.assoc]
  apply (cancel_epi (correctionIso hp g).hom).mp
  rw [← Category.assoc,hc,remainder,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc (correctionIso hp g).hom,Iso.hom_inv_id_assoc,prefix_natural]

end CondensedZenith.Koszul
