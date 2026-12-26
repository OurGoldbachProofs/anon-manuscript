import CondensedZenith.KoszulRectangle

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
namespace CondensedZenith.Koszul
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard
attribute [local instance] power_add
variable {p d e : ℕ} {X Y Z : A} {x y : X ⟶ X} {u : X ⟶ Y}

lemma post_iso (s : Resolution x y u) (i : Y ≅ Z) : Resolution x y (u ≫ i.hom) := by
  have k : first x y ≫ u ≫ i.hom = 0 := by rw [← Category.assoc,s.annihilate,zero_comp]
  have : Epi u := s.epi
  refine ⟨s.commute,s.mono,s.exactAtPair,k,?_,inferInstance⟩
  refine ShortComplex.exact_of_iso ?_ s.exactAtBase
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) i (by simp) (by simp)

def xShift (p d : ℕ) : plane p ⟶ plane p := shiftIter (series p) d

def yShift (p e : ℕ) : plane p ⟶ plane p := powerFunctor.map (shiftIter (Adic p) e)

lemma monomial (X : A) (d : ℕ) :
    lowerTerms (fun _ : Fin d => 0 : Fin d → (X ⟶ X)) = 0 := by
  simp only [lowerTerms,powerFunctor.map_zero,zero_comp,Finset.sum_const_zero]

lemma xPower (p d : ℕ) : alongX (0 : poly p d) = xShift p d := by
  simp only [alongX,Pi.zero_apply,powerFunctor.map_zero,outer,monomial,smul_zero,add_zero,xShift]

lemma yPower (p e : ℕ) : alongY (0 : poly p e) = yShift p e := by
  rw [alongY,distinguished,yShift]
  erw [monomial,smul_zero,add_zero]

def truncation (hp : 2 ≤ p) (d e : ℕ) : plane p ⟶ block (Adic p) (d*e) :=
  normalForm hp (0 : poly p d) (0 : poly p e) ≫ (rectangle _ _ _).hom

theorem power_resolution (hp : 2 ≤ p) (d e : ℕ) :
    Resolution (xShift p d) (yShift p e) (truncation hp d e) := by
  rw [← xPower,← yPower]
  exact post_iso (resolution hp _ _) (rectangle _ _ _)

/-- The two translations by p, acting on their displayed coordinate axes. -/
def atX (p : ℕ) : plane p ⟶ plane p := shiftRight (series p) - p • 𝟙 _

def atY (p : ℕ) : plane p ⟶ plane p :=
  powerFunctor.map (shiftRight (Adic p)) - p • 𝟙 _

def linear (p : ℕ) : poly p 1 := fun _ => -𝟙 _

lemma linear_low (X : A) :
    lowerTerms (fun _ : Fin 1 => -𝟙 X) = -𝟙 (productSpace X) := by
  simp only [lowerTerms,Fin.sum_univ_one,shiftIter,powerFunctor.map_neg,powerFunctor.map_id]
  erw [Category.comp_id]
  rfl

lemma linearX (p : ℕ) : alongX (linear p) = atX p := by
  have e : (fun i => powerFunctor.map (linear p i)) = (fun _ : Fin 1 => -𝟙 (series p)) := by
    funext i
    rw [linear,powerFunctor.map_neg,powerFunctor.map_id]
    rfl
  rw [alongX,outer,atX,e,linear_low]
  simp only [shiftIter,Category.id_comp,smul_neg,sub_eq_add_neg]

lemma linearY (p : ℕ) : alongY (linear p) = atY p := by
  unfold linear
  rw [alongY,distinguished,atY,linear_low]
  simp only [shiftIter,Category.id_comp,smul_neg,sub_eq_add_neg,
    powerFunctor.map_add,powerFunctor.map_neg,powerFunctor.map_nsmul,powerFunctor.map_id]

def atPoint (hp : 2 ≤ p) : plane p ⟶ Adic p :=
  normalForm hp (linear p) (linear p) ≫ (oneBlock _).hom ≫ (oneBlock _).hom

theorem point_resolution (hp : 2 ≤ p) :
    Resolution (atX p) (atY p) (atPoint hp) := by
  rw [← linearX,← linearY]
  exact post_iso (resolution hp _ _) (oneBlock _ ≪≫ oneBlock _)

abbrev pointQuotient (p : ℕ) := cokernel (first (atX p) (atY p))

def point_quotient (hp : 2 ≤ p) : pointQuotient p ≅ Adic p :=
  quotientIso (point_resolution hp).exactAtBase (point_resolution hp).epi

def internal_point (hp : 2 ≤ p) :
    (ihom (D₀ (pointQuotient p))).obj (target hp) ≅ target hp :=
  changeInput (fromHeart.mapIso (point_quotient hp)) _ ≪≫ dualAdic hp

theorem external_point (hp : 2 ≤ p) :
    SingleHom (pointQuotient p) (Adic p) 0 (Points (Adic p)) :=
  (pure_move (extSourceIso (Adic p) (point_quotient hp))
    (pure_zero (adic_end hp) (adic_self_ext hp))).single

end CondensedZenith.Koszul
