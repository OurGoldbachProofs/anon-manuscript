import CondensedCrown.KoszulConvolution
import CondensedCrown.KoszulDeformation
import CondensedZenith.KoszulDual

/-! A joint Weierstrass theorem in the additive category. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard

variable {p : ℕ} {X Y : A}

lemma diagonal_retraction (d : ℕ) {f : X ⟶ Y} {g : Y ⟶ X} (r : f ≫ g = 𝟙 X) :
    diagonalMap d f ≫ diagonalMap d g = 𝟙 _ := by
  rw [diagonal_comp,r]
  apply biproduct.hom_ext
  intro i
  rw [diagonalMap,biproduct.map_π,Category.comp_id,Category.id_comp]

/-- The leading term of the second operator is prescribed only modulo
the leading term of the first. -/
theorem leading_pair (hp : 2 ≤ p) (d e : ℕ) (y a b : plane p ⟶ plane p)
    (hy : y ≫ prefixMap (series p) d = yShift p e ≫ prefixMap (series p) d)
    (h : (xShift p d + p • a) ≫ (y + p • b) =
      (y + p • b) ≫ (xShift p d + p • a)) :
    ∃ q : plane p ⟶ block (Adic p) (d*e),
      Resolution (xShift p d + p • a) (y + p • b) q := by
  obtain ⟨q,hq⟩ := deform_pair (product_complete (product_complete (adic_complete hp)))
    (shift_drop (series p) d) (exact_prefix (series p) d) (pad_prefix (series p) d)
    (hy.trans (prefix_natural (shiftIter (Adic p) e) d))
    (diagonal_retraction d (shift_drop (Adic p) e)) (diagonal_exact d (exact_prefix (Adic p) e)) h
  exact ⟨_,post_iso hq (rectangle _ _ _)⟩

/-- The perturbing operators need not be formal multipliers.
Only the resulting pair is required to commute. -/
theorem commuting_pair (hp : 2 ≤ p) (d e : ℕ) (a b : plane p ⟶ plane p)
    (h : (xShift p d + p • a) ≫ (yShift p e + p • b) =
      (yShift p e + p • b) ≫ (xShift p d + p • a)) :
    ∃ q : plane p ⟶ block (Adic p) (d*e),
      Resolution (xShift p d + p • a) (yShift p e + p • b) q :=
  leading_pair hp d e _ _ _ rfl h

theorem regular_pair (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) :
    ∃ q : plane p ⟶ block (Adic p) (d*e), Resolution (horizontal d a) (vertical e b) q :=
  commuting_pair hp d e _ _ (pair_commute hp d e a b)

abbrev intersection (d e : ℕ) (a b : Series p) := cokernel (first (horizontal d a) (vertical e b))

def free_quotient (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) :
    intersection d e a b ≅ block (Adic p) (d*e) :=
  let h := (regular_pair hp d e a b).choose_spec
  quotientIso h.exactAtBase h.epi

theorem intersection_solid (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) :
    IsLightSolid (intersection d e a b) :=
  isLightSolid_of_iso (adic_window_solid hp _) (free_quotient hp d e a b).symm

def internal_free (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) :
    (ihom (D₀ (intersection d e a b))).obj (target hp) ≅ D₀ (block (Adic p) (d*e)) :=
  changeInput (fromHeart.mapIso (free_quotient hp d e a b)) _ ≪≫ selfDual hp _

lemma block_pure {G : Type 1} [AddCommGroup G] {n : ℕ} (d : ℕ)
    (s : PureExt X Y n G) : PureExt (block X d) Y n (Fin d → G) := by
  let e (k : ℕ) := Abelian.Ext.biproductAddEquiv (biproduct.isBilimit (windows X d)) Y k
  refine ⟨⟨(e n).trans (AddEquiv.piCongrRight fun _ => s.1.some)⟩,?_⟩
  intro k hk
  have := s.2 k hk
  exact (e k).toEquiv.subsingleton

theorem external_free (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) :
    SingleHom (intersection d e a b) (Adic p) 0 (Fin (d*e) → Points (Adic p)) :=
  (pure_move (extSourceIso _ (free_quotient hp d e a b))
    (block_pure _ (pure_zero (adic_end hp) (adic_self_ext hp)))).single

abbrev specialFiber (d e : ℕ) (a b : Series p) := cokernel (three p (horizontal d a) (vertical e b))

def fiber_jet (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) : specialFiber d e a b ≅ jet p (d*e) :=
  mod_quotient hp (regular_pair hp d e a b).choose_spec

def internal_fiber (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) :
    (ihom (D₀ (specialFiber d e a b))).obj (target hp) ≅
      (D₀ (block (disc (ZMod p)) (d*e)))⟦(-1:ℤ)⟧ :=
  changeInput (fromHeart.mapIso (fiber_jet hp d e a b)) _ ≪≫ internal_jet hp _ ≪≫
    (shiftFunctor DSolid (-1:ℤ)).mapIso (fromHeart.mapIso (finiteResidues hp _))

theorem external_fiber (hp : 2 ≤ p) (d e : ℕ) (a b : Series p) :
    SingleHom (specialFiber d e a b) (Adic p) 1 (ULift.{1} (Fin (d*e) → ZMod p)) :=
  (pure_move (extSourceIso _ (fiber_jet hp d e a b))
    (pure_one (jet_hom hp _) (jet_ext hp _) (jet_high hp _))).small

end CondensedCrown.Weierstrass
