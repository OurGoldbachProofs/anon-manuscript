import CondensedCrown.KoszulRegular

/-! Evaluation on a formal graph whose constant term is divisible by p. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard

attribute [local instance] power_add
variable {p : ℕ}

abbrev scalar (p : ℕ) := Adic p ⟶ Adic p

def graphTail (b : ℕ → scalar p) : plane p ⟶ plane p :=
  multiply fun i => powerFunctor.map (b i)

def graphConstant (c : scalar p) : plane p ⟶ plane p :=
  powerFunctor.map (powerFunctor.map c)

/-- The relation Y − X b(X) − p c. -/
def graphRelation (c : scalar p) (b : ℕ → scalar p) : plane p ⟶ plane p :=
  yShift p 1 - graphTail b ≫ xShift p 1 - p • graphConstant c

lemma graph_commute (c : scalar p) (b : ℕ → scalar p) :
    atX p ≫ graphRelation c b = graphRelation c b ≫ atX p := by
  let x := xShift p 1
  have he : atX p = x - p • 𝟙 _ := by
    rw [atX,show x = shiftRight (series p) by simp [x,xShift,shiftIter]]
  have hx : x ≫ yShift p 1 = yShift p 1 ≫ x := shift_natural _ _
  have hb : x ≫ graphTail b = graphTail b ≫ x := power_commute _ _
  have hq : x ≫ graphConstant c = graphConstant c ≫ x := shift_natural _ _
  rw [he,Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.nsmul_comp,
    Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  congr 1
  rw [graphRelation,Preadditive.comp_sub,Preadditive.sub_comp,Preadditive.nsmul_comp,
    Preadditive.comp_nsmul,hq,Preadditive.comp_sub,Preadditive.sub_comp,hx,
    ← Category.assoc x,hb,Category.assoc]

theorem graph_regular (hp : 2 ≤ p) (c : scalar p) (b : ℕ → scalar p) :
    ∃ q : plane p ⟶ Adic p, Resolution (atX p) (graphRelation c b) q := by
  let y := yShift p 1 - graphTail b ≫ xShift p 1
  have hy : y ≫ prefixMap (series p) 1 = yShift p 1 ≫ prefixMap (series p) 1 := by
    unfold y
    rw [Preadditive.sub_comp,Category.assoc,xShift,shift_prefix,comp_zero,sub_zero]
  have he : atX p = xShift p 1 + p • (-𝟙 _) := by
    simp [atX,xShift,shiftIter,sub_eq_add_neg]
  have hg : graphRelation c b = y + p • (-graphConstant c) := by
    rw [smul_neg,← sub_eq_add_neg]
    rfl
  have hc := graph_commute c b
  rw [he,hg] at hc ⊢
  obtain ⟨q,hq⟩ := leading_pair hp 1 1 y _ _ hy hc
  exact ⟨_,post_iso hq (oneBlock _)⟩

abbrev graph (c : scalar p) (b : ℕ → scalar p) := cokernel (first (atX p) (graphRelation c b))

def graph_quotient (hp : 2 ≤ p) (c : scalar p) (b : ℕ → scalar p) : graph c b ≅ Adic p :=
  let h := (graph_regular hp c b).choose_spec
  quotientIso h.exactAtBase h.epi

def graph_internal (hp : 2 ≤ p) (c : scalar p) (b : ℕ → scalar p) :
    (ihom (D₀ (graph c b))).obj (target hp) ≅ target hp :=
  changeInput (fromHeart.mapIso (graph_quotient hp c b)) _ ≪≫ dualAdic hp

theorem graph_external (hp : 2 ≤ p) (c : scalar p) (b : ℕ → scalar p) :
    SingleHom (graph c b) (Adic p) 0 (Points (Adic p)) :=
  (pure_move (extSourceIso _ (graph_quotient hp c b))
    (pure_zero (adic_end hp) (adic_self_ext hp))).single

end CondensedCrown.Weierstrass
