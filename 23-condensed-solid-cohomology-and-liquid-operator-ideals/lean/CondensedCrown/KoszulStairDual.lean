import CondensedCrown.KoszulStair

/-! Presentations after imposing one further family of relations. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard

variable {R X Y U V Z : A} {d p : ℕ}

lemma two_zero {f : R ⟶ X} {g : U ⟶ X} {q : X ⟶ Y} :
    biprod.desc f g ≫ q = 0 ↔ f ≫ q = 0 ∧ g ≫ q = 0 := by
  constructor
  · intro h
    constructor
    · simpa only [← Category.assoc,biprod.inl_desc,comp_zero] using
        congrArg ((biprod.inl : R ⟶ R ⊞ U) ≫ ·) h
    simpa only [← Category.assoc,biprod.inr_desc,comp_zero] using
      congrArg ((biprod.inr : U ⟶ R ⊞ U) ≫ ·) h
  rintro ⟨h,k⟩
  apply biprod.hom_ext'
  · rw [← Category.assoc,biprod.inl_desc,h,comp_zero]
  rw [← Category.assoc,biprod.inr_desc,k,comp_zero]

variable {f : R ⟶ X} {g : U ⟶ X} {q : X ⟶ Y} {r : V ⟶ Y} {t : U ⟶ V} {m : Y ⟶ Z}

lemma compose_zero (a : f ≫ q = 0) (b : r ≫ m = 0) (e : g ≫ q = t ≫ r) :
    biprod.desc f g ≫ q ≫ m = 0 :=
  two_zero.mpr ⟨by rw [← Category.assoc,a,zero_comp],
    by rw [← Category.assoc,e,Category.assoc,b,comp_zero]⟩

theorem compose_exact {a : f ≫ q = 0} {b : r ≫ m = 0}
    (s : (ShortComplex.mk f q a).Exact) (u : (ShortComplex.mk r m b).Exact)
    (hq : Epi q) (ht : Epi t) (hm : Epi m) (e : g ≫ q = t ≫ r) :
    (ShortComplex.mk (biprod.desc f g) (q ≫ m) (compose_zero a b e)).Exact := by
  apply exact_of_desc
  intro T k hk
  obtain ⟨hf,hg⟩ := two_zero.mp hk
  obtain ⟨w,hw⟩ := s.desc' k hf
  change q ≫ w = k at hw
  have hh : r ≫ w = 0 := by
    apply (cancel_epi t).mp
    rw [← Category.assoc,← e,Category.assoc,hw,hg,comp_zero]
  obtain ⟨v,hv⟩ := u.desc' w hh
  change m ≫ v = w at hv
  exact ⟨v,by rw [Category.assoc,hv,hw]⟩

def stairReduced (p : ℕ) (h : Fin d → ℕ) :=
  biprod.desc (boundary p h) (p • 𝟙 (plane p))

abbrev thick (p : ℕ) (h : Fin d → ℕ) := cokernel (boundary p h)
abbrev thin (p : ℕ) (h : Fin d → ℕ) := cokernel (stairReduced p h)

def thick_quotient (p : ℕ) {h : Fin d → ℕ} (hh : Antitone h) :
    thick p h ≅ block (Adic p) (∑ i, h i) :=
  quotientIso (stair_exact hh p) (stair_epi p h)

def stair_jet (hp : 2 ≤ p) {h : Fin d → ℕ} (hh : Antitone h) :
    thin p h ≅ jet p (∑ i, h i) := by
  have hq := stair_epi p h
  have ht := mod_epi p (∑ i, h i)
  have e : (p • 𝟙 _) ≫ staircase p h = staircase p h ≫ (p • 𝟙 _) := by
    rw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,Category.comp_id]
  exact quotientIso (compose_exact (stair_exact hh p)
    (r := p • 𝟙 _) (m := modMap p (∑ i, h i)) (b := (modSequence p (∑ i, h i)).zero)
    (mod_exact hp _).exact hq hq ht e) inferInstance

def stair_internal (hp : 2 ≤ p) {h : Fin d → ℕ} (hh : Antitone h) :
    (ihom (D₀ (thin p h))).obj (target hp) ≅
      (D₀ (block (disc (ZMod p)) (∑ i, h i)))⟦(-1:ℤ)⟧ :=
  changeInput (fromHeart.mapIso (stair_jet hp hh)) _ ≪≫ internal_jet hp _ ≪≫
    (shiftFunctor DSolid (-1:ℤ)).mapIso (fromHeart.mapIso (finiteResidues hp _))

theorem stair_external (hp : 2 ≤ p) {h : Fin d → ℕ} (hh : Antitone h) :
    SingleHom (thin p h) (Adic p) 1 (ULift.{1} (Fin (∑ i, h i) → ZMod p)) :=
  (pure_move (extSourceIso _ (stair_jet hp hh))
    (pure_one (jet_hom hp _) (jet_ext hp _) (jet_high hp _))).small

/-- Two columns of heights two and one give the square of the augmentation ideal. -/
def firstOrder (i : Fin 2) : ℕ := 2 - i.val

theorem first_order_antitone : Antitone firstOrder :=
  fun _ _ hi => Nat.sub_le_sub_left hi _

lemma first_order_rank : ∑ i, firstOrder i = 3 := by
  rw [Fin.sum_univ_two]; rfl

def first_order_dual (hp : 2 ≤ p) :
    (ihom (D₀ (thin p firstOrder))).obj (target hp) ≅
      (D₀ (block (disc (ZMod p)) 3))⟦(-1:ℤ)⟧ := by
  have e := stair_internal hp first_order_antitone
  rw [first_order_rank] at e
  exact e

theorem first_order_external (hp : 2 ≤ p) :
    SingleHom (thin p firstOrder) (Adic p) 1 (ULift.{1} (Fin 3 → ZMod p)) := by
  have e := stair_external hp first_order_antitone
  rw [first_order_rank] at e
  exact e

end CondensedCrown.Weierstrass
