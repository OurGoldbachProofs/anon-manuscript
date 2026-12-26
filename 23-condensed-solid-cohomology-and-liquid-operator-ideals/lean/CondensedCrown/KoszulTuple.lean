import CondensedCrown.KoszulTower

/-! The simultaneous quotient for any finite number of affine coordinates,
including the empty tuple. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory DerivedCondensed.Light SolidDerivedAPI LiquidNullSequence
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedDeepExt.Solid CondensedFrontier.Internal DetectionAPI
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts HasDerivedCategory.standard

variable {X Y : A} {k p : ℕ}

lemma tower_descent {f : Fin k → (X ⟶ X)} {q : X ⟶ Y} (h : RegularTower k X f q) :
    Epi q ∧ (∀ i, f i ≫ q = 0) ∧
    ∀ (Z : A) (u : X ⟶ Z), (∀ i, f i ≫ u = 0) → ∃ v, q ≫ v = u := by
  induction k generalizing X with
  | zero =>
    rw [RegularTower] at h
    exact ⟨inferInstance,fun i => Fin.elim0 i,fun _ u _ => ⟨inv q ≫ u,IsIso.hom_inv_id_assoc q _⟩⟩
  | succ k ih =>
    rw [RegularTower] at h
    obtain ⟨B,r,t,s,w,hs,ht,rfl,h⟩ := h
    obtain ⟨he,hz,hd⟩ := ih h
    have : Epi r := hs.epi_g
    refine ⟨inferInstance,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [← Category.assoc,w,zero_comp]
      | succ i => rw [← Category.assoc,ht,Category.assoc,hz,comp_zero]
    intro Z u hu
    obtain ⟨g,hg⟩ := hs.exact.desc' u (hu 0)
    change r ≫ g = u at hg
    obtain ⟨v,hv⟩ := hd Z g (fun i => (cancel_epi r).mp (by
      rw [← Category.assoc,← ht,Category.assoc,hg,hu,comp_zero]))
    exact ⟨v,by rw [Category.assoc,hv,hg]⟩

abbrev relationMap (f : Fin k → (X ⟶ X)) : block X k ⟶ X :=
  biproduct.desc (f := windows X k) f

lemma tower_zero {f : Fin k → (X ⟶ X)} {q : X ⟶ Y} (h : RegularTower k X f q) :
    relationMap f ≫ q = 0 := by
  apply biproduct.hom_ext'
  intro i
  rw [← Category.assoc,relationMap,biproduct.ι_desc,(tower_descent h).2.1,comp_zero]

theorem tower_exact {f : Fin k → (X ⟶ X)} {q : X ⟶ Y} (h : RegularTower k X f q) :
    (ShortComplex.mk (relationMap f) q (tower_zero h)).Exact := by
  apply exact_of_desc
  intro T u hu
  apply (tower_descent h).2.2
  intro i
  have e := congrArg (biproduct.ι (windows X k) i ≫ ·) hu
  rwa [← Category.assoc,relationMap,biproduct.ι_desc,comp_zero] at e

abbrev tuple (p k : ℕ) := cokernel (relationMap (axes p k))

def tuple_quotient (hp : 2 ≤ p) (k : ℕ) : tuple p k ≅ Adic p :=
  quotientIso (tower_exact (all_regular hp k)) (tower_descent (all_regular hp k)).1

def tuple_internal (hp : 2 ≤ p) (k : ℕ) :
    (ihom (D₀ (tuple p k))).obj (target hp) ≅ target hp :=
  changeInput (fromHeart.mapIso (tuple_quotient hp k)) _ ≪≫ dualAdic hp

theorem tuple_external (hp : 2 ≤ p) (k : ℕ) :
    SingleHom (tuple p k) (Adic p) 0 (Points (Adic p)) :=
  (pure_move (extSourceIso _ (tuple_quotient hp k))
    (pure_zero (adic_end hp) (adic_self_ext hp))).single

end CondensedCrown.Weierstrass
