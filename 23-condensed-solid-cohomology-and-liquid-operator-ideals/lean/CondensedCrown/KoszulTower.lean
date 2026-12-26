import CondensedCrown.KoszulGap
import CondensedCrown.KoszulDeformation

/-! Successively setting all variables equal to p. Each layer is a
short exact sequence and respects every subsequent coordinate action. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open CondensedDeep CondensedDeepExt CondensedFrontier CondensedApex.Division
open CondensedZenith.Koszul
namespace CondensedCrown.Weierstrass
local notation "A" => LightCondAb

attribute [local instance] power_add
variable {p : ℕ} {X : A}

def translate (p : ℕ) (X : A) : productSpace X ⟶ productSpace X := shiftRight X - p • 𝟙 _

def specialize (h : Complete p X) : productSpace X ⟶ X :=
  (adjust (product_complete h) (shiftLeft X ≫ (-𝟙 _))).inv ≫ coord X 0

lemma specialization_zero (h : Complete p X) : translate p X ≫ specialize h = 0 := by
  simpa only [translate,specialize,smul_neg,← sub_eq_add_neg] using
    deform_zero (product_complete h) (shift_split X) (shift_zero X) (-𝟙 _)

theorem specialization_exact (h : Complete p X) :
    (ShortComplex.mk (translate p X) (specialize h) (specialization_zero h)).ShortExact := by
  have m : Mono (shiftRight X) := mono_of_mono_fac (shift_split X)
  have s := ShortComplex.ShortExact.mk' (constant_exact X) m (constant_epi X)
  refine ShortComplex.shortExact_of_iso ?_
    (deform_exact (product_complete h) (shift_split X) s (-𝟙 _))
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [translate,sub_eq_add_neg]) (by simp [specialize])

lemma specialize_natural (h : Complete p X) (g : X ⟶ X) :
    powerFunctor.map g ≫ specialize h = specialize h ≫ g := by
  let i := adjust (product_complete h) (shiftLeft X ≫ (-𝟙 _))
  have hi : i.hom ≫ powerFunctor.map g = powerFunctor.map g ≫ i.hom := by
    unfold i
    erw [adjust_hom,Preadditive.add_comp,Preadditive.comp_add,Preadditive.nsmul_comp,
      Preadditive.comp_nsmul,Category.id_comp,Preadditive.comp_neg,
      Category.comp_id,Preadditive.neg_comp,Preadditive.comp_neg,left_natural]
  apply (cancel_epi i.hom).mp
  change i.hom ≫ powerFunctor.map g ≫ i.inv ≫ coord X 0 =
    i.hom ≫ (i.inv ≫ coord X 0) ≫ g
  rw [← Category.assoc,hi,Category.assoc,Category.assoc i.inv,
    Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc,power_coord]

lemma translate_natural (p : ℕ) (g : X ⟶ X) :
    translate p X ≫ powerFunctor.map g = powerFunctor.map g ≫ translate p X := by
  erw [translate,Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.nsmul_comp,
    Preadditive.comp_nsmul,Category.id_comp,right_natural]

def cube (p : ℕ) : ℕ → A
  | 0 => Adic p
  | k+1 => productSpace (cube p k)

lemma cube_complete (hp : 2 ≤ p) (k : ℕ) : Complete p (cube p k) := by
  induction k with
  | zero => exact adic_complete hp
  | succ k h => exact product_complete h

def axes (p : ℕ) : (k : ℕ) → Fin k → (cube p k ⟶ cube p k)
  | 0 => Fin.elim0
  | k+1 => Fin.cases (translate p (cube p k)) fun i => powerFunctor.map (axes p k i)

def atTuple (hp : 2 ≤ p) : (k : ℕ) → (cube p k ⟶ Adic p)
  | 0 => 𝟙 _
  | k+1 => specialize (cube_complete hp k) ≫ atTuple hp k

lemma axis_zero (p k : ℕ) : axes p (k+1) 0 = translate p (cube p k) := rfl

lemma axis_succ (p k : ℕ) (i : Fin k) :
    axes p (k+1) i.succ = powerFunctor.map (axes p k i) := by
  rfl

theorem axes_commute (p k : ℕ) (i j : Fin k) :
    axes p k i ≫ axes p k j = axes p k j ≫ axes p k i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact translate_natural p (axes p k j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (translate_natural p (axes p k i)).symm
      | succ j =>
        exact (powerFunctor.map_comp _ _).symm.trans
          ((congrArg powerFunctor.map (ih i j)).trans (powerFunctor.map_comp _ _))

def RegularTower {Y : A} : (k : ℕ) → (X : A) → (Fin k → (X ⟶ X)) → (X ⟶ Y) → Prop
  | 0, _, _, q => IsIso q
  | k+1, V, f, q =>
      ∃ (B : A) (r : V ⟶ B) (t : Fin k → (B ⟶ B)) (s : B ⟶ Y) (w : f 0 ≫ r = 0),
        (ShortComplex.mk (f 0) r w).ShortExact ∧
        (∀ i, f i.succ ≫ r = r ≫ t i) ∧ q = r ≫ s ∧ RegularTower k B t s

theorem all_regular (hp : 2 ≤ p) (k : ℕ) :
    RegularTower k (cube p k) (axes p k) (atTuple hp k) := by
  induction k with
  | zero => rw [RegularTower,atTuple]; change IsIso (𝟙 (Adic p)); infer_instance
  | succ k ih =>
    rw [RegularTower]
    exact ⟨cube p k,specialize (cube_complete hp k),axes p k,atTuple hp k,
      specialization_zero _,specialization_exact _,fun i => specialize_natural _ (axes p k i),rfl,ih⟩

end CondensedCrown.Weierstrass
