import CondensedDeep.Coefficients
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory
namespace CondensedDeep

/-- The right shift inserts zero. The map here is 1 minus a weighted LEFT shift. -/
def tower (w : ℕ → ℕ) : ProdZ ⟶ ProdZ :=
  Pi.lift (f := fun _ : ℕ => 𝟙_ LightCondAb)
    (fun i => prodπ i - w i • prodπ (i+1))

lemma tower_proj (w : ℕ → ℕ) (i : ℕ) :
    tower w ≫ prodπ i = prodπ i - w i • prodπ (i+1) :=
  by unfold tower; change _ ≫ Pi.π (fun _ : ℕ => 𝟙_ LightCondAb) i = _; rw [Pi.lift_comp_π]

/-- Restrict the source to sequences whose first term is zero. -/
def radix (w : ℕ → ℕ) : ProdZ ⟶ ProdZ := right ≫ tower w

abbrev Completion (w : ℕ → ℕ) := cokernel (radix w)
abbrev Circle (w : ℕ → ℕ) := cokernel (tower w)

lemma integer_descent (w : ℕ → ℕ) (hw : ∀ i, 2 ≤ w i) (a : ℕ → ℤ)
    (ha : ∀ n, a n = w n • a (n+1)) (i : ℕ) : a i = 0 := by
  by_contra h
  have descend (n : ℕ) : a n ≠ 0 → a (n+1) ≠ 0 ∧
      (a (n+1)).natAbs < (a n).natAbs := by
    intro hn
    have hn' : a (n+1) ≠ 0 := fun e => hn (by rw [ha, e, smul_zero])
    refine ⟨hn', ?_⟩
    rw [ha n, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hn') (hw n)
  have hk (k : ℕ) : a (i+k) ≠ 0 ∧ (a (i+k)).natAbs + k ≤ (a i).natAbs := by
    induction k with
    | zero => exact ⟨h,le_rfl⟩
    | succ k ih =>
      obtain ⟨h₁,h₂⟩ := descend (i+k) ih.1
      exact ⟨h₁, by rw [← Nat.add_assoc i k 1]; omega⟩
  have := (hk ((a i).natAbs+1)).2
  omega

theorem tower_mono {w : ℕ → ℕ} (hw : ∀ i, 2 ≤ w i) : Mono (tower w) := by
  apply Preadditive.mono_of_cancel_zero
  intro X f hf
  apply hom_ext_freeSections
  intro T u
  rw [comp_zero]
  apply (prodCoeffs T).injective
  rw [map_zero]
  funext n
  apply LocallyConstant.ext
  intro t
  apply integer_descent w hw (fun i => prodCoeffs T (u ≫ f) i t) _ n
  intro i
  have h : (u ≫ f) ≫ prodπ i = w i • (u ≫ f) ≫ prodπ (i+1) := by
    have he : (u ≫ f) ≫ tower w ≫ prodπ i = 0 := by
      rw [Category.assoc, ← Category.assoc f, hf, zero_comp, comp_zero]
    rwa [tower_proj, Preadditive.comp_sub, Preadditive.comp_nsmul, sub_eq_zero] at he
  rw [prodCoeffs_apply, h, map_nsmul, LocallyConstant.smul_apply, prodCoeffs_apply]

theorem radix_mono {w : ℕ → ℕ} (hw : ∀ i, 2 ≤ w i) : Mono (radix w) := by
  have : Mono right := by
    constructor
    intro X f g e
    apply Pi.hom_ext
    intro i
    have h := congrArg (fun t => t ≫ prodπ (i+1)) e
    simpa only [Category.assoc, right_succ] using h
  have := tower_mono hw
  exact mono_comp _ _

def dirac (n : ℕ) : LiquidNullSequence.Free Point ⟶ ProdZ :=
  freeProfinite.map (point (OnePoint.some n)) ≫ etaLift

lemma dirac_proj (n i : ℕ) (t : Point) :
    unitCoeffs Point (dirac n ≫ prodπ i) t = if n = i then 1 else 0 := by
  change prodCoeffs Point (dirac n) i t = _
  unfold dirac
  rw [prodCoeffs_natural_apply, etaLift_coeffs]
  exact (show coordDelta i (OnePoint.some n) = _ by
    classical
    rw [coordDelta_apply i (OnePoint.some n)]
    simp)

lemma tower_zero (w : ℕ → ℕ) : dirac 0 ≫ tower w = dirac 0 := by
  apply Pi.hom_ext
  intro i
  change _ ≫ prodπ i = _ ≫ prodπ i
  rw [Category.assoc, tower_proj, Preadditive.comp_sub, Preadditive.comp_nsmul]
  have : dirac 0 ≫ prodπ (i+1) = 0 := by
    apply (unitCoeffs Point).injective
    apply LocallyConstant.ext
    intro t
    rw [dirac_proj, map_zero (unitCoeffs Point)]
    simp
  rw [this, smul_zero, sub_zero]

lemma tower_succ (w : ℕ → ℕ) (n : ℕ) :
    dirac (n+1) ≫ tower w = dirac (n+1) - w n • dirac n := by
  apply Pi.hom_ext
  intro i
  change _ ≫ prodπ i = _ ≫ prodπ i
  rw [Category.assoc, tower_proj, Preadditive.comp_sub, Preadditive.comp_nsmul,
    Preadditive.sub_comp, Preadditive.nsmul_comp]
  congr 1
  by_cases h : n = i
  · subst i
    apply (unitCoeffs Point).injective
    apply LocallyConstant.ext
    intro t
    rw [map_nsmul (unitCoeffs Point), map_nsmul (unitCoeffs Point), LocallyConstant.smul_apply,
      LocallyConstant.smul_apply, dirac_proj, dirac_proj, ite_eq_left rfl, ite_eq_left rfl]
  · apply (unitCoeffs Point).injective
    apply LocallyConstant.ext
    intro t
    rw [map_nsmul (unitCoeffs Point), map_nsmul (unitCoeffs Point), LocallyConstant.smul_apply,
      LocallyConstant.smul_apply, dirac_proj, dirac_proj, ite_eq_right (by omega), ite_eq_right h,
      smul_zero, smul_zero]

variable {A : Type} [AddCommGroup A]
lemma coeff_dirac (f : ProdZ ⟶ disc A) (n : ℕ) :
    coeff A f n = readLC Point (dirac n ≫ f) PUnit.unit := by
  unfold dirac
  rw [Category.assoc]
  exact (readLC_pull (point (OnePoint.some n)) _ PUnit.unit).symm

lemma transpose_zero (w : ℕ → ℕ) (f : ProdZ ⟶ disc A) :
    coeff A (tower w ≫ f) 0 = coeff A f 0 := by
  rw [coeff_dirac, ← Category.assoc, tower_zero, ← coeff_dirac]

lemma transpose_succ (w : ℕ → ℕ) (f : ProdZ ⟶ disc A) (n : ℕ) :
    coeff A (tower w ≫ f) (n+1) = coeff A f (n+1) - w n • coeff A f n := by
  rw [coeff_dirac, ← Category.assoc, tower_succ, Preadditive.sub_comp, Preadditive.nsmul_comp,
    map_sub (readLC Point (A := A)), map_nsmul (readLC Point (A := A)), coeff_dirac, coeff_dirac]
  rfl

lemma transpose_radix (w : ℕ → ℕ) (f : ProdZ ⟶ disc A) (n : ℕ) :
    coeff A (radix w ≫ f) n = coeff A f (n+1) - w n • coeff A f n := by
  rw [radix, Category.assoc, transpose_right, transpose_succ]

end CondensedDeep
