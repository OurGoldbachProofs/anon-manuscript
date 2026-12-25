import CondensedAnalytic.LiquidTheory.Cube

/-! The family of truncations x ↦ 1_{j ≥ n} xⱼ. Its difference
has a single surviving coordinate. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ

def before (j : ℕ) : LocallyConstant S ℤ :=
  LocallyConstant.charFn ℤ (U := OnePoint.some '' Set.Iic j) ⟨
    ((Set.finite_le_nat j).image OnePoint.some).isClosed,
    OnePoint.isOpenMap_coe _ (isOpen_discrete _)⟩

@[simp] lemma before_inf (j : ℕ) : before j OnePoint.infty = 0 :=
  (LocallyConstant.charFn_eq_zero _ _ _).mpr OnePoint.infty_notMem_image_coe

lemma before_nat (j n : ℕ) :
    before j (OnePoint.some n) = if n ≤ j then 1 else 0 := by
  by_cases h : n ≤ j
  · rw [ite_eq_left h]
    exact (LocallyConstant.charFn_eq_one _ _ _).mpr ⟨n,h,rfl⟩
  · rw [ite_eq_right h]
    apply (LocallyConstant.charFn_eq_zero _ _ _).mpr
    rintro ⟨m, hm, e⟩
    exact h ((OnePoint.coe_injective e) ▸ hm)

variable {T : LightProfinite.{0}}
def truncation (a : Fr T ⟶ Q) : Fr (S ⊗ T) ⟶ Q :=
  (prodCoeffs (S ⊗ T)).symm (fun j =>
    ((before j).comap ⟨Prod.fst, continuous_fst⟩) *
    ((prodCoeffs T a j).comap ⟨Prod.snd, continuous_snd⟩))

lemma cut_eval (a : Fr T ⟶ Q) (j : ℕ) (x : ↥(S ⊗ T)) :
    prodCoeffs (S ⊗ T) (truncation a) j x = before j x.1 * prodCoeffs T a j x.2 := by
  rw [truncation, AddEquiv.apply_symm_apply]
  rfl

def tailFamily : Family Q Q where
  act T :=
    { toFun := truncation
      map_zero' := by
        apply coeff_ext
        intro j x
        rw [cut_eval, map_zero, map_zero]
        exact mul_zero _
      map_add' a b := by
        apply coeff_ext
        intro j x
        rw [cut_eval, map_add, map_add]
        change _ * (prodCoeffs T a j x.2 + prodCoeffs T b j x.2) =
          prodCoeffs _ (truncation a) j x + prodCoeffs _ (truncation b) j x
        rw [cut_eval, cut_eval, mul_add] }
  null T a := by
    change FrMap _ ≫ truncation a = 0
    apply coeff_ext
    intro j x
    rw [prodCoeffs_natural_apply, cut_eval, slice_apply, map_zero]
    exact (congrArg (· * prodCoeffs T a j x) (before_inf j)).trans (zero_mul _)
  nat {T U} i a := by
    change truncation (FrMap i ≫ a) = FrMap _ ≫ truncation a
    apply coeff_ext
    intro j x
    rw [prodCoeffs_natural_apply, cut_eval, cut_eval, prodCoeffs_natural_apply]
    rfl

abbrev tail : P ⊗ Q ⟶ Q := tailFamily.morphism

@[reassoc]
lemma test_tail (a : Fr T ⟶ Q) : test a ≫ tail = truncation a := tailFamily.spec a

lemma head_tail : head Q ≫ tail = 𝟙 Q := by
  apply hom_ext_freeSections
  intro T a
  rw [← Category.assoc, head_test, Category.assoc, test_tail, Category.comp_id]
  apply coeff_ext
  intro j x
  rw [prodCoeffs_natural_apply, cut_eval, slice_apply]
  change before j (OnePoint.some 0) * prodCoeffs T a j x = _
  rw [before_nat, ite_eq_left (Nat.zero_le j), one_mul]

abbrev diagonal : P ⊗ Q ⟶ Q := (difference ▷ Q) ≫ tail

@[reassoc]
lemma test_diff (a : Fr T ⟶ Q) :
    test a ≫ difference ▷ Q = test a - FrMap (step ▷ T) ≫ test a := by
  rw [test, Category.assoc, whisker_exchange, ← Category.assoc, projection_difference,
    Preadditive.sub_comp, Category.assoc]

lemma diagonal_eval (a : Fr T ⟶ Q) (j : ℕ) (x : ↥(S ⊗ T)) :
    prodCoeffs (S ⊗ T) (test a ≫ diagonal) j x =
      coordDelta j x.1 * prodCoeffs T a j x.2 := by
  rw [diagonal, ← Category.assoc, test_diff, Preadditive.sub_comp, Category.assoc,
    test_tail, map_sub]
  change prodCoeffs _ (truncation a) j x -
    prodCoeffs _ (FrMap (step ▷ T) ≫ truncation a) j x = _
  rw [prodCoeffs_natural_apply, cut_eval, cut_eval]
  change before j x.1 * prodCoeffs T a j x.2 -
    before j (succFun x.1) * prodCoeffs T a j x.2 = _
  rw [← sub_mul]
  congr 1
  induction x.1 using OnePoint.rec with
  | infty => rw [coordDelta_infty]; exact sub_self _
  | coe n =>
    rw [coordDelta_apply]
    change before j (OnePoint.some n) - before j (OnePoint.some (n+1)) = _
    rw [before_nat, before_nat, OnePoint.coe_eq_coe]
    split_ifs <;> omega

end CondensedAnalytic.LiquidTheory.Dirac
