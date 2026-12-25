import CondensedAnalytic.LiquidTheory.Rounded

/-! Binary reindexing of null sequences. On the quotient by the binary
cube the two children of each node add up to their parent. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ
open Filter

def oddFun : S → S
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some n => OnePoint.some (2*n+1)

def oddMap : S ⟶ S :=
  CompHausLike.ofHom _ ⟨oddFun, by
    rw [LightProfinite.continuous_iff_convergent]
    have h := (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp
      continuous_id
    exact h.comp (tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2*n+1)
      (fun n => by dsimp; omega) tendsto_id)⟩

lemma odd_inf : base ≫ FrMap oddMap ≫ cokernel.π base = 0 := by
  have h : point OnePoint.infty ≫ oddMap = point OnePoint.infty :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  unfold base FrMap
  rw [← Category.assoc, ← Functor.map_comp, h, cokernel.condition]

def branch : P ⟶ P := cokernel.desc base _ odd_inf

lemma shift_branch : shift ≫ branch = branch ≫ shift ≫ shift := by
  have h : step ≫ oddMap = oddMap ≫ step ≫ step := by
    apply ConcreteCategory.hom_ext
    intro t
    induction t using OnePoint.rec with
    | infty => rfl
    | coe n =>
      change OnePoint.some (2*(n+1)+1) = OnePoint.some (2*n+1 + 1 + 1)
      congr 1
  apply (cancel_epi (cokernel.π base)).mp
  simp only [shift, branch, FrMap, cokernel.π_desc_assoc, cokernel.π_desc, Category.assoc]
  rw [← Functor.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc]

lemma zero_branch : basisZero ≫ branch = basisZero ≫ shift := by
  have h : point (OnePoint.some 0) ≫ oddMap = point (OnePoint.some 0) ≫ step :=
    ConcreteCategory.hom_ext _ _ fun _ => rfl
  simp only [basisZero, shift, branch, FrMap, Category.assoc, cokernel.π_desc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h]

lemma branch_diff : difference ≫ branch =
    branch ≫ difference + (branch ≫ shift) ≫ difference := by
  rw [difference, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Category.comp_id, shift_branch, Category.assoc]
  abel

@[reassoc]
lemma projection_branch (T : LightProfinite.{0}) :
    sectionProjection T ≫ branch ▷ Fr T =
      FrMap (oddMap ▷ T) ≫ sectionProjection T := by
  unfold sectionProjection branch FrMap
  rw [Category.assoc, ← comp_whiskerRight, cokernel.π_desc, comp_whiskerRight,
    ← Category.assoc, δ_natural_left, Category.assoc]

@[reassoc]
lemma test_branch {A : LightCondAb} {T : LightProfinite.{0}} (a : Fr T ⟶ A) :
    test a ≫ branch ▷ A = FrMap (oddMap ▷ T) ≫ test a := by
  rw [test, Category.assoc, whisker_exchange, ← Category.assoc, projection_branch,
    Category.assoc]

@[reassoc]
lemma test_shift {A : LightCondAb} {T : LightProfinite.{0}} (a : Fr T ⟶ A) :
    test a ≫ shift ▷ A = FrMap (step ▷ T) ≫ test a := by
  rw [test, Category.assoc, whisker_exchange, ← Category.assoc, projection_shift,
    Category.assoc]

lemma rounded_children {T : LightProfinite.{0}} (a : Fr T ⟶ Q) :
    FrMap (oddMap ▷ T) ≫ rounded a ≫ quotientMap +
      FrMap (oddMap ▷ T) ≫ FrMap (step ▷ T) ≫ rounded a ≫ quotientMap =
    rounded a ≫ quotientMap := by
  rw [← Category.assoc, ← Category.assoc (FrMap (step ▷ T)), ← Category.assoc,
    ← Preadditive.add_comp, ← sub_eq_zero, ← Preadditive.sub_comp]
  apply bounded_zero _ 3
  intro j x
  rw [map_sub, map_add]
  change |prodCoeffs _ (FrMap (oddMap ▷ T) ≫ rounded a) j x +
    prodCoeffs _ (FrMap (oddMap ▷ T) ≫ FrMap (step ▷ T) ≫ rounded a) j x -
    prodCoeffs _ (rounded a) j x| ≤ _
  rw [prodCoeffs_natural_apply, prodCoeffs_natural_apply,
    prodCoeffs_natural_apply, rounded_eval, rounded_eval, rounded_eval]
  rcases x with ⟨s,t⟩
  induction s using OnePoint.rec with
  | infty => change |(0 : ℤ) + 0 - 0| ≤ 3; norm_num
  | coe n => exact Dyadic.children n (prodCoeffs T a j t)

theorem action_children :
    branch ▷ Big ≫ bigAction + (branch ≫ shift) ▷ Big ≫ bigAction = bigAction := by
  have := tensor_epi quotientMap
  apply (cancel_epi (P ◁ quotientMap)).mp
  rw [Preadditive.comp_add, whisker_exchange_assoc, whisker_exchange_assoc, big_def]
  apply test_ext
  intro T a
  rw [Preadditive.comp_add, comp_whiskerRight, Category.assoc (branch ▷ Q),
    ← Category.assoc (test a) (branch ▷ Q), test_branch, Category.assoc,
    ← Category.assoc (test a) (branch ▷ Q), test_branch, Category.assoc,
    ← Category.assoc (test a) (shift ▷ Q), test_shift, Category.assoc, Family.spec]
  exact rounded_children a

end CondensedAnalytic.LiquidTheory.Dirac
