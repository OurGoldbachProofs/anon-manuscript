import CondensedAnalytic.LiquidTheory.Dyadic
import CondensedAnalytic.LiquidTheory.SmallAction

/-! Rounding maps on all integral sequences. At any fixed coordinate
compactness supplies a *coordinate-dependent* cut-off. The additivity
defect, in contrast, is uniformly bounded in both indices. -/
noncomputable section
open CategoryTheory Limits MonoidalCategory MonoidalClosed LiquidNullSequence
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CondensedAnalytic.LiquidTheory.Dirac
local notation "S" => LiquidNullSequence.Seq
local notation "Q" => LiquidNullSequence.ProdZ

variable {T U : LightProfinite.{0}}

def scaleAt : S → ℤ → ℤ
  | OnePoint.infty => fun _ => 0
  | OnePoint.some n => Dyadic.trunc n

def scaleLC (a : LocallyConstant T ℤ) : LocallyConstant (↥(S ⊗ T)) ℤ := by
  let g (n : ℕ) (x : T) := Dyadic.trunc n (a x)
  refine ⟨seqFun g 0, (IsLocallyConstant.iff_continuous _).mpr ?_⟩
  apply continuous_seqFun
  · exact fun n => (a.isLocallyConstant.comp (Dyadic.trunc n)).continuous
  · intro V hv
    let m := a.range_finite.toFinset.sup Int.natAbs
    refine ⟨2*m, fun n hn x => ?_⟩
    have he : (a x).natAbs ≤ m :=
      Finset.le_sup (f := Int.natAbs) (a.range_finite.mem_toFinset.mpr (Set.mem_range_self x))
    rw [show g n x = 0 from Dyadic.cutoff _ _ (by omega)]
    exact mem_of_mem_nhds hv

lemma scaleLC_apply (a : LocallyConstant T ℤ) (x : ↥(S ⊗ T)) :
    scaleLC a x = scaleAt x.1 (a x.2) := by
  rcases x with ⟨s,t⟩
  induction s using OnePoint.rec <;> rfl

def rounded (a : Fr T ⟶ Q) : Fr (S ⊗ T) ⟶ Q :=
  (prodCoeffs _).symm (fun j => scaleLC (prodCoeffs T a j))

lemma rounded_eval (a : Fr T ⟶ Q) (j : ℕ) (x : ↥(S ⊗ T)) :
    prodCoeffs _ (rounded a) j x = scaleAt x.1 (prodCoeffs T a j x.2) := by
  rw [rounded, AddEquiv.apply_symm_apply, scaleLC_apply]

lemma rounded_nat (p : U ⟶ T) (a : Fr T ⟶ Q) :
    rounded (FrMap p ≫ a) = FrMap (S ◁ p) ≫ rounded a := by
  apply coeff_ext
  intro j x
  rw [prodCoeffs_natural_apply, rounded_eval, rounded_eval, prodCoeffs_natural_apply]
  rfl

lemma rounded_null (a : Fr T ⟶ Q) :
    FrMap (slice T OnePoint.infty) ≫ rounded a = 0 := by
  apply coeff_ext
  intro j x
  rw [prodCoeffs_natural_apply, rounded_eval, slice_apply, map_zero]
  rfl

lemma rounded_head (a : Fr T ⟶ Q) :
    FrMap (slice T (OnePoint.some 0)) ≫ rounded a = a := by
  apply coeff_ext
  intro j x
  rw [prodCoeffs_natural_apply, rounded_eval, slice_apply]
  exact Dyadic.start _

lemma rounded_add (a b : Fr T ⟶ Q) :
    rounded (a+b) ≫ quotientMap = rounded a ≫ quotientMap + rounded b ≫ quotientMap := by
  rw [← Preadditive.add_comp, ← sub_eq_zero, ← Preadditive.sub_comp]
  apply bounded_zero _ 3
  intro j x
  rw [map_sub, map_add]
  change |prodCoeffs _ (rounded (a+b)) j x -
      (prodCoeffs _ (rounded a) j x + prodCoeffs _ (rounded b) j x)| ≤ _
  rw [rounded_eval, rounded_eval, rounded_eval, map_add]
  change |scaleAt x.1 (prodCoeffs T a j x.2 + prodCoeffs T b j x.2) - _| ≤ _
  rcases x with ⟨s,t⟩
  induction s using OnePoint.rec with
  | infty => change |(0 : ℤ) - (0 + 0)| ≤ 3; norm_num
  | coe n => exact Dyadic.add_defect n _ _

def roundedFamily : Family Q Big where
  act T :=
    { toFun := fun a => rounded a ≫ quotientMap
      map_add' := rounded_add
      map_zero' := by
        have h := rounded_add (T := T) 0 0
        rw [add_zero] at h
        exact (add_left_cancel (show rounded (0 : Fr T ⟶ Q) ≫ quotientMap + _ =
          rounded (0 : Fr T ⟶ Q) ≫ quotientMap + 0 from h.symm.trans (add_zero _).symm)) }
  null _ a := by
    change _ ≫ rounded a ≫ quotientMap = _
    rw [← Category.assoc, rounded_null, zero_comp]
  nat _ a := by
    change rounded (_ ≫ a) ≫ quotientMap = _ ≫ rounded a ≫ quotientMap
    rw [rounded_nat, Category.assoc]

lemma rounded_code : rounded code ≫ quotientMap = 0 := by
  apply bounded_zero _ 1
  intro j x
  rw [rounded_eval, cube_coeff]
  rcases x with ⟨s,t⟩
  induction s using OnePoint.rec with
  | infty => change |(0 : ℤ)| ≤ 1; norm_num
  | coe n => exact Dyadic.bit n _

lemma code_zero : P ◁ code ≫ roundedFamily.morphism = 0 := by
  apply (cancel_epi (sectionProjection Cube)).mp
  rw [comp_zero, ← Category.assoc]
  exact (roundedFamily.spec code).trans rounded_code

def bigAction : P ⊗ Big ⟶ Big := descendTensor _ _ code_zero

lemma big_def : P ◁ quotientMap ≫ bigAction = roundedFamily.morphism :=
  descendTensor_eq _ _ _

theorem big_head : head Big ≫ bigAction = 𝟙 Big := by
  apply (cancel_epi quotientMap).mp
  rw [head_natural_assoc, big_def, Category.comp_id]
  apply hom_ext_freeSections
  intro T a
  rw [← Category.assoc, head_test, Category.assoc, roundedFamily.spec]
  change _ ≫ rounded a ≫ quotientMap = _
  rw [← Category.assoc, rounded_head]

end CondensedAnalytic.LiquidTheory.Dirac
