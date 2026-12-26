import CondensedCrown.EndReduction
import CondensedCrown.EndSelectors
import CondensedCrown.EndFredholm

/-! Residual kernel and index of the backward shift. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


attribute [local instance] residual_prime
attribute [local instance 1500] Submodule.module
variable [Fact p.Prime]

abbrev backward (p : ℕ) [Fact p.Prime] : Linear p :=
  reductionMap p (leftShift (Fact.out : p.Prime).two_le)

lemma backward_eval (x : Vectors p) (i : ℕ) :
    backward p x i = x (i+1) := by
  obtain ⟨g,rfl⟩ := column_onto p x
  rw [backward,reduce_apply,column_eq,column_eq,leftShift,pick_cell]

lemma backward_surj (p : ℕ) [Fact p.Prime] : Function.Surjective (backward p) := by
  have hp := (Fact.out : p.Prime).two_le
  intro x
  refine ⟨reductionMap p (rightShift hp) x,?_⟩
  have e : backward p * reductionMap p (rightShift hp) = 1 := by
    rw [backward,← map_mul,leftShift,rightShift,pick_put,map_one]
  rw [← mul_apply_eq_comp,e,one_apply_eq_self]

def kernelCoordinate (p : ℕ) [Fact p.Prime] : LinearMap.ker (backward p) →ₗ[Residual p] Residual p :=
  (Finsupp.lapply 0).comp (LinearMap.ker (backward p)).subtype

lemma kernel_coordinate_bijective (p : ℕ) [Fact p.Prime] :
    Function.Bijective (kernelCoordinate p) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Finsupp.ext
    intro n
    cases n with
    | zero => exact h
    | succ i =>
      have hx : backward p x.val = 0 := x.property
      have hy : backward p y.val = 0 := y.property
      rw [← backward_eval,← backward_eval,hx,hy]
  intro a
  let v : Vectors p := Finsupp.single 0 a
  have h : backward p v = 0 := by
    apply Finsupp.ext
    intro i
    rw [backward_eval,Finsupp.zero_apply]
    exact Finsupp.single_eq_of_ne (by omega)
  refine ⟨⟨v,h⟩,?_⟩
  exact Finsupp.single_eq_same

lemma backward_index (p : ℕ) [Fact p.Prime] : LinearMap.index (backward p) = 1 := by
  let e := LinearEquiv.ofBijective (kernelCoordinate p) (kernel_coordinate_bijective p)
  rw [LinearMap.index_of_surjective (backward_surj p),e.finrank_eq,Module.finrank_self,
    Nat.cast_one]

end CondensedCrown.Corona
