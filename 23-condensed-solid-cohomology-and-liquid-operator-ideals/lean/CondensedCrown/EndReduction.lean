import CondensedCrown.EndColumn
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Reduction on the first column induces an honest representation of the lift ring. -/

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


variable [Fact p.Prime]

def represent (x : Vectors p) : matrices p := ((column_onto p) x).choose

lemma column_repr (x : Vectors p) : column p (represent x) = x :=
  ((column_onto p) x).choose_spec

abbrev Linear (p : ℕ) := Module.End (Residual p) (Vectors p)

def reductionAdd (f : matrices p) : Vectors p →+ Vectors p :=
  AddMonoidHom.mk' (fun x => column p (f * represent x)) (by
    intro x y
    have e : column p (represent (x+y)) = column p (represent x + represent y) := by
      rw [map_add,column_repr,column_repr,column_repr]
    rw [column_congr f e,mul_add,map_add])

def reductionLinear (f : matrices p) : Linear p :=
  (reductionAdd f).toZModLinearMap _

lemma reduction_column (f g : matrices p) :
    reductionLinear f (column p g) = column p (f*g) :=
  column_congr f (column_repr _)

def reductionMap (p : ℕ) [Fact p.Prime] : matrices p →+* Linear p where
  toFun := reductionLinear
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨g,rfl⟩ := column_onto p x
    rw [reduction_column,one_mul,one_apply_eq_self]
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := column_onto p x
    rw [reduction_column,mul_apply_eq_comp,reduction_column,reduction_column,mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨g,rfl⟩ := column_onto p x
    rw [reduction_column,zero_mul,map_zero,LinearMap.zero_apply]
  map_add' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := column_onto p x
    rw [reduction_column,LinearMap.add_apply,reduction_column,reduction_column,add_mul,map_add]

lemma reduce_apply (f g : matrices p) :
    reductionMap p f (column p g) = column p (f*g) := reduction_column f g

lemma finite_subspace {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {U W : Submodule K V} (h : U ≤ W) (hf : FiniteDimensional K W) : FiniteDimensional K U :=
  FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

attribute [local instance] residual_prime

attribute [local instance 1500] Submodule.module
theorem compact_finite (f : matrices p) (h : operate p f = 0) :
    FiniteDimensional (Residual p) (LinearMap.range (reductionMap p f)) := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨N,hN⟩ := (ideal_criterion hp f).mp h 1
  let S := Set.Iio N
  let W := Finsupp.supported (Residual p) (Residual p) S
  let : Finite S := (Set.finite_Iio N).to_subtype
  have hw : FiniteDimensional (Residual p) W := by
    let e : W ≃ₗ[Residual p] (S →₀ Residual p) := Finsupp.supportedEquivFinsupp S
    exact FiniteDimensional.of_injective e.toLinearMap e.injective
  have hs : LinearMap.range (reductionMap p f) ≤ W := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,rfl⟩ := column_onto p x
    rw [reduce_apply]
    apply (Finsupp.mem_supported' _ _).mpr
    intro i hi
    have hi' : N ≤ i := le_of_not_gt hi
    rw [column_eq,digit_def]
    have he : (cell (raw (f*g)) i 0).asHom ≫ reduction (fixedBase p) 1 = 0 := by
      change (single _ 0 ≫ (raw g ≫ raw f) ≫ coord _ i) ≫ _ = _
      simp only [Category.assoc,row_zero hp i 1 (hN i hi'),comp_zero]
    rw [he,map_zero]
  exact finite_subspace hs hw

end CondensedCrown.Corona
