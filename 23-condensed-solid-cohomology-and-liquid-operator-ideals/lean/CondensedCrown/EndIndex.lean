import CondensedCrown.EndReduction
import CondensedCrown.EndFredholm

/-! Integer-valued index of units, calculated on the residual vector space. -/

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

lemma reduce_sub (f g : matrices p) :
    reductionMap p (f-g) = reductionMap p f - reductionMap p g := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := column_onto p x
  rw [reduce_apply,LinearMap.sub_apply,reduce_apply,reduce_apply,sub_mul,map_sub]

lemma defect_finite (f g : matrices p) (h : operate p f * operate p g = 1) :
    FiniteDimensional (Residual p) (LinearMap.range (1 - reductionMap p f * reductionMap p g)) := by
  have hz : operate p (1 - f*g) = 0 := by
    rw [RingHom.map_sub,map_mul,h,map_one,sub_self]
  have ht := compact_finite _ hz
  rw [reduce_sub 1 (f*g),map_mul (reductionMap p) f g,map_one (reductionMap p)] at ht
  exact ht

lemma unit_lift (x : (Algebra p)ˣ) (f : matrices p) (hf : operate p f = x.val) :
    regular (reductionMap p f) := by
  obtain ⟨g,hg⟩ := operate_surjective (Fact.out : p.Prime).two_le x.inv
  apply defects _ (reductionMap p g)
  · exact defect_finite g f (by rw [hg,hf,x.inv_val])
  exact defect_finite f g (by rw [hf,hg,x.val_inv])

def chooseLift (x : (Algebra p)ˣ) : matrices p :=
  (operate_surjective (Fact.out : p.Prime).two_le x.val).choose

lemma chooseLift_spec (x : (Algebra p)ˣ) : operate p (chooseLift x) = x.val :=
  (operate_surjective (Fact.out : p.Prime).two_le x.val).choose_spec

def index (x : (Algebra p)ˣ) : ℤ :=
  LinearMap.index (reductionMap p (chooseLift x))

theorem index_lift (x : (Algebra p)ˣ) (f : matrices p) (h : operate p f = x.val) :
    index x = LinearMap.index (reductionMap p f) := by
  have hz : operate p (chooseLift x - f) = 0 := by
    rw [RingHom.map_sub,chooseLift_spec,h,sub_self]
  have hc := compact_finite _ hz
  rw [reduce_sub (chooseLift x) f] at hc
  exact index_independent (unit_lift x _ (chooseLift_spec x)) (unit_lift x f h) hc

theorem index_mul (x y : (Algebra p)ˣ) : index (x*y) = index x + index y := by
  have he : operate p (chooseLift x * chooseLift y) = (x*y).val := by
    rw [map_mul,chooseLift_spec,chooseLift_spec]
    rfl
  rw [index_lift (x*y) _ he,map_mul]
  exact index_product (unit_lift x _ (chooseLift_spec x)) (unit_lift y _ (chooseLift_spec y))

theorem index_one (p : ℕ) [Fact p.Prime] : index (1 : (Algebra p)ˣ) = 0 := by
  have h := index_mul (1 : (Algebra p)ˣ) 1
  rw [one_mul] at h
  omega

def indexHom (p : ℕ) [Fact p.Prime] : (Algebra p)ˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (index x)
  map_one' := congrArg Multiplicative.ofAdd (index_one p)
  map_mul' x y := congrArg Multiplicative.ofAdd (index_mul x y)

end CondensedCrown.Corona
