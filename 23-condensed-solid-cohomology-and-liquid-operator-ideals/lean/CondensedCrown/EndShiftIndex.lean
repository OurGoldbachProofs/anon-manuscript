import CondensedCrown.EndIndex
import CondensedCrown.EndShiftKernel

/-! The forward shift has index minus one, so the index maps onto the integers. -/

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
variable [Fact p.Prime]

theorem inverse_shift_index (hp : 2 ≤ p) : index (shift_unit hp)⁻¹ = 1 :=
  (index_lift _ (leftShift hp) rfl).trans (backward_index p)

theorem shift_index (hp : 2 ≤ p) : index (shift_unit hp) = -1 := by
  have h := index_mul (shift_unit hp) (shift_unit hp)⁻¹
  rw [mul_inv_cancel,index_one,inverse_shift_index] at h
  omega

theorem index_onto (p : ℕ) [Fact p.Prime] : Function.Surjective (indexHom p) := by
  intro z
  have hp := (Fact.out : p.Prime).two_le
  refine ⟨((shift_unit hp)⁻¹) ^ z.toAdd,?_⟩
  have e : indexHom p (shift_unit hp)⁻¹ = Multiplicative.ofAdd 1 :=
    congrArg Multiplicative.ofAdd (inverse_shift_index hp)
  rw [map_zpow,e,← ofAdd_zsmul,zsmul_eq_mul,mul_one]
  rfl

end CondensedCrown.Corona
