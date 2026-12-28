import MalleConjectureAndStackyTamagawaSystems.MstPowerOrbits
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {U : Type*} [CommGroup U]

theorem scalarOrbitIndex (V : Subgroup U) :
    orbitNumber (powerRelation (X := U) V) = V.index := by
  have hr : powerRelation (X := U) V = QuotientGroup.leftRel V := by
    ext x y
    rw [inPowerOrbit, QuotientGroup.leftRel_apply]
    constructor
    · rintro ⟨u,hu,rfl⟩
      change (u * y)⁻¹ * y ∈ V
      rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
      exact V.inv_mem hu
    · intro h
      refine ⟨(x⁻¹ * y)⁻¹, V.inv_mem h, ?_⟩
      change (x⁻¹ * y)⁻¹ * y = x
      rw [mul_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [orbitNumber, hr, Subgroup.index_eq_card]
  rfl

theorem scalarOrbitMass (V : Subgroup U) :
    orbitNumber (powerRelation (X := U) V) * Nat.card V = Nat.card U := by
  rw [scalarOrbitIndex, Subgroup.index_mul_card]

theorem scalarJumpIff [Finite U] {V U' : Subgroup U} (h : V ≤ U') :
    orbitNumber (powerRelation (X := U) U') < orbitNumber (powerRelation (X := U) V)
      ↔ V < U' := by
  rw [powerJumpIff h, lt_iff_le_not_ge, and_iff_right h]
  constructor
  · rintro ⟨y,u,hu,hv⟩ he
    exact hv u (he hu) rfl
  · intro he
    obtain ⟨u,hu,hv⟩ := Set.not_subset.mp he
    exact ⟨1,u,hu,fun v h' e => hv ((mul_right_cancel e : v = u) ▸ h')⟩

end MalleConjectureAndStackyTamagawaSystems
