import MalleConjectureAndStackyTamagawaSystems.MstFiberCriterion
import MalleConjectureAndStackyTamagawaSystems.MstScalarIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {Γ U Y : Type*} [Group Γ] [CommGroup U] [MulAction Γ Y]

theorem cyclicFiberCount (χ : Γ →* U) (y : Y) (ht : ∀ z : Y, ∃ g : Γ, g • y = z) :
    letI := MulAction.compHom U χ
    orbitNumber (MulAction.orbitRel Γ (Y × U)) =
      ((MulAction.stabilizer Γ y).map χ).relIndex χ.range *
        orbitNumber (powerRelation (X := U) χ.range) := by
  let _ := MulAction.compHom U χ
  rw [fiberViaStabilizer χ y ht, scalarOrbitIndex, scalarOrbitIndex,
    Subgroup.relIndex_mul_index (stabilizerInRange χ y)]

theorem cyclicFiberJump [Finite U] (χ : Γ →* U) (y : Y) (ht : ∀ z : Y, ∃ g : Γ, g • y = z) :
    letI := MulAction.compHom U χ
    orbitNumber (powerRelation (X := U) χ.range) <
      orbitNumber (MulAction.orbitRel Γ (Y × U)) ↔
        (MulAction.stabilizer Γ y).map χ < χ.range := by
  let _ := MulAction.compHom U χ
  rw [fiberViaStabilizer χ y ht, scalarJumpIff (stabilizerInRange χ y)]

end MalleConjectureAndStackyTamagawaSystems
