import MalleConjectureAndStackyTamagawaSystems.MstDiagonalFiber

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {Γ U X Y : Type*} [Group Γ] [Group U] [MulAction U X] [MulAction Γ Y]

theorem imageOrbit (χ : Γ →* U) (V : Subgroup Γ) :
    letI := MulAction.compHom X χ
    powerRelation (X := X) V = powerRelation (X := X) (V.map χ) := by
  let _ := MulAction.compHom X χ
  ext x y
  rw [inPowerOrbit, inPowerOrbit]
  constructor
  · rintro ⟨g,h,e⟩
    exact ⟨χ g, ⟨g,h,rfl⟩, e⟩
  · rintro ⟨u,⟨g,h,rfl⟩,e⟩
    exact ⟨g,h,e⟩

theorem fiberViaStabilizer (χ : Γ →* U) (y : Y) (ht : ∀ z : Y, ∃ g : Γ, g • y = z) :
    letI := MulAction.compHom X χ
    orbitNumber (MulAction.orbitRel Γ (Y × X)) =
      orbitNumber (powerRelation (X := X) ((MulAction.stabilizer Γ y).map χ)) := by
  let _ := MulAction.compHom X χ
  rw [diagonalOrbitNumber y ht, imageOrbit χ]

end MalleConjectureAndStackyTamagawaSystems
