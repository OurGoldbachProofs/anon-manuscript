import MalleConjectureAndStackyTamagawaSystems.MstCyclotomicImage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {Γ U X Y : Type*} [Group Γ] [Group U] [MulAction U X] [MulAction Γ Y]

theorem stabilizerInRange (χ : Γ →* U) (y : Y) :
    (MulAction.stabilizer Γ y).map χ ≤ χ.range := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,rfl⟩

theorem wreathJumpIff [Finite X] (χ : Γ →* U) (y : Y)
    (ht : ∀ z : Y, ∃ g : Γ, g • y = z) :
    letI := MulAction.compHom X χ
    orbitNumber (powerRelation (X := X) χ.range) <
      orbitNumber (MulAction.orbitRel Γ (Y × X)) ↔
      ∃ x : X, ∃ u ∈ χ.range, ∀ v ∈ (MulAction.stabilizer Γ y).map χ, v • x ≠ u • x := by
  let _ := MulAction.compHom X χ
  rw [fiberViaStabilizer χ y ht, powerJumpIff (stabilizerInRange χ y)]

end MalleConjectureAndStackyTamagawaSystems
