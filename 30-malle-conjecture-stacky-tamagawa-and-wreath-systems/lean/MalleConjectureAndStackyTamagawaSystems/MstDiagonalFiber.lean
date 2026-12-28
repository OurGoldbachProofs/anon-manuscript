import MalleConjectureAndStackyTamagawaSystems.MstPowerOrbits
import MalleConjectureAndStackyTamagawaSystems.MstLabelTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]

/-- Each diagonal orbit meets a chosen block. -/
theorem diagonalOrbitNumber (y : Y) (ht : ∀ z : Y, ∃ g : Γ, g • y = z) :
    orbitNumber (MulAction.orbitRel Γ (Y × X)) =
      orbitNumber (powerRelation (X := X) (MulAction.stabilizer Γ y)) := by
  choose t ht' using ht
  let f : Y × X → X := fun a => (t a.1)⁻¹ • a.2
  apply relabelOrbits _ _ f
  · exact fun x => ⟨(y, t y • x), inv_smul_smul (t y) x⟩
  rintro ⟨a,x⟩ ⟨b,z⟩
  rw [inPowerOrbit]
  change (∃ g : Γ, (g • b, g • z) = (a,x)) ↔
    ∃ g : Γ, g • y = y ∧ g • ((t b)⁻¹ • z) = (t a)⁻¹ • x
  constructor
  · rintro ⟨g,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨(t (g • b))⁻¹ * g * t b, ?_, ?_⟩
    · rw [mul_smul, ht', mul_smul, inv_smul_eq_iff, ht']
    · rw [mul_smul, smul_inv_smul, mul_smul]
  · rintro ⟨g,h,e⟩
    refine ⟨t a * g * (t b)⁻¹, Prod.ext ?_ ?_⟩
    · change (t a * g * (t b)⁻¹) • b = a
      rw [mul_smul, inv_smul_eq_iff.mpr (ht' b).symm, mul_smul, h, ht']
    · change (t a * g * (t b)⁻¹) • z = x
      rw [mul_smul, mul_smul, e, smul_inv_smul]

end MalleConjectureAndStackyTamagawaSystems
