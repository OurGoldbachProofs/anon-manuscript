import TwistCompatibility.Genus2.PadicGeneral.Witness

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral
open Local.Orbit
local notation "𝕂" => GaloisField 2 2

/-- Common backgrounds with both binary endpoints singular. The two
pencils each have extension-field successes missed by the other. -/
theorem neither_dominates {ω : 𝕂} (hw : ω^2 = 1 + ω) :
    let X := J * (1 + change 2)
    let Y := J * (1 + change 3)
    ∀ i ∈ [39,22], singularEnds X (form i) = true ∧ singularEnds Y (form i) = true ∧
      escape ω X (form i) = decide (i = 39) ∧ escape ω Y (form i) = decide (i = 22) := by
  have hx : Fits (13,14,7,11) (form 108) := by decide +kernel
  have hy : Fits (2,1,8,4) (form 915) := by decide +kernel
  dsimp only
  rw [checked_form,checked_form]
  change ∀ i ∈ [39,22], singularEnds (form 108) (form i) = true ∧
    singularEnds (form 915) (form i) = true ∧ escape ω (form 108) (form i) = decide (i = 39) ∧
    escape ω (form 915) (form i) = decide (i = 22)
  intro i hi
  have hb : i < 1024 := by simp at hi; omega
  rw [singular_spec hx hb,singular_spec hy hb,escape_spec hw hx hb,escape_spec hw hy hb]
  simp at hi
  rcases hi with rfl|rfl <;> decide +kernel

end TwistCompatibility.Genus2.PadicGeneral
