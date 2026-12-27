import SerreConjectureIITrialityAndExceptional.SctCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Tits

variable {K : Type} [Field K]
variable {A : Type} [Ring A] [Algebra K A]
variable (C : Cubic K A)


theorem regular (X : J A) (h : ∀ Y, trace C X Y = 0) : X = 0 := by
  obtain ⟨a,b,c⟩ := X
  have ha : a = 0 := C.reg a (fun y => by simpa [trace] using h (y,0,0))
  have hb : b = 0 := C.reg b (fun y => by simpa [trace] using h (0,0,y))
  have hc : c = 0 := C.reg c (fun y => by simpa [trace] using h (0,y,0))
  rw [ha,hb,hc]
  rfl

theorem euler (t : K) (X : J A) : trace C (sharp C t X) X = 3 * norm C t X := by
  obtain ⟨a,b,c⟩ := X
  simp only [trace, sharp, norm, sub_mul, smul_mul_assoc, C.mulL, map_sub, map_smul,
    C.degree, smul_eq_mul]
  rw [C.central (b*c), mul_assoc c a b, C.central c, ← mul_assoc a b c]
  ring

end SerreConjectureIITrialityAndExceptional.Tits
