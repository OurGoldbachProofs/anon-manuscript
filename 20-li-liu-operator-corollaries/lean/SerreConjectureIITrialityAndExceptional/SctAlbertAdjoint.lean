import SerreConjectureIITrialityAndExceptional.SctHermitianOff
import SerreConjectureIITrialityAndExceptional.SctHermitianDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Herm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


theorem adjoint (p q r : K) (h : p*q*r = 1) (X : H K V) :
    sharp S p q r (sharp S p q r X) = norm S p q r X • X := by
  obtain ⟨⟨a,b,c⟩,x,y,z⟩ := X
  have k : q*r*p = 1 := by rw [← h]; ring
  have l : r*p*q = 1 := by rw [← h]; ring
  simp only [sharp, norm, diagSharp S p q r a b c h, diagSharp S q r p b c a k,
    diagSharp S r p q c a b l, offSharp S p q r a b c h, offSharp S q r p b c a k,
    offSharp S r p q c a b l, rotate S q r p b c a y z x, rotate S p q r a b c x y z]
  rfl

end SerreConjectureIITrialityAndExceptional.Herm
