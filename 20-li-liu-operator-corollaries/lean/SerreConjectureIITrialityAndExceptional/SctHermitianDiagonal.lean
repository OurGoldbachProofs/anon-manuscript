import SerreConjectureIITrialityAndExceptional.SctHermitian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Herm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


theorem normOff (p a : K) (x y z : V) :
    S.n (off S p a x y z) =
      p ^ 2 * (S.n y * S.n z) + a ^ 2 * S.n x - p * a * S.b x (S.mul y z) := by
  rw [off, sub_eq_add_neg, ← neg_smul, S.polar, S.quad, S.quad, S.comp,
    S.scale, S.sym, S.scale]
  ring

theorem diagSharp (p q r a b c : K) (h : p*q*r = 1) (x y z : V) :
    (c*a - r*p*S.n y)*(a*b - p*q*S.n z) - q*r*S.n (off S p a x y z) =
      cubic S p q r a b c x y z * a := by
  rw [normOff, cubic]
  linear_combination (a * S.b x (S.mul y z)) * h

end SerreConjectureIITrialityAndExceptional.Herm
