import SerreConjectureIITrialityAndExceptional.SctHermitian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Herm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


theorem traceOff (p a : K) (x y z : V) :
    S.b (off S p a x y z) x = p * S.b x (S.mul y z) - 2*a*S.n x := by
  rw [off, sub_eq_add_neg, ← neg_smul, S.linear, S.scale, S.scale, S.diag, S.sym]
  ring

theorem euler (p q r : K) (h : p*q*r = 1) (X : H K V) :
    trace S p q r (sharp S p q r X) X = 3 * norm S p q r X := by
  obtain ⟨⟨a,b,c⟩,x,y,z⟩ := X
  simp only [trace, sharp, traceOff, norm, cubic]
  rw [← S.assoc y, ← S.assoc z, S.cyc z, S.cyc x, S.sym (S.mul y z)]
  linear_combination (3*S.b x (S.mul y z)) * h

end SerreConjectureIITrialityAndExceptional.Herm
