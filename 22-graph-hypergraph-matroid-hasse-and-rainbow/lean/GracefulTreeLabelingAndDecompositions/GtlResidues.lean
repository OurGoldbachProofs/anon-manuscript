import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem four_obstruction {m : ℕ} (bad : m % 4 = 1 ∨ m % 4 = 2) :
    ¬4 ∣ (m+1)*m := by
  generalize e : m/4 = a
  rcases bad with b|b
  · have c : m = 4*a+1 := by omega
    rw [c,show (4*a+1+1)*(4*a+1) = 4*(4*a*a+3*a)+2 by ring]
    omega
  · have c : m = 4*a+2 := by omega
    rw [c,show (4*a+2+1)*(4*a+2) = 4*(4*a*a+5*a+1)+2 by ring]
    omega

end GracefulTreeLabelingAndDecompositions
