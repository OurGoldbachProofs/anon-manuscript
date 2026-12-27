import SerreConjectureIITrialityAndExceptional.SctComposition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreConjectureIITrialityAndExceptional.SymCompAlgebra

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : SymCompAlgebra K V)


theorem sym (x y : V) : S.b x y = S.b y x := by
  have h := S.polar x y
  rw [add_comm x y, S.polar] at h
  linear_combination -h

theorem diag (x : V) : S.b x x = 2 * S.n x := by
  have h := S.polar x x
  rw [← two_smul K x, S.quad] at h
  linear_combination -h

theorem cyc (x y z : V) : S.b (S.mul x y) z = S.b (S.mul y z) x := by
  rw [S.assoc, S.sym]

theorem polarLeft (x y z : V) :
    S.mul (S.mul x y) z + S.mul (S.mul z y) x = S.b x z • y := by
  have h := S.left (x + z) y
  rw [S.addL, S.addR, S.addL, S.addL, S.left, S.left, S.polar, add_smul, add_smul] at h
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr h using 1
  abel

theorem mixed (x y z : V) :
    S.mul (S.mul z x) (S.mul x y) = S.b x (S.mul y z) • x - S.n x • S.mul y z := by
  have h := S.polarLeft z x (S.mul x y)
  rw [S.left, S.smulL, S.sym z, S.assoc] at h
  exact eq_sub_of_add_eq h

end SerreConjectureIITrialityAndExceptional.SymCompAlgebra
