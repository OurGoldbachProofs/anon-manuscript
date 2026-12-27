import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

local notation "Mat" => Matrix (Fin 2) (Fin 2)
variable {R : Type*} [CommRing R]

theorem nilpotentDecomposition (a b c : R) :
    ∃ X Y Z : Mat R, X + Y + Z = !![a,b;c,-a] ∧ X^2 = 0 ∧ Y^2 = 0 ∧ Z^2 = 0 ∧
        (X+1).det = 1 ∧ (Y+1).det = 1 ∧ (Z+1).det = 1 := by
  refine ⟨!![a,a;-a,-a], !![0,b-a;0,0], !![0,0;c+a,0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  all_goals simp [sq, Matrix.det_fin_two]
  all_goals first | (ext i j; fin_cases i <;> fin_cases j <;> simp) | ring

end SerreUniformitySiegelAndNonSplitCartan.Adelic
