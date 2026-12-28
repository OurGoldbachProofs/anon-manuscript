module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseCore
public import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

theorem fixedFour {y z : ℕ} (t : Triple 4 11 4 y z) (l : y ≤ z) :
    (y = 9 ∧ z = 396) ∨ (y = 11 ∧ z = 44) ∨ (y = 12 ∧ z = 33) := by
  obtain ⟨_,hy,hz,e⟩ := t
  have g : 5*y*z = 44*(y+z) := by nlinarith only [e]
  have lo : 9 ≤ y := by
    by_contra! a
    nlinarith only [g,hy,Nat.mul_le_mul_right z (show 5*y ≤ 44 by omega)]
  have hi : y ≤ 17 := by
    by_contra! a
    nlinarith only [g,l,hz,Nat.mul_le_mul_right z (show 90 ≤ 5*y by omega)]
  clear e
  interval_cases y <;> omega

theorem excludedSum :
    Sol 4 11 ∧ ¬∃ y z, Triple 4 11 4 y z ∧ 10 ∣ y+z := by
  refine ⟨⟨4,9,396,by unfold Triple; decide⟩,?_⟩
  rintro ⟨y,z,h,g⟩
  rcases le_total y z with t|t
  · have := fixedFour h t
    omega
  have := fixedFour h.swap t
  omega

end Ese
