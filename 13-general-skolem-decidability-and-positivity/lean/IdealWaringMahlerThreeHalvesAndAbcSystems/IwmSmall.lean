module
public import Mathlib.NumberTheory.SumFourSquares

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmEuler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem target_first_five :
    [target 1, target 2, target 3, target 4, target 5] = [1,4,9,19,37] := by decide

theorem first_power : IdealWaring 1 := by
  apply (ideal_iff_cover (by decide)).mpr
  intro n
  exact ⟨[n], by simp [target, quo], by simp⟩

theorem second_power : IdealWaring 2 := by
  apply (ideal_iff_cover (by decide)).mpr
  intro n
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
  exact ⟨[a,b,c,d], by simp [target, quo], by simpa [add_assoc] using h⟩

end Iwm
