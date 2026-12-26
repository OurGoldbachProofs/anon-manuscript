import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.GridSections

/-- The expressions are scaled by 4! for radius four and 3! for radius three.
The shift is n = k+r+1. -/
def targetFour (a k : ℕ) : ℕ :=
  24 + 24*(k+5)*a + 12*(k+5)*(k+4)*a^2 +
    4*(k+5)*(k+4)*(k+3)*a^3 + (k+5)*(k+4)*(k+3)*(k+2)*a^4

def top (k : ℕ) := (k+6)*(k+5)*(k+4)*(k+3)
def middle (k : ℕ) := 4*(k+5)*(k+4)*(k+3)
def lower (k : ℕ) := 12*(k+4)*(k+3)

theorem one_new_column (k : ℕ) :
    targetFour 3 k + 16*24*(k+2) =
    16*(top k + 3*middle k) +
      (2232 + 4482*k + 2947*k^2 + 762*k^3 + 65*k^4) := by
  unfold targetFour top middle
  ring

theorem two_new_columns (k : ℕ) :
    targetFour 2 k + 9*24*((k+2)*(k+3)+(k+2)) =
    9*(top k + middle k + lower k) +
      (96 + 218*k + 173*k^2 + 58*k^3 + 7*k^4) := by
  unfold targetFour top middle lower
  ring

theorem ternary_three (k : ℕ) :
    6 + 12*(k+4) + 12*(k+4)*(k+3) + 8*(k+4)*(k+3)*(k+2) +
      3*6*(k+2) =
    3*((k+5)*(k+4)*(k+3) + 6*(k+4)*(k+3)) +
      (30 + 55*k + 30*k^2 + 5*k^3) := by ring

theorem all_large (k : ℕ) :
    64*top (k+5) ≤ targetFour 3 (k+5) + 64*24*(k+7) := by
  have he : targetFour 3 (k+5) + 64*24*(k+7) =
      64*top (k+5) + (336 + 8882*k + 3439*k^2 + 430*k^3 + 17*k^4) := by
    unfold targetFour top
    ring
  rw [he]
  exact Nat.le_add_right _ _

theorem codimension (n r s : ℕ) (hr : r < n)
    (source cost : ℕ) (hd : source+2 ≤ s)
    (hc : s ≤ cost+r) :
    source + (n-r+1) < n+cost := by omega

theorem proper_splits (outside extra saving : ℕ)
    (ho : 0 < outside)
    (ht : (extra = 139 ∧ saving = 133) ∨ (extra = 233 ∧ saving = 259) ∨
      (extra = 285 ∧ saving = 444) ∨ (extra = 230 ∧ saving = 699)) :
    extra ≤ 3*outside*saving := by
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

end TensorRigidity.GridSections
