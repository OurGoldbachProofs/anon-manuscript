import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SiftingTrapezoid

/-- The three distribution constraints with independent slack. -/
theorem reserve {s D e : ℝ} (h₁ : 2 * D ≤ 4999/5000 + s)
    (h₂ : D ≤ 59787/100000) (h₃ : D + 2*s ≤ 99297/100000)
    (he : 0 ≤ e) :
    D - e + 12/1000000 < 5979/10000 ∧
    2 * (D - e) - s + 24/1000000 < 99983/100000 ∧
    D - e + 2 * (s + e/10) + 12/1000000 < 993/1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Any improving squarefree slot here leaves room for the first prime. -/
theorem two_bins {t s D : ℝ} (ht : t < 19594/100000)
    (hl : s ≤ 2*t) (hD : 4999/5000 + t < 2*D)
    (hG : D + 2*s ≤ 99297/100000) :
    s < 2192/10000 ∧ 335/1000 < D-s ∧ 2*t < D-s := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The fourth slot may be joined to either middle prime. -/
theorem second_bin {z q p y T : ℝ}
    (hy : y = T + 1 + 2*z + p) (hp : 0 ≤ p) (hq : q ≤ z) :
    T + (1-z+q) + 2*z ≤ y ∧
    (3*z + p ≥ 1 + q → T + (z+q) + 2*(1-z) ≤ y) := by
  constructor
  · linarith
  · intro h
    linarith

/-- A horizontal slice between the old level and the new level. -/
theorem slice {w s T y : ℝ}
    (h₁ : 2*y-s ≤ 4999/5000*w) (h₂ : y ≤ 59787/100000*w)
    (h₃ : y+2*s ≤ 99297/100000*w)
    (h₄ : 4999/5000*w < 2*y-T) (h₅ : 99297/100000*w < y+2) :
    T < 19594/100000*w ∧
    max ((4999/5000*w + T)/2)
      (min ((4999/5000*w+1)/2) (min (59787/100000*w) (99297/100000*w-2))) < y ∧
    y ≤ min ((4999/5000*w+s)/2) (min (59787/100000*w) (99297/100000*w-2*s)) := by
  refine ⟨by linarith, max_lt (by linarith) ?_, le_min (by linarith) (le_min h₂ (by linarith))⟩
  exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (by linarith))

/-- Discarding the left part of a horizontal interval preserves its certified length. -/
theorem trim {l u h p v : ℝ} (h₁ : v ≤ u-l) (h₂ : v ≤ p)
    (h₃ : p ≤ u-h) : v ≤ u - max l h := by
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply max_le <;> linarith

end SiftingTrapezoid

#print axioms SiftingTrapezoid.reserve
#print axioms SiftingTrapezoid.two_bins
#print axioms SiftingTrapezoid.second_bin
#print axioms SiftingTrapezoid.slice
#print axioms SiftingTrapezoid.trim
