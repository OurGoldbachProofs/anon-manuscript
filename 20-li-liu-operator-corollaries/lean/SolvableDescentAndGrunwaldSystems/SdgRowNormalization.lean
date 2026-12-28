import SolvableDescentAndGrunwaldSystems.SdgTranslation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Clearing an all-two line adds a function of the two fixed indices. -/
def clearLine (f : Fin 7 → ZMod 3) : ZMod 3 :=
  if ∀ k, f k = 2 then 2 else 0

theorem clear_keeps_nonzero (f : Fin 7 → ZMod 3) (h : ∀ k, f k ≠ 0) (k : Fin 7) :
    f k + clearLine f ≠ 0 := by
  unfold clearLine
  split
  · next he => rw [he k]; decide
  · rw [add_zero]; exact h k

theorem clear_no_full (f : Fin 7 → ZMod 3) :
    ¬ ∀ k, f k + clearLine f = 2 := by
  by_cases h : ∀ k, f k = 2
  · intro t
    have hh := t 0
    rw [clearLine,ite_eq_left h,h 0] at hh
    exact (by decide : (2:ZMod 3)+2 ≠ 2) hh
  · simp only [clearLine,ite_eq_right h,add_zero]
    exact h

theorem clear_only_removes (f : Fin 7 → ZMod 3) (k : Fin 7) (h : f k + clearLine f = 2) :
    f k = 2 := by
  unfold clearLine at h
  split at h
  · next he => exact he k
  · exact (add_zero _).symm.trans h

end SolvableDescentAndGrunwaldSystems
