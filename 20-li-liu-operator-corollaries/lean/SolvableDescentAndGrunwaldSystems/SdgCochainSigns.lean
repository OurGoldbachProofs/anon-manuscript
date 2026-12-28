import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! A signed block of the cubic cochain complex over any additive coefficient group.
Output positions are 123, 213, 231, 321, 312, 132. Input positions are the
three terms with a paired first argument, then the three with a paired second. -/
variable {A : Type*} [AddCommGroup A]

def cubicBoundary (v : Fin 6 → A) : Fin 6 → A :=
  ![v 3-v 2, v 4-v 2, v 4-v 0, v 5-v 0, v 5-v 1, v 3-v 1]

def signedTotal (w : Fin 6 → A) := w 0 - w 1 + w 2 - w 3 + w 4 - w 5

theorem cubic_kernel (v : Fin 6 → A) :
    cubicBoundary v = 0 ↔ ∃ a, v = fun _ => a := by
  constructor
  · intro h
    have g := fun i => congrFun h i
    have h0 : v 3 = v 2 := sub_eq_zero.mp (g 0)
    have h1 : v 4 = v 2 := sub_eq_zero.mp (g 1)
    have h2 : v 4 = v 0 := sub_eq_zero.mp (g 2)
    have h3 : v 5 = v 0 := sub_eq_zero.mp (g 3)
    have h4 : v 5 = v 1 := sub_eq_zero.mp (g 4)
    refine ⟨v 0,?_⟩
    funext i
    fin_cases i <;> simp [← h4,h3,← h1,h0,h2]
  · rintro ⟨a,rfl⟩
    funext i
    fin_cases i <;> simp [cubicBoundary]

theorem cubic_image (w : Fin 6 → A) :
    (∃ v, cubicBoundary v = w) ↔ signedTotal w = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    simp [signedTotal,cubicBoundary]
  · intro h
    have e : w 0 - w 1 + w 2 - w 3 + w 4 = w 5 := sub_eq_zero.mp h
    refine ⟨![w 1-w 2, w 1-w 2+w 3-w 4, 0, w 0, w 1, w 1-w 2+w 3],?_⟩
    funext i
    fin_cases i <;> simp [cubicBoundary]
    rw [← e]
    abel

theorem unsigned_failure : (1 : ZMod 3) + 1 ≠ 0 := by decide

end SolvableDescentAndGrunwaldSystems
