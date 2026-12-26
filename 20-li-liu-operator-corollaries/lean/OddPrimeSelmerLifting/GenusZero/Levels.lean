import OddPrimeSelmerLifting.GenusZero.Characters
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

/-- The prime-level genus formula multiplied by 12 for levels above 3.
The two correction counts are the elliptic orbits of orders 2 and 3. -/
def GenusFormula (p g : ℕ) : Prop :=
  12*g + 3*(if p%4 = 1 then 2 else 0) + 4*(if p%3 = 1 then 2 else 0) = p+1

theorem levels {p g : ℕ} (pr : p.Prime)
    (small : p ≤ 3 → g = 0) (formula : 3 < p → GenusFormula p g) :
    g = 0 ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
  by_cases e : p ≤ 3
  · have := pr.two_le
    have := small e
    omega
  have eq := formula (by omega)
  unfold GenusFormula at eq
  constructor
  · intro z
    have bound : p ≤ 13 := by split_ifs at eq <;> omega
    have lo : 4 ≤ p := by omega
    interval_cases p <;> first | omega | exact absurd pr (by decide) | (norm_num at eq; omega)
  · rintro (rfl|rfl|rfl|rfl|rfl) <;> norm_num at eq <;> omega

/-- Prime-order consequence of the rational torsion classification. -/
def Mazur (hasPoint : ℕ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → hasPoint p → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

theorem thirteen_no_generator {G U : Type} [Group G] [CommGroup U]
    (χ : G →* U) (hasPoint : (G →* U) → ℕ → Prop)
    (torsion : ∀ ε : G →* U, ε*ε = 1 → Mazur (hasPoint ε))
    (descent : ∀ ε : G →* U, ε*ε = 1 → twist χ ε = 1 → hasPoint ε 13) :
    χ*χ ≠ 1 ∧ ∀ ε : G →* U, ε*ε = 1 → twist χ ε ≠ 1 := by
  have h : ∀ ε : G →* U, ε*ε = 1 → twist χ ε ≠ 1 := by
    intro ε q z
    have := torsion ε q 13 (by decide) (descent ε q z)
    omega
  exact ⟨fun e => h χ e e,h⟩

end OddPrimeSelmerLifting.GenusZero
