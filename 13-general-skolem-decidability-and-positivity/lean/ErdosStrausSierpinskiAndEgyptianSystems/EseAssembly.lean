module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseFour
public import ErdosStrausSierpinskiAndEgyptianSystems.EseFive
public import ErdosStrausSierpinskiAndEgyptianSystems.EseHigher
public import ErdosStrausSierpinskiAndEgyptianSystems.EseRational
public import ErdosStrausSierpinskiAndEgyptianSystems.EseDivisorCriterion
public import ErdosStrausSierpinskiAndEgyptianSystems.EseFixedFirst
public import ErdosStrausSierpinskiAndEgyptianSystems.EseSmallBox

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- The remaining prime assertions for the first four numerators. -/
theorem reductions :
    ((∀ n, 3 ≤ n → Strict 4 n) ↔ ∀ p, Nat.Prime p → pass4_13 p → Sol 4 p) ∧
    ((∀ n, 2 ≤ n → Sol 5 n) ↔
      ∀ p, Nat.Prime p → p % 1260 = 1 → pass5_12 p → Sol 5 p) ∧
    ((∀ n, 2 ≤ n → Sol 6 n) ↔ ∀ p, Nat.Prime p → p % 420 ∈ leftSix → Sol 6 p) ∧
    ((∀ n, 3 ≤ n → Sol 7 n) ↔ ∀ p, Nat.Prime p → p % 210 = 1 → Sol 7 p) :=
  ⟨strictReduction.trans fourFiltered,fiveFiltered,sixPrime,sevenPrime⟩

theorem remainingFour :
    (∀ n, 2 ≤ n → Sol 4 n) ↔
    ∀ p, Nat.Prime p → p % 840 ∈ leftFour → OneTest 4 p ∨ TwoTest 4 p := by
  rw [fourPrime]
  have v (p : ℕ) (hp : Nat.Prime p) (h : p % 840 ∈ leftFour) :
      Sol 4 p ↔ OneTest 4 p ∨ TwoTest 4 p := by
    have a := fourBase h
    have b := hp.two_le
    apply primeDivisorCriterion hp (by decide)
    intro d
    have := Nat.le_of_dvd (by decide : 0 < 4) d
    omega
  exact ⟨fun H p hp h => (v p hp h).mp (H p hp h),
    fun H p hp h => (v p hp h).mpr (H p hp h)⟩

end Ese
