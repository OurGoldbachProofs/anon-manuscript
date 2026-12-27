import SerreConjectureIITrialityAndExceptional.SctWeylIndices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

noncomputable def budget (j : Fin 8) := (component j).relIndex weyl

theorem factors :
    budget 0 = 3^3*5 ∧ budget 6 = 2^6*5*7 ∧ budget 4 = 2^8*3^3*7 ∧
    budget 7 = 2^3*3*5 ∧ budget 1 = 2^7*3*5 := by
  simp only [budget,index]
  decide

theorem sharpCover :
    Nat.gcd (Nat.gcd (budget 0) (budget 6)) (budget 4) = 1 ∧
    Nat.gcd (budget 0) (budget 6) = 5 ∧ Nat.gcd (budget 0) (budget 4) = 27 ∧
    Nat.gcd (budget 6) (budget 4) = 448 := by
  simp only [budget,index]
  decide

theorem uniqueCover (i : Fin 8) :
    (¬ 2 ∣ budget i ↔ i = 0) ∧ (¬ 3 ∣ budget i ↔ i = 6) ∧ (¬ 5 ∣ budget i ↔ i = 4) := by
  simp only [budget,index]
  fin_cases i <;> decide

end SerreConjectureIITrialityAndExceptional.E8
