import SerreUniformity.InertiaOrders
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.ModularExamples

def modularJ (a b j : ℤ) : Prop :=
  4*a^3+27*b^2 ≠ 0 ∧ j*(4*a^3+27*b^2) = 1728*4*a^3

theorem isogenyModels :
    modularJ (-1155) 16450 (-9317) ∧
    modularJ (-29963955) (-63131603150) (-7*(137*2083)^3) := by unfold modularJ; decide

theorem distinctLabels : -9317 ≠ (-(2:ℤ)^15) ∧ (-9317 : ℤ) = -7*11^3 := by decide

def jNumerator (x y : ℤ) :=
  ((x^2+3*x-6) * (11*(x^2-5)*y+2*x^4+23*x^3-72*x^2-28*x+127) *
   (6*y+11*x-19) * (22*(x-2)*y+5*x^3+17*x^2-112*x+120))^3

def jDenominator (x y : ℤ) := (11*y+2*x^2+17*x-34)^2 * ((x-4)*y-5*x+9)^11

theorem nonsplitEleven :
    (-4:ℤ)^2-4 = (-2:ℤ)^3-(-2:ℤ)^2-7*(-2)+10 ∧
    jNumerator (-2) (-4) = -47675785945529664000 * 104^2 ∧
    jDenominator (-2) (-4) = 104^2 * 43^11 ∧
    47675785945529664000 % 43 ≠ 0 ∧ (43+1)%11 = 0 := by decide

theorem ramifiedCM :
    -(640320:ℤ)^3 = -262537412640768000 ∧ (2*82-1)%163 = 0 ∧
    (82^2-82+41)%163 = 0 ∧ 4*41-1 = 163 := by decide

theorem quadraticCM :
    (5^2+1)%13 = 0 ∧ 5%13 ≠ 8%13 ∧ (8^2+1)%13 = 0 ∧
    (-1:ℤ)^5%11 = 10 ∧ -(2:ℤ)^15 = -32768 ∧ (-11:ℤ)^6%13 = 12 := by decide

theorem gaussianGrowth (n : ℕ) : n < 5^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem cmOrderGap {p : ℕ} (hp : 3 ≤ p) :
    2*(p^2-1) < p*(p-1)*(p^2-1) := by
  have h : 2 < p*(p-1) := lt_of_lt_of_le (by decide : 2 < 3*2)
    (Nat.mul_le_mul hp (by omega))
  have hq := Nat.pow_le_pow_left hp 2
  exact Nat.mul_lt_mul_of_pos_right h (by omega)

theorem squareMultiplierObstruction :
    (1^2)%5 ≠ 2 ∧ (2^2)%5 ≠ 2 ∧ (3^2)%5 ≠ 2 ∧ (4^2)%5 ≠ 2 := by decide

theorem traceResidues :
    3%11 ≠ 0 ∧ 1%11 ≠ 0 ∧ 5%47 ≠ 0 ∧
    (2:ℕ)%5 ≠ 0 ∧ 3%5 ≠ 0 ∧ 4%5 ≠ 0 := by decide

theorem ordersAtSeven :
    49 + 21 + 9 + 3 + 1 = 83 ∧
    (343:ℤ) - 49 + 7 + 11 + 1 - 1 + 1 = 313 ∧
    2401 + 1715 + 735 + 357 + 157 + 51 + 15 + 5 + 1 = 5437 := by decide

theorem quadraticBlocking :
    (-1:ℤ)^1%3 = 2 ∧ (2:ℤ)^1%3 = 2 ∧ (-2:ℤ)^2%5 = 4 := by decide

end SerreUniformity.ModularExamples

#print axioms SerreUniformity.ModularExamples.isogenyModels
#print axioms SerreUniformity.ModularExamples.distinctLabels
#print axioms SerreUniformity.ModularExamples.nonsplitEleven
#print axioms SerreUniformity.ModularExamples.ramifiedCM
#print axioms SerreUniformity.ModularExamples.quadraticCM
#print axioms SerreUniformity.ModularExamples.gaussianGrowth
#print axioms SerreUniformity.ModularExamples.cmOrderGap
#print axioms SerreUniformity.ModularExamples.squareMultiplierObstruction
#print axioms SerreUniformity.ModularExamples.traceResidues
#print axioms SerreUniformity.ModularExamples.ordersAtSeven
#print axioms SerreUniformity.ModularExamples.quadraticBlocking
