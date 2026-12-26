set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Threshold.OverHalf

def exceptionalPowers : List Nat :=
  [25, 49, 121, 125, 169, 289, 343, 361, 529, 841, 961]

def noDivisor (n : Nat) : Bool :=
  (List.range 32).all fun k => decide ((k+2)^2 > n) || n % (k+2) != 0

def smallPrimes : List Nat := (List.range' 5 1082).filter noDivisor
def orders : List Nat := smallPrimes ++ exceptionalPowers
def gained : List Nat := orders.filter fun q => 1058 ≤ q
def remaining : List Nat := orders.filter fun q => q < 1058

set_option maxHeartbeats 2400000 in
theorem field_count : smallPrimes.length = 178 ∧ orders.length = 189 ∧
    gained = [1061,1063,1069] ∧ remaining.length = 186 ∧
    remaining.length = 189 - gained.length := by
  decide +kernel

theorem gained_class (q : Nat) : q ∈ gained ↔ q = 1061 ∨ q = 1063 ∨ q = 1069 := by
  rw [field_count.2.2.1]
  simp

theorem least_order {q : Nat} (hq : q ∈ gained) : 1061 ≤ q := by
  rcases (gained_class q).mp hq with rfl | rfl | rfl <;> decide

end ExactOddAsymptotic.Threshold.OverHalf
