import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace MixedResidueObstructions
/-- The last coordinate selects the largest positive term. -/
def blocked (p n x y z : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let a := r.1 * x
  let b := r.2.1 * y
  let c := r.2.2.1 * z
  let m := if r.2.2.2 = 0 then a else if r.2.2.2 = 1 then b else c
  let bad := (if p ∣ a then 1 else 0) + (if p ∣ b then 1 else 0) + (if p ∣ c then 1 else 0)
  decide (1 < bad ∨ (a + b + c) % n ≠ (2*m) % n)

theorem classes27 (x : Fin 27) :
    x.val^3%27 ∈ [0, 1, 8, 10, 17, 19, 26] ∧
    (x.val%3 ≠ 0 → x.val^3%27 ∈ [1, 8, 10, 17, 19, 26]) ∧
    x.val^6%27 ∈ [0, 1, 10, 19] ∧
    (x.val%3 ≠ 0 → x.val^6%27 ∈ [1, 10, 19]) := by
  revert x
  decide +kernel

theorem classes7 (x : Fin 7) :
    x.val^3%7 ∈ [0, 1, 6] ∧
    (x.val%7 ≠ 0 → x.val^3%7 ∈ [1, 6]) ∧
    x.val^6%7 ∈ [0, 1] ∧
    (x.val%7 ≠ 0 → x.val^6%7 ∈ [1]) := by
  revert x
  decide +kernel

theorem classes13 (x : Fin 13) :
    x.val^3%13 ∈ [0, 1, 5, 8, 12] ∧
    (x.val%13 ≠ 0 → x.val^3%13 ∈ [1, 5, 8, 12]) ∧
    x.val^6%13 ∈ [0, 1, 12] ∧
    (x.val%13 ≠ 0 → x.val^6%13 ∈ [1, 12]) := by
  revert x
  decide +kernel

theorem guard0 :
    ∀ x ∈ [1, 8, 10, 17, 19, 26], ∀ y ∈ [1, 10, 19], ∀ z ∈ [1, 10, 19],
    ∀ r ∈ [(23, 1, 1, 0), (23, 1, 1, 1), (23, 1, 1, 2), (69, 1, 1, 0),
      (69, 1, 1, 1), (69, 1, 1, 2), (9, 1, 23, 0), (9, 1, 23, 1),
      (9, 1, 23, 2), (9, 1, 529, 0), (9, 1, 529, 1), (9, 1, 529, 2),
      (27, 1, 23, 0), (27, 1, 23, 1), (27, 1, 23, 2), (1, 3, 23, 1),
      (1, 3, 23, 2), (1, 9, 23, 0), (1, 9, 23, 1), (1, 9, 23, 2),
      (1, 9, 529, 0), (1, 9, 529, 1), (1, 9, 529, 2), (1, 27, 23, 0),
      (1, 27, 23, 1), (1, 27, 23, 2), (1, 27, 529, 0), (1, 27, 529, 1),
      (1, 27, 529, 2), (23, 1, 3, 1), (23, 1, 3, 2), (23, 1, 9, 0),
      (23, 1, 9, 1), (23, 1, 9, 2), (23, 1, 27, 0), (23, 1, 27, 1),
      (23, 1, 27, 2)],
      blocked 3 27 x y z r = true := by decide +kernel

theorem guard1 :
    ∀ x ∈ [0, 1, 8, 10, 17, 19, 26], ∀ y ∈ [1, 10, 19], ∀ z ∈ [1, 10, 19],
    ∀ r ∈ [(81, 1, 23, 0), (81, 1, 23, 1), (81, 1, 23, 2), (243, 1, 23, 0),
      (243, 1, 23, 1), (243, 1, 23, 2), (729, 1, 23, 0), (729, 1, 23, 1),
      (729, 1, 23, 2)],
      blocked 3 27 x y z r = true := by decide +kernel

theorem guard2 :
    ∀ x ∈ [0, 1, 6], ∀ y ∈ [0, 1], ∀ z ∈ [0, 1],
    ∀ r ∈ [(1, 3, 23, 0), (23, 1, 3, 0)],
      blocked 7 7 x y z r = true := by decide +kernel

theorem guard3 :
    ∀ x ∈ [1, 8, 10, 17, 19, 26], ∀ y ∈ [0, 1, 10, 19], ∀ z ∈ [1, 10, 19],
    ∀ r ∈ [(1, 81, 23, 0), (1, 81, 23, 1), (1, 81, 23, 2), (1, 243, 23, 0),
      (1, 243, 23, 1), (1, 243, 23, 2), (1, 729, 23, 0), (1, 729, 23, 1),
      (1, 729, 23, 2), (1, 2187, 23, 0), (1, 2187, 23, 1), (1, 2187, 23, 2),
      (1, 6561, 23, 0), (1, 6561, 23, 1), (1, 6561, 23, 2), (1, 19683, 23, 0),
      (1, 19683, 23, 1), (1, 19683, 23, 2)],
      blocked 3 27 x y z r = true := by decide +kernel

theorem guard4 :
    ∀ x ∈ [0, 1, 8, 10, 17, 19, 26], ∀ y ∈ [0, 1, 10, 19], ∀ z ∈ [0, 1, 10, 19],
    ∀ r ∈ [(5, 1, 169, 0), (5, 1, 169, 1), (5, 1, 169, 2), (25, 1, 13, 0),
      (25, 1, 13, 1), (25, 1, 13, 2), (3125, 1, 13, 0), (3125, 1, 13, 1),
      (3125, 1, 13, 2), (1, 5, 169, 0), (1, 5, 169, 1), (1, 5, 169, 2),
      (1, 25, 13, 0), (1, 25, 13, 1), (1, 25, 13, 2), (1, 3125, 13, 0),
      (1, 3125, 13, 1), (1, 3125, 13, 2), (1, 390625, 13, 0), (1, 390625, 13, 1),
      (1, 390625, 13, 2), (169, 1, 5, 0), (169, 1, 5, 1), (169, 1, 5, 2),
      (13, 1, 25, 0), (13, 1, 25, 1), (13, 1, 25, 2), (13, 1, 125, 1),
      (13, 1, 125, 2)],
      blocked 3 27 x y z r = true := by decide +kernel

theorem guard5 :
    ∀ x ∈ [1, 5, 8, 12], ∀ y ∈ [1, 12], ∀ z ∈ [1, 12],
    ∀ r ∈ [(13, 1, 5, 0), (13, 1, 5, 1), (13, 1, 5, 2), (13, 1, 125, 0)],
      blocked 13 13 x y z r = true := by decide +kernel

theorem mixedWitness :
    13*53^3 = 11^6 + (5:ℕ)*2^15 ∧
    (13*53^3 : ℕ).Coprime (11^6) ∧ 13*53^3 = (1935401:ℕ) := by decide +kernel

theorem fourthWitnesses :
    2^7 + 3^4*37 = (5:ℕ)^5 ∧ (2:ℕ)^9*7 + 11^4 = 3^6*5^2 ∧
    3^2*11+7^4 = (2:ℕ)^2*5^4 ∧ (2:ℕ)^4+3^4 = 97 := by decide +kernel

#print axioms classes27
#print axioms classes7
#print axioms classes13
#print axioms guard0
#print axioms guard1
#print axioms guard2
#print axioms guard3
#print axioms guard4
#print axioms guard5
#print axioms mixedWitness
#print axioms fourthWitnesses
end MixedResidueObstructions
