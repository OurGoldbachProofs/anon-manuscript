import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CubicIntersection
variable {K : Type*} [Field K]

theorem restrictedDegree (d e : ℕ) (h : 3*d = 3*e) : e = d := by omega

theorem eulerObstruction (d : ℕ) (hd : 2 ≤ d) (h : 3*d^2 = 3) : False := by
  nlinarith

theorem residualDegree (d r : ℕ) (h : 3*d = 3+r) :
    r = 3*(d-1) ∧ 3*r = 9*(d-1) := by omega

/-- Tangent projection after annihilating the normal map would give a retraction. -/
theorem tangentRetraction (a x y z : K) (ha : a ≠ 0) (h : x*y+z = a) :
    (x*y+z)/a = 1 := by rw [h, div_self ha]

theorem branchExcess (e I J r : ℕ) (h : e*J = I+r) :
    I ≤ e*J ∧ (e = 1 → J = I+r) := by
  constructor
  · omega
  · intro he
    simpa [he] using h

theorem periodicBranch (e I r : ℕ) (hi : 0 < I) (h : e*I = I+r) :
    r = 0 ↔ e = 1 := by
  constructor
  · intro hr
    apply Nat.eq_of_mul_eq_mul_right hi
    simpa [hr] using h
  · intro he
    rw [he, one_mul] at h
    omega

theorem unitContact (a b t u : K) (I : ℕ)
    (ht : t ≠ 0) (h : t*u^I = b*t) (g : a*u = a*b) (ha : a ≠ 0) :
    u^I = b ∧ u = b := by
  exact ⟨mul_left_cancel₀ ht (h.trans (mul_comm b t)),mul_left_cancel₀ ha g⟩

theorem intersectionBudget (D m r : ℕ) (h : 1 ≤ D) (hR : r = 3*(D-1)*m) :
    D*(3*m) = 3*m+r := by
  rw [hR]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

theorem returnGenus (D g r : ℤ) (hD : 2 ≤ D) (hr : 0 ≤ r)
    (h : 2*g-2 = D*(2*g-2)+r) : g ≤ 1 ∧ (g = 1 → r = 0) := by
  constructor
  · by_contra! hg
    nlinarith
  · intro hg
    subst g
    linarith

#print axioms restrictedDegree
#print axioms eulerObstruction
#print axioms residualDegree
#print axioms tangentRetraction
#print axioms branchExcess
#print axioms periodicBranch
#print axioms unitContact
#print axioms intersectionBudget
#print axioms returnGenus
end CubicIntersection
