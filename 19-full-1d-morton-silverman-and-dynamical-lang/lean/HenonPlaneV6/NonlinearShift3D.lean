import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace DelayedPowers
/-- The two phases have integral left weights d and s at distance one. -/
theorem alternating (d s : ℕ) (h : 0 < s) :
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 2*b ≤ d*a ∧ s*a ≤ b) ↔ 2*s ≤ d := by
  constructor
  · rintro ⟨a,b,ha,_,he,ho⟩
    exact le_of_mul_le_mul_right (by rw [mul_assoc]; omega : 2*s*a ≤ d*a) ha
  · intro h₁
    exact ⟨1,s,by omega,h,by simpa,by simp⟩

theorem degreeLoss (d s n : ℕ) (hd : 0 < d) (hs : d < 2*s) (hn : 0 < n) :
    d^n < (2*s)^n := by
  cases n with
  | zero => omega
  | succ n =>
    have h := Nat.pow_le_pow_left (le_of_lt hs) n
    rw [pow_succ,pow_succ]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hs (Nat.pow_pos hd))
      (Nat.mul_le_mul_right _ h)

theorem quadraticChoices {K : Type*} [Field K] (a b x y z : K)
    (ha : a ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z)
    (h : a*x^2+b*x = a*y^2+b*y) (j : a*x^2+b*x = a*z^2+b*z) : y = z := by
  have aux (w : K) (hw : x ≠ w) (e : a*x^2+b*x = a*w^2+b*w) :
      a*(x+w)+b = 0 := by
    have : (x-w)*(a*(x+w)+b) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hw)
  exact mul_left_cancel₀ ha (by linear_combination aux y hxy h - aux z hxz j)

theorem distinctLayers (d a b i j : ℕ) (ha : 0 < a) (hb : 0 < b) (had : a < d)
    (hij : i < j) : a*d^i < b*d^j := by
  calc
    a*d^i < d*d^i := Nat.mul_lt_mul_of_pos_right had (Nat.pow_pos (by omega))
    _ = d^(i+1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ d^j := Nat.pow_le_pow_right (by omega) hij
    _ ≤ b*d^j := Nat.le_mul_of_pos_left _ hb

#print axioms alternating
#print axioms degreeLoss
#print axioms quadraticChoices
#print axioms distinctLayers
end DelayedPowers
