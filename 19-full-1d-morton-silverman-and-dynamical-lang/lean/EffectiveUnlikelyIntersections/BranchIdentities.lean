import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.BranchIdentities

variable {K : Type*} [Field K]

def numerator (t x : K) : K := (x^2-t)^2
def denominator (t x : K) : K := 4*x*(x-1)*(x-t)

theorem fiber_one (t x : K) :
    numerator t x - denominator t x = (x^2-2*x+t)^2 := by
  unfold numerator denominator
  ring

theorem fiber_parameter (t x : K) :
    numerator t x - t*denominator t x = (x^2-2*t*x+t)^2 := by
  unfold numerator denominator
  ring

theorem derivative_factors (t x : K) :
    4*x*(x^2-t)*denominator t x - numerator t x * 4*(3*x^2-2*(t+1)*x+t) =
    4*(x^2-t)*(x^2-2*x+t)*(x^2-2*t*x+t) := by
  unfold numerator denominator
  ring

theorem double_at_four :
    numerator (4 : ℚ) 2 = 0 ∧ numerator (4 : ℚ) (-2) = 0 ∧
    denominator (4 : ℚ) 2 = -16 ∧ denominator (4 : ℚ) (-2) = -144 := by
  norm_num [numerator, denominator]

theorem residue_obstruction (r : ZMod 2)
    (even : r = 2 ∨ r = 2^2) (odd : r = 3 ∨ r = 3^2) : False := by
  have h : ∀ x : ZMod 2, (x = 2 ∨ x = 2^2) → (x = 3 ∨ x = 3^2) → False := by
    decide
  exact h r even odd

theorem symmetric_collision (t x : K) : (-x)^2 + t = x^2 + t := by ring

def oddFamily (t x : K) : K := x^3+t*x

theorem odd_iterates (t x : K) (n : ℕ) :
    (oddFamily t)^[n] (-x) = -((oddFamily t)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ _ x, ih]
    unfold oddFamily
    ring

theorem nonmeeting (i j : ℕ) :
    (oddFamily (0 : ℚ))^[i] 1 ≠ (oddFamily (0 : ℚ))^[j] (-1) := by
  have hp : ∀ n : ℕ, (oddFamily (0 : ℚ))^[n] 1 = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      norm_num [oddFamily]
  rw [odd_iterates, hp, hp]
  norm_num

theorem simultaneous_zero (t : K) (n : ℕ)
    (hit : (oddFamily t)^[n] 1 = 0) :
    (oddFamily t)^[n+1] 1 = (oddFamily t)^[n] 1 ∧
    (oddFamily t)^[n+1] (-1) = (oddFamily t)^[n] (-1) := by
  rw [odd_iterates, odd_iterates, Function.iterate_succ_apply', hit]
  simp [oddFamily]

theorem tail_two (d : ℕ) (hd : 0 < d) (ζ c : K)
    (hc : c ≠ 0) (hz : ζ^d = 1) (h : c^d+c = ζ*c) :
    c^d+c ≠ c ∧ c^d+c ≠ 0 ∧ (c^d+c)^d+c = c^d+c := by
  have hζ : ζ ≠ 0 := by
    intro he
    rw [he, zero_pow hd.ne'] at hz
    exact zero_ne_one hz
  refine ⟨fun eq => pow_ne_zero d hc (add_right_cancel (eq.trans (zero_add c).symm)), ?_, ?_⟩
  · rw [h]
    exact mul_ne_zero hζ hc
  · rw [h, mul_pow, hz, one_mul, h]

end EffectiveUnlikelyIntersections.BranchIdentities

#print axioms EffectiveUnlikelyIntersections.BranchIdentities.fiber_one
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.fiber_parameter
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.derivative_factors
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.double_at_four
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.residue_obstruction
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.symmetric_collision
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.odd_iterates
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.nonmeeting
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.simultaneous_zero
#print axioms EffectiveUnlikelyIntersections.BranchIdentities.tail_two
