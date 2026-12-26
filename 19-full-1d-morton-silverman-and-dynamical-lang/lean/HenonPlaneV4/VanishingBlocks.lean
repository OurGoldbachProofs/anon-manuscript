import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace SingularShiftBlocks

variable {A : Type*} [CommRing A] {a b c d z : A}

theorem allLabelsDie (ha : a^2 = z) (hb : b^2 = z) (hc : c^2 = a+b)
    (hd : d^2 = a-b) (u : A) {p : ℕ} (hp : 2 ≤ p) :
    (u*c*d)^p = 0 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hp
  have hz : (a+b)*(a-b) = 0 := by linear_combination ha - hb
  rw [hr, pow_add, mul_pow, mul_pow, hc, hd, mul_assoc (u^2) (a+b), hz, mul_zero, zero_mul]

theorem pairImage (ha : a^2 = z) (hb : b^2 = z) (r s t u : A) :
    (a+b)*(r+s*a+t*b+u*a*b) = (r+u*z)*(a+b)+(s+t)*(z+a*b) := by
  linear_combination (s+u*b)*ha + (t+u*a)*hb

theorem pairReduction (ha : a^2 = z) (hb : b^2 = z) (p : ℕ) :
    (a+b)^(2*p+1) = (4*z)^p*(a+b) := by
  have h : (a+b)^3 = 4*z*(a+b) := by
    linear_combination (a+3*b)*ha + (3*a+b)*hb
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2*(p+1)+1 = 2*p+1+2 by omega, pow_add, ih, mul_assoc, ← pow_succ', h,
      ← mul_assoc, ← pow_succ]

theorem evenPairReduction (ha : a^2 = z) (hb : b^2 = z) (p : ℕ) :
    (a+b)^(2*p+2) = (4*z)^p*2*(z+a*b) := by
  rw [show 2*p+2 = 2*p+1+1 by omega, pow_succ, pairReduction ha hb, mul_assoc,
    mul_assoc]
  have h : (a+b)*(a+b) = 2*(z+a*b) := by linear_combination ha + hb
  rw [h]

#print axioms allLabelsDie
#print axioms pairImage
#print axioms pairReduction
#print axioms evenPairReduction
end SingularShiftBlocks
