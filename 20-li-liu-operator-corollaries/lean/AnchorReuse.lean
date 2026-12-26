import Std
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PrimeCellGeometry

theorem row_factor {r n a k i j : Int} (coprime : i*r+j*n=1)
    (align : n*a=r*k) : r ∣ a := by
  refine ⟨i*a+j*k, ?_⟩
  grind

theorem separated_fractions {p q r s : Int} (diff : p*s ≠ q*r) :
    1 ≤ (p*s-q*r)*(p*s-q*r) := by
  by_cases h : p*s-q*r ≥ 0
  · have h₁ : 1 ≤ p*s-q*r := by omega
    have hh := Int.mul_le_mul_of_nonneg_left h₁ h
    rw [Int.mul_one] at hh
    omega
  · have h₁ : 1 ≤ -(p*s-q*r) := by omega
    have hh := Int.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ -(p*s-q*r) by omega)
    rw [Int.mul_one,Int.neg_mul_neg] at hh
    omega

theorem group_growth {S J B G e K H z : Int}
    (pos : 0 ≤ z) (loss : G+e ≤ 2*S) (cost : J=3*S+G-z)
    (groups : G ≤ S) (room : 5*S < B) (step : K-H < B-5*S) :
    J+S < B ∧ J+K-z+e-H < B := by omega

theorem new_packing {S z G e : Int} (count : G ≤ S-z)
    (error : e ≤ S+z) : G+e ≤ 2*S := by omega

theorem small_denominators {S K a B G z J d : Int}
    (groups : G ≤ S) (cut : 0 ≤ z) (range : K ≤ a)
    (budget : 7*S < B) (cost : J=3*S+G-z)
    (large : 3*S-z < d) (height : d ≤ J) :
    a-d < a-3*S+z ∧ d+K-z-B < a-3*S+z := by omega

theorem anchor_step {S G e B J : Int}
    (groups : G ≤ S) (loss : G+e ≤ 2*S) (cost : J=2*S+G)
    (room : 6*S < B) (pos : 0 ≤ S) :
    J+S < B ∧ J+e < B ∧ 2*J < B := by omega

theorem shortened_step {G e J B c : Int} (scale : 0 < c)
    (groups : G ≤ 2*c) (loss : G+e ≤ 4*c)
    (cost : J=4*c+G) (room : 10*c < B) :
    J+2*c+e < B ∧ J+2*c < B := by omega

theorem total_loss {z s r S d : Int} (sum : z+s ≤ S+d)
    (reduction : d-z ≤ r) (none : 0 ≤ r)
    : z+3*(s-r) ≤ 3*S+d := by omega

#print axioms row_factor
#print axioms separated_fractions
#print axioms group_growth
#print axioms new_packing
#print axioms small_denominators
#print axioms anchor_step
#print axioms shortened_step
#print axioms total_loss
end PrimeCellGeometry
