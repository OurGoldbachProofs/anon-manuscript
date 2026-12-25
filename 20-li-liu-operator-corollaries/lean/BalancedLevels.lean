import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BalancedLevels

/-- The two Fourier frequencies have a common product, independent of aspect ratio. -/
theorem dualScales (u r s n h : ℝ) (hu : u ≠ 0) (hn : n ≠ 0) :
    (h*r*n/u)*(h*s*u/n)=h^2*(r*s) := by
  field_simp

/-- The two labels of a rational prime are distinct sieve indices. -/
theorem labelledLevel (r s u v D : ℕ) (hr : r*s ≤ D) (hu : u*v ≤ D) :
    Nat.lcm r u * Nat.lcm s v ≤ D^2 := by
  have simple (a b : ℕ) : Nat.lcm a b ≤ a*b := by
    by_cases h : a*b = 0
    · rcases Nat.mul_eq_zero.mp h with h' | h' <;> simp [h']
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.lcm_dvd
      (dvd_mul_right a b) (dvd_mul_left b a))
  calc
    _ ≤ (r*u)*(s*v) := Nat.mul_le_mul (simple r u) (simple s v)
    _ = (r*s)*(u*v) := by ring
    _ ≤ D^2 := by rw [sq]; exact Nat.mul_le_mul hr hu

theorem twoLabels (p : ℝ) (h : 1 < p) :
    (1+1/(p-1))^2*(1-1/p)^2 = 1 := by
  have hp : p ≠ 0 := by linarith
  have h1 : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem offDiagonal (d v p q κ : ℚ) (hv : v ≤ 0)
    (hp : p ≤ 2*d) (hq : q ≤ 2*d) (hk : 0 ≤ κ) :
    1/2-p-v/2 + q/2 + ((2*(p+2*v) + p/2 + κ*(1+v))/2)
      ≤ 1/2+3*d/2+κ/2 := by
  linarith only [hp,hq,hv,mul_nonpos_of_nonneg_of_nonpos hk hv]

theorem diagonal (d v p q : ℚ) (hv : v ≤ 0) (hq : q ≤ 2*d) :
    1/2-p-v/2 + q/2 + ((p+2*v)+p)/2 ≤ 1/2+d := by linarith

theorem closePairs (d v p q : ℚ) (hv : v ≤ 0)
    (hp : p ≤ 2*d) (hq : q ≤ 2*d) :
    1/2-p-v/2+q/2+(2*(p+2*v)+2*p-1-v)/2 ≤ 3*d := by linarith

theorem exponentPair (κ d : ℚ) :
    1/2 + 3*d/2 + κ/2 < 1 ↔ d < (1-κ)/3 := by constructor <;> intro <;> linarith

theorem uniformThreshold (d : ℚ) (hd : d < 71/252) :
    1/2 + 3*d/2 + (13/84)/2 < 1 ∧ 3*d < 1 ∧ 1/2+d < 1 := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem levels :
    (1/4:ℚ) < 277/1000 ∧ (277/1000:ℚ) < (1-1/6)/3 ∧
    (281/1000:ℚ) < (1-13/84)/3 ∧ (1-13/84:ℚ)/3 < 2/7 := by norm_num

theorem reciprocal (d i G mass : ℝ) (h : 0 < d^2*(1-2*i))
    (cap : d^2*(1-2*i)/2 ≤ G) (inv : G*mass ≤ 1) (hm : 0 ≤ mass) :
    mass ≤ 2/(d^2*(1-2*i)) := by
  rw [le_div_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right cap hm,inv]

theorem ordinarySplit (d : ℚ) : 2/3+4*d/3 < 1 ↔ d < 1/4 := by
  constructor <;> intro <;> linarith

end BalancedLevels

#print axioms BalancedLevels.dualScales
#print axioms BalancedLevels.labelledLevel
#print axioms BalancedLevels.twoLabels
#print axioms BalancedLevels.offDiagonal
#print axioms BalancedLevels.diagonal
#print axioms BalancedLevels.closePairs
#print axioms BalancedLevels.exponentPair
#print axioms BalancedLevels.uniformThreshold
#print axioms BalancedLevels.levels
#print axioms BalancedLevels.reciprocal
#print axioms BalancedLevels.ordinarySplit
