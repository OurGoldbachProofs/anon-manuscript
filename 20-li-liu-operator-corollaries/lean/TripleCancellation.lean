import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TripleCancellation

/-- The logarithm can land on the cofactor or on any of three labelled primes. -/
theorem cancelCofactor (c d t : ℝ) :
    (4*6*(c+d*t/3)-24*(c+d*t/4))/6 = d*t/3 := by ring

theorem exactlyThree (u l s : ℝ) (k : ℕ) (hl : 1000*u < l)
    (hu : 0 < u) (hs : l-u ≤ s) (ht : s ≤ l+u)
    (hlo : (k:ℝ)*(l/3-12*u) ≤ s)
    (hhi : s ≤ (k:ℝ)*(l/3+25*u)+40*u) : k = 3 := by
  by_contra h
  rcases (show k ≤ 2 ∨ 4 ≤ k by omega) with h₂ | h₄
  · have hk : (k:ℝ) ≤ 2 := by exact_mod_cast h₂
    linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ l/3+25*u by linarith)]
  · have hk : (4:ℝ) ≤ k := by exact_mod_cast h₄
    linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ l/3-12*u by linarith)]

theorem prefixCut (p v l u : ℝ) (hp : p < l/3-10*u) (hv : v < 3*u) :
    p+v < l/3-7*u := by linarith

theorem truncateInactive (r u l : ℝ) (hr : r ≤ 30*u) (hu : 120*u < l) :
    r < l/4 := by linarith

theorem smallDivisors (d sigma u c : ℝ) (hd : u ≤ d)
    (hs : 0 ≤ sigma) (hc : c ≤ sigma*u) :
    (1-2*sigma)*d+c ≤ (1-sigma)*d := by
  linarith [mul_le_mul_of_nonneg_left hd hs]

theorem weightedMargin (b : ℝ) (hb : b < 2/5) :
    b/2+2*b-2 < -1 := by linarith

theorem separatedTarget (s e y a b : ℝ) (hs : 0 < s)
    (ha : a ≤ s*e) (hb : b ≤ s*e) (he : 2*e < y) :
    a+b < s*y := by linarith [mul_lt_mul_of_pos_left he hs]

theorem diagonalAlignment (x y t : ℝ) :
    (x+t)*(y+t)+(x-t)*(y-t)-2*x*y = 2*t^2 := by ring

end TripleCancellation

#print axioms TripleCancellation.cancelCofactor
#print axioms TripleCancellation.exactlyThree
#print axioms TripleCancellation.prefixCut
#print axioms TripleCancellation.truncateInactive
#print axioms TripleCancellation.smallDivisors
#print axioms TripleCancellation.weightedMargin
#print axioms TripleCancellation.separatedTarget
#print axioms TripleCancellation.diagonalAlignment
