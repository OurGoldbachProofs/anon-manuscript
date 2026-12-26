import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RoughComparison

theorem fiveShort (J K : ℕ) (h : J+K ≤ 10) :
    400*J ≤ 4000+121*K := by omega

theorem sixBalanced (J K F R : ℕ) (h : 10 ≤ K+R) (g : J+F ≤ 15) :
    400*J+F+210 ≤ 5000+121*K+121*R := by omega

theorem sevenShort (J K F : ℕ) (hj : J ≤ 21) (hk : 20 ≤ K) (hf : F+K ≤ 35) :
    400*J+F+5 ≤ 6000+121*K := by omega

theorem eightShort (J K F : ℕ) (hj : J ≤ 28) (hk : 35 ≤ K) (hf : F ≤ 35) :
    400*J+F ≤ 7000+121*K := by omega

theorem intersectingTriples (s : ℕ) (h : 9 ≤ s) (hu : s ≤ 40) :
    400*s.choose 2 + s.choose 4 ≤ 1000*(s-1)+121*(s-1).choose 3 := by
  interval_cases s <;> decide

theorem largeComplement (s : ℕ) (h : 1 ≤ s) (hu : s ≤ 40) :
    400*s.choose 2 + s.choose 4 ≤ 1000*(s-1)+121*s.choose 3 := by
  interval_cases s <;> decide

theorem windowIdentity (t h g c d e : ℝ) (he : e = t-h+g-c-d) :
    t = h-g+c+d+e := by linarith

theorem afterClipping (t m w mid top c d cost : ℝ)
    (h : t = m*w-mid-top+c+d) (hd : 0 ≤ d) (ht : top ≤ cost*w) :
    (m-cost)*w-mid+c ≤ t := by
  rw [sub_mul]
  linarith

theorem positiveMargin (s : ℝ) (h : s ≤ 621/1000+102/1000+13/1000+2/1000+70/1000) :
    19/100 ≤ 1-s := by linarith

end RoughComparison
#print axioms RoughComparison.fiveShort
#print axioms RoughComparison.sixBalanced
#print axioms RoughComparison.sevenShort
#print axioms RoughComparison.eightShort
#print axioms RoughComparison.intersectingTriples
#print axioms RoughComparison.largeComplement
#print axioms RoughComparison.windowIdentity
#print axioms RoughComparison.afterClipping
#print axioms RoughComparison.positiveMargin
