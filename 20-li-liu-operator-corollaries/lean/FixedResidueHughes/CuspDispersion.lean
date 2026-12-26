import FixedResidueHughes.TwoRings

namespace FixedResidueHughes

/-- Dividing both Fourier coefficients by their level-normalized
lengths leaves at most the modulus over the square root of the level. -/
theorem cuspWeightSplit (s R F A B : ℚ) (hf : 0 ≤ F) :
    s+R/2-(A+B)/2 ≤ s-R/2+
      (max 0 (R+F-A)+max 0 (R+F-B))/2 := by
  linarith [le_max_right 0 (R+F-A), le_max_right 0 (R+F-B)]

theorem cuspLargeSieve (s R F A B : ℚ) (hf : 0 ≤ F) :
    let H := 2*s+R+max 0 (A-R-F)+max 0 (B-R-F)
    H ≤ max (2*s+R) (max (2*s+A) (max (2*s+B) (2*s+A+B-R))) := by
  dsimp only
  rcases le_total 0 (A-R-F) with i|i <;>
    rcases le_total 0 (B-R-F) with j|j
  · rw [max_eq_right i, max_eq_right j]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (by linarith)))
  · rw [max_eq_right i, max_eq_left j]
    exact le_max_of_le_right (le_max_of_le_left (by linarith))
  · rw [max_eq_left i, max_eq_right j]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (by linarith)))
  rw [max_eq_left i, max_eq_left j]
  exact le_max_of_le_left (by linarith)

/-- The factor in the inverse phase after imposing a common progression. -/
theorem cuspRecombination (h k u v n m g w : ℤ) :
    (h*g*(w*u)*m - k*g*(w*v)*n)*(n*m*u*v) =
      (h*u*m-k*v*n)*(g*w*u*v*n*m) := by ring

theorem cuspPrimeRecovery {K : Type} [Field K] (v n x y : K)
    (hv : v ≠ 0) (hn : n ≠ 0) (h : x*v*n = y*v*n) : x=y :=
  mul_right_cancel₀ hv (mul_right_cancel₀ hn h)

theorem projectionVariance (c b x y : ℚ) (h : x+y = b) :
    (c-x-y)^2 = c^2-2*c*b+b^2 := by rw [← h]; ring

theorem threeLargeSlots (a b c t : ℚ)
    (hab : 5972/10000 < a+b) (hac : 5972/10000 < a+c)
    (hbc : 5972/10000 < b+c) (ht : a+b+c+t = 1) :
    t < 10421/100000 := by linarith

/-- With four or five large primes the bottom three form the long group.
Every one of their pair sums is low. -/
theorem bottomThree (b c d : ℚ)
    (hd : 1944/10000 ≤ d) (hc : d ≤ c) (hb : c ≤ b)
    (hbc : b+c < 4028/10000) (h : 5972/10000 < b+c+d) :
    5971/10000 < b+c+d ∧ b+c+d < 6043/10000 ∧
    1943/10000 < d ∧ d < 2015/10000 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem fourPrimePair (a b c d : ℚ) (ha : b ≤ a) (hb : c ≤ b)
    (hd : 1944/10000 ≤ d) (ht : a+b+c+d ≤ 1)
    (h : b+c < 4028/10000 ∨ 5972/10000 < b+c) :
    b+c < 4028/10000 := by rcases h with h|h <;> linarith

theorem fivePrimePair (a b c d e : ℚ)
    (hc : 1944/10000 ≤ c) (hd : 1944/10000 ≤ d) (he : 1944/10000 ≤ e)
    (ht : a+b+c+d+e ≤ 1) (h : a+b < 4028/10000 ∨ 5972/10000 < a+b) :
    a+b < 4028/10000 := by rcases h with h|h <;> linarith

theorem smallSlotCrossing (x y : ℚ) (hx : x < 4028/10000)
    (hy : y ≤ 1944/10000) (h : 4028/10000 ≤ x+y) :
    4028/10000 ≤ x+y ∧ x+y ≤ 5972/10000 := ⟨h,by linarith⟩

theorem cuspLongDomain (s l δ : ℚ)
    (hs : 5971/10000 ≤ s) (hu : s ≤ 6043/10000)
    (hl : 1943/10000 ≤ l) (hv : l ≤ 2015/10000)
    (hd : 0 ≤ δ) (hd' : δ ≤ 26550/1000000) :
    let e := max 0 (2*s-1-l)+1/2000
    let j := s-1/2-δ-e
    0 < j ∧ j+2*e < s-l ∧ j+e < 1943/10000 ∧
    s-1/2+δ < 1943/10000 ∧ j+(s-1/2+δ) < l ∧
    s-1/2+δ+s/2 < 1/2+δ := by
  dsimp only
  rcases le_total 0 (2*s-1-l) with i|i
  · rw [max_eq_right i]
    (repeat' apply And.intro) <;> linarith
  rw [max_eq_left i]
  (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 2400000 in
theorem cuspBothCases (s l δ e j z : ℚ)
    (_hs : 5971/10000 ≤ s) (hu : s ≤ 6043/10000)
    (hl : 1943/10000 ≤ l) (hv : l ≤ 2015/10000)
    (hd : 0 ≤ δ) (hd' : δ ≤ 26550/1000000)
    (he : e = max 0 (2*s-1-l)+1/2000)
    (hj : j ≤ s-1/2-δ-e) (hz : z ≤ e) :
    let h := s-1/2+δ
    let a := l+j+e+z
    let b := -l-e-z-(2*s+l)
    let R := 2*z+2*l
    let r := 2*z+l
    let d := b+2*z+2*l
    let t := b+j+e+z+l
    d+2*h+s < 0 ∧ t+2*h+s < 0 ∧
    signedTerms s R (h+z+l) a (d+h+a/2+(2*s-R)/9) ∧
    signedTerms s r (h+z) a (t+3*h/2+a/2+(2*s-r)/9) := by
  dsimp only
  unfold signedTerms
  rcases le_total 0 (2*s-1-l) with i|i
  · rw [max_eq_right i] at he
    (repeat' apply And.intro) <;> linarith
  rw [max_eq_left i] at he
  (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
