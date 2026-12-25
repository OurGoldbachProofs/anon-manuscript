import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace RankSixBounds

def passRate (m k : ℕ) : ℚ :=
  (3*(1-1/3^m)+2*(1-1/3^k)+(1-1/3^k)*(1-3/3^m))/6

theorem three (m k : ℕ) : passRate m k =
    (1-1/3^m)/2 + (1-1/3^k)/3 + (1-1/3^k)*(1-3/3^m)/6 := by
  unfold passRate
  ring

theorem localValues : passRate 6 6 = 530348/531441 ∧
    passRate 6 3 = 1 - (3/729+2/27+1/27+3/729-3/(729*27))/6 ∧
    12097/12288 * passRate 6 6 = 1603904939/1632586752 ∧
    passRate 1 1 = 5/9 := by norm_num [passRate]

theorem filterGain (s : ℝ) (hs : 5 ≤ s) :
    1/s^6 + 1/(5*s^5) < 1/(2*s) := by
  have : 0 < s := by linarith
  have hh : 5^4 ≤ s^4 := by gcongr
  field_simp
  nlinarith only [hs, mul_le_mul_of_nonneg_right hh this.le]

theorem filterLoss (s : ℝ) (hs : 5 ≤ s) :
    1/(2*s) < 1/s - (s+1)/s^6 := by
  have : 0 < s := by linarith
  have hh : 5^4 ≤ s^4 := by gcongr
  field_simp
  nlinarith only [hs, mul_le_mul_of_nonneg_right hh this.le]

theorem optimal (D C d h e : ℝ) (hc : 0 < C) (hD : C < D)
    (he : 0 ≤ e) (hh : 0 < h) (hg : 1-h < e) (hl : d ≤ D*(1-e)) :
    d/h < D ∧ d-C*h < D-C := by
  rw [div_lt_iff₀ hh]
  have hp := mul_lt_mul_of_pos_left hg (hc.trans hD)
  have hq := mul_lt_mul_of_pos_left hg hc
  have hb := mul_le_mul_of_nonneg_right hD.le he
  constructor <;> nlinarith only [hp,hq,hb,hl]

-- The Perron vector is proportional to (1,r,2,r,1).
theorem path (r a b c d e : ℝ) (hr : r^2=3) (hp : 0 < r) :
    2*(a*b+b*c+c*d+d*e) ≤ r*(a^2+b^2+c^2+d^2+e^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  have h : 0 ≤ 2*(r*a-b)^2 + (2*b-r*c)^2 + (r*c-2*d)^2 + 2*(d-r*e)^2 :=
    by positivity
  linear_combination h - (2*b^2+2*d^2)*hr

theorem moment (a b d x : ℝ) (hd : 0 ≤ d) (hx : 0 < x)
    (ha : d ≤ a*x^6) (hb : d*x^4 ≤ b) : d^5 ≤ a^2*b^3 := by
  have h1 : 0 ≤ a*x^6 := hd.trans ha
  have h2 : 0 ≤ b := (mul_nonneg hd (by positivity)).trans hb
  apply le_of_mul_le_mul_right _ (show 0 < x^12 by positivity)
  calc
    _ = d^2*(d*x^4)^3 := by ring
    _ ≤ (a*x^6)^2*b^3 := by gcongr
    _ = _ := by ring

theorem constant (a b R t : ℝ) (ht : 0 < t)
    (ha : a^2=1/48) :
    a^4 * (R/t^2) * b^6 = R/(48^2*t^2) * b^6 := by
  rw [show a^4 = (a^2)^2 by ring,ha]
  field_simp

theorem threshold : ((528/100:ℚ)/(48^2*3^2)) *
    ((314159265360/100000000000)^3/(8*(15020777023/1000000000)))^6 <
    (194/1000)^10 ∧ (194/1000:ℚ) < 1987/10000 := by norm_num

theorem escape (a b c : ℕ) (ha : a+b ≤ 8) (hb : a+c ≤ 8) (hc : b+c ≤ 8) :
    a+b+c ≤ 12 ∧ (a+b+c = 12 → a = 4 ∧ b = 4 ∧ c = 4) := by omega

theorem splitCost :
    (1:ℚ)/2 + 2*(5/28) = 6/7 ∧ (1-2*(5/28))*(1+2/(6:ℚ)) = 6/7 := by norm_num

theorem pairWeights (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    3 ≤ x^2 + y^2 + 1 / (x*y)^2 := by
  have h : 0 ≤ (x-y)^2*(x*y)^2 + (2*x*y+1)*(x*y-1)^2 := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < (x*y)^2 by positivity)
  rw [add_mul, div_mul_cancel₀ _ (by positivity : (x*y)^2 ≠ 0)]
  linarith only [h]

theorem pairVolume (u r : ℝ) (hu : 3 < u) (hr : r < 2) :
    r / (u*3) < 2/9 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem pairBudget :
    3/4 < (1:ℚ)-2*(1/16+4/81+1/625) ∧
    (1/4+2/9)/3 + 194/1000 < (3:ℚ)/4 ∧
    (1/2+2/9)/3 + 194/1000 < (3:ℚ)/4 := by norm_num

end RankSixBounds

#print axioms RankSixBounds.three
#print axioms RankSixBounds.localValues
#print axioms RankSixBounds.filterGain
#print axioms RankSixBounds.filterLoss
#print axioms RankSixBounds.optimal
#print axioms RankSixBounds.path
#print axioms RankSixBounds.moment
#print axioms RankSixBounds.constant
#print axioms RankSixBounds.threshold
#print axioms RankSixBounds.escape
#print axioms RankSixBounds.splitCost
#print axioms RankSixBounds.pairWeights
#print axioms RankSixBounds.pairVolume
#print axioms RankSixBounds.pairBudget
