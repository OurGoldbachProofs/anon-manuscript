import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace SexticEnvelope
open Finset

-- A cubic lower support over the entire interval x > -1.
theorem lower (x : ℝ) (hx : 0 < 1+x) :
    1 - 4*x + 10*x^2 - 20*x^3 ≤ 1/(1+x)^4 := by
  rw [le_div_iff₀ (by positivity)]
  have h : 0 ≤ x^4*(20*(1+x)^3 + 10*(1+x)^2 + 4*(1+x) + 1) := by positivity
  linarith only [h]

-- Every shell is given the same probability normalization.
theorem weighted {ι : Type} (p x : ι → ℝ) (r t value : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 < 1+x i)
    (mass : HasSum p 1) (avg : HasSum (fun i => p i*x i) 0)
    (var : HasSum (fun i => p i*x i^2) (r/24))
    (third : HasSum (fun i => p i*x i^3) t)
    (cost : HasSum (fun i => p i*(1/(1+x i)^4)) value) :
    1+10*r/24-20*t ≤ value := by
  have hs := ((mass.sub (avg.mul_left 4)).add (var.mul_left 10)).sub (third.mul_left 20)
  have h : 1-4*0+10*(r/24)-20*t ≤ value := by
    refine hasSum_le (fun i => ?_) hs cost
    linarith only [mul_le_mul_of_nonneg_left (lower _ (hx i)) (hp i)]
  linarith

-- One-sided third moment from the maximum root length and the second moment.
theorem rootThird {ι : Type} (s : Finset ι) (x : ι → ℝ) (r : ℝ)
    (hn : s.card=72) (hu : ∀ i ∈ s, x i ≤ 2/25)
    (hz : ∑ i ∈ s, x i = 0) (hq : ∑ i ∈ s, x i^2 = 3*r) :
    (∑ i ∈ s, x i^3)/72 ≤ r/300-25*r^2/1152 := by
  have hh : 0 ≤ ∑ i ∈ s, ((-(x i)^3) + (2/25-25*r/24)*x i^2 +
      (r/12-(25*r/48)^2)*x i + (2/25)*(25*r/48)^2) := by
    refine sum_nonneg fun i hi => ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (hu i hi)) (sq_nonneg (x i+25*r/48))]
  simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum, hq, hz, sum_const,
    nsmul_eq_mul, hn, Nat.cast_ofNat] at hh
  linarith only [hh]

theorem rigidity (r t a b m v D : ℝ)
    (hr : 0 < r) (hs : r ≤ 21/200) (ht : -(3/10)*r ≤ t)
    (ha : 1/2 ≤ a) (hu : a ≤ 3/5) (hb : b ≤ r/300-25*r^2/1152)
    (hm : m=(1-a)*t/60 + a*b) (hv : 1+10*r/24-20*m ≤ v)
    (hd : D ≤ 1+r/3-2*t/9+r^2/3) : D+r/250 < v := by
  have e := mul_le_mul_of_nonneg_left hb (show 0 ≤ a by linarith)
  have f := mul_le_mul_of_nonneg_left ht (show 0 ≤ a/3-1/9 by linarith)
  have g := mul_le_mul_of_nonneg_right hu hr.le
  have u := mul_le_mul_of_nonneg_right ha (sq_nonneg r)
  have w := mul_le_mul_of_nonneg_right hs hr.le
  linarith only [hr,e,f,g,u,w,hm,hv,hd]

end SexticEnvelope

#print axioms SexticEnvelope.lower
#print axioms SexticEnvelope.weighted
#print axioms SexticEnvelope.rootThird
#print axioms SexticEnvelope.rigidity
