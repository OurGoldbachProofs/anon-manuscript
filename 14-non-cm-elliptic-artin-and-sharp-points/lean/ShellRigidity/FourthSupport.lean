import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace FourthSupport
open Finset

theorem balance (k s : ℝ) (hk : 4 ≤ k) (hs : 7 ≤ s) :
    1-s*((s+k-1)/(2*s*(s+5*k-1))) = (s+9*k-1)/(2*(s+5*k-1)) ∧
    1/2+(4*k*s/(s+k-1))*((s+k-1)/(2*s*(s+5*k-1))) =
      (s+9*k-1)/(2*(s+5*k-1)) ∧
    1/2+2*k/(s+5*k-1) = (s+9*k-1)/(2*(s+5*k-1)) := by
  have hp : 0 < s := by linarith
  have ha : 0 < s+k-1 := by linarith
  have hb : 0 < s+5*k-1 := by linarith
  generalize hd : s+5*k-1 = d at hb ⊢
  generalize he : s+k-1 = y at ha ⊢
  repeat' constructor
  all_goals field_simp
  all_goals simp only [← hd, ← he]; ring

-- A prefix containing a higher-dimensional term has a smaller last prime.
theorem envelope (a b m u d l s : ℝ) (hs : 7 ≤ s) (hm : 0 ≤ m+u*d)
    (hslope : 0 ≤ d*s-m*l) (hk : 0 < s+u*l)
    (hl : s*a+l*b ≤ s) (hu : b ≤ u*a)
    (hC : (m+u*d)*(s+3) ≤ 16*(s+u*l)) :
    m*a+d*b ≤ 16*s/(s+3) := by
  have h₁ : (m*a+d*b)*(s+u*l) ≤ (m+u*d)*s := by
    linarith only [mul_le_mul_of_nonneg_left hl hm,
      mul_nonneg hslope (sub_nonneg.mpr hu)]
  rw [le_div_iff₀ (by linarith)]
  apply le_of_mul_le_mul_right _ hk
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ s+3 by linarith),
    mul_le_mul_of_nonneg_right hC (show 0 ≤ s by linarith)]

theorem highCut (s a b : ℝ) (hs : 7 ≤ s) (ha : 0 ≤ a)
    (h : a+12/7*b ≤ 1) : 9*a+19*b ≤ 16*s/(s+3) := by
  have hp : 9*a+19*b ≤ 56/5 := by linarith
  rw [le_div_iff₀ (by linarith)]
  linarith only [hs,mul_le_mul_of_nonneg_right hp (show 0 ≤ s+3 by linarith)]

theorem pivotCost (s b : ℝ) (hs : 7 ≤ s) (h : 16*s/(s+3) ≤ 14*b) :
    s ≤ (s+2)*b ∧ s ≤ (2*s-2)*b := by
  rw [div_le_iff₀ (by linarith)] at h
  have hb : 0 ≤ b := by by_contra! hn; nlinarith
  have hw : s ≤ (s+2)*b := by
    have hg : 14*b*(s+3) ≤ (140/9)*b*(s+2) := by nlinarith
    linarith
  exact ⟨hw,by nlinarith⟩

end FourthSupport

#print axioms FourthSupport.balance
#print axioms FourthSupport.envelope
#print axioms FourthSupport.highCut
#print axioms FourthSupport.pivotCost
