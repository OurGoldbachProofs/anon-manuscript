import CondensedFrontier.LowerThreshold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

def g : ℝ := 846584249 / 400000000
def base : ℝ := (g+1)*(g+4)
def total : ℝ := (g+4)^2
def target : ℝ := 8106715/1000000

def charge (e r s p : ℝ) : ℝ := 4 + 2*e + g*(r+s) + g^2*p

/-- First row dichotomy, also applied to the first column. -/
lemma fork {e c r : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c)
    (hu : 0 ≤ 4 + 2*c - r)
    (hf : (4-r)*r ≤ (4+2*e-r)*(4+2*c-r)) :
    r ≤ 2+e+4*c ∨ (3+2*c < r ∧ 4+2*c-r ≤ e+2*c) := by
  let u := 4+2*c-r
  change 0 ≤ u at hu
  have hi : (u-2*c)*(4+2*c-2*u) ≤ 2*e*u := by
    unfold u
    linarith only [hf]
  rcases lt_or_ge u 1 with ht|ht
  · right
    refine ⟨by unfold u at ht; linarith, ?_⟩
    by_contra! h
    have hh : 0 < u - 2*c := by unfold u; linarith
    have hd := mul_nonneg hh.le (show 0 ≤ 4+2*c-4*u by linarith)
    have he' : e < u - 2*c := by unfold u; linarith
    linarith only [hi,hd,mul_lt_mul_of_pos_right he' (by linarith : 0 < u)]
  · left
    by_contra! h
    have ha : c ≤ 1/2 := by unfold u at ht; linarith
    have hd := mul_nonneg hc (show 0 ≤ 5*u-4-2*c by linarith)
    have he' : e < 2-u-2*c := by unfold u; linarith
    linarith only [hi,hd,mul_lt_mul_of_pos_right he' (by linarith : 0 < u)]

lemma charge_ge {e r s p : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hp : 0 ≤ p) : 4 ≤ charge e r s p := by
  unfold charge g
  linarith only [he,hr,hs,hp]

lemma individual {e r s p c d f n : ℝ}
    (he : 0 ≤ e) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrc : r ≤ 4+c) (hsd : s ≤ 4+d)
    (hp : p ≤ 1+f) (hid : r*s = (4+2*e)*p)
    (h : e + g*(c+d) + g^2*f ≤ n) (hn : n ≤ 6) :
    charge e r s p ≤ base + (4+g)/2*n := by
  have he' : e ≤ 6 := by unfold g at h; linarith
  have ha : r+s ≤ 4+r*s/4+c+d := by
    rcases le_total r 4 with h₁|h₁
    · rcases le_total s 4 with h₂|h₂
      · linarith only [hc,hd,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
      · linarith only [hc,hsd,mul_nonneg hr (sub_nonneg.mpr h₂)]
    · linarith only [hd,hrc,mul_nonneg hs (sub_nonneg.mpr h₁)]
  rw [hid] at ha
  have hb : r+s ≤ 5+e/2+4*f+c+d := by
    linarith only [ha,mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 4+2*e),
      mul_le_mul_of_nonneg_right he' hf]
  unfold charge base g
  unfold g at h
  linarith only [h,hb,hp,hc,hd,hf]

def surplus (r e : ℝ) := max (r-2-e) 0

lemma surplus_pair {r t e k c h : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (h₁ : r ≤ 2+e+4*c) (h₂ : t ≤ 2+k+4*c)
    (hs : r+t+h = 4+2*c) :
    surplus r e + surplus t k ≤ 4*c := by
  unfold surplus
  simp only [max_def]
  split_ifs <;> linarith

lemma bilinear {e r s p : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hi : r*s = (4+2*e)*p) :
    (r+s-2-e-surplus r e-surplus s e)/2 ≤ p := by
  apply le_of_mul_le_mul_left _ (show 0 < 4+2*e by linarith)
  unfold surplus
  rcases le_total r (2+e) with h|h <;> rcases le_total s (2+e) with k|k
  · rw [max_eq_right (by linarith : r-2-e ≤ 0),max_eq_right (by linarith : s-2-e ≤ 0)]
    linarith only [hi,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [max_eq_right (by linarith : r-2-e ≤ 0),max_eq_left (by linarith : 0 ≤ s-2-e)]
    linarith only [hi,mul_nonneg hr (sub_nonneg.mpr k)]
  · rw [max_eq_left (by linarith : 0 ≤ r-2-e),max_eq_right (by linarith : s-2-e ≤ 0)]
    linarith only [hi,mul_nonneg hs (sub_nonneg.mpr h)]
  · rw [max_eq_left (by linarith : 0 ≤ r-2-e),max_eq_left (by linarith : 0 ≤ s-2-e)]
    linarith only [hi,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k),
      mul_nonneg (show 0 ≤ 2+e by linarith) (sub_nonneg.mpr h),
      mul_nonneg (show 0 ≤ 2+e by linarith) (sub_nonneg.mpr k)]

end CondensedFrontier.Lower
