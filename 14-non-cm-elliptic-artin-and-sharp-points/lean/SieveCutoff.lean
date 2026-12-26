import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace SieveCutoff

-- Costs include the prime sum in the last block. Units are log T.
theorem expensive (s a b : ℝ) (hs : 7 ≤ s) (hab : b ≤ a)
    (h : a*s+b ≤ s) : 4*a+4*b ≤ 8*s/(s+1) := by
  rw [le_div_iff₀ (by linarith)]
  linarith only [h,mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ s-1 by linarith)]

theorem coarse (s a b : ℝ) (hs : 7 ≤ s) (ha : a ≤ 1) (hb : b ≤ 1) :
    4*a+3*b ≤ 8*s/(s+1) := by
  have hk : 7 ≤ 8*s/(s+1) := by rw [le_div_iff₀ (by linarith)]; linarith
  linarith

theorem higher (s a b : ℝ) (hs : 7 ≤ s) (ha : 0 ≤ a)
    (h : a+b ≤ 1) : 4*a+7*b ≤ 8*s/(s+1) := by
  linarith only [coarse s 1 1 hs le_rfl le_rfl,h,ha]

theorem switchPoint (s : ℝ) (hs : 7 ≤ s) :
    s*(s/(s+1))+s/(s+1) = s ∧ 8*(s/(s+1)) = 8*s/(s+1) := by
  constructor <;> field_simp

noncomputable def pairScale (s : ℝ) := 1/(2*(s+9))
noncomputable def left (s : ℝ) := (s+1)/(2*s*(s+9))
noncomputable def right (s : ℝ) := 1/(s+9)
noncomputable def floorExp (s : ℝ) := (s+17)/(2*(s+9))

theorem aliases (s : ℝ) (hs : 7 ≤ s) :
    floorExp s = 1-s*left s ∧
    floorExp s = 1/2+(8*s/(s+1))*left s ∧
    floorExp s = 1/2+4*right s ∧
    floorExp s = 1-(s+1)*pairScale s ∧ (s+9)*pairScale s = 1/2 := by
  unfold floorExp left right pairScale
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem inside (s : ℝ) (hs : 7 ≤ s) :
    1/(2*(s+8)) < left s ∧ left s < right s ∧ right s < 1/(s+8) := by
  unfold left right
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith

theorem curve (s z : ℝ) (hs : 7 ≤ s) :
    max (1-s*z) (max (floorExp s) (1/2+4*z)) =
      if z ≤ left s then 1-s*z else if z ≤ right s then floorExp s else 1/2+4*z := by
  have hr := (inside s hs).2.1
  obtain ⟨a,_,b,_⟩ := aliases s hs
  split
  next h =>
    exact max_eq_left (max_le (by nlinarith) (by nlinarith))
  next h =>
    rw [max_eq_right (le_trans (show 1-s*z ≤ floorExp s by nlinarith) (le_max_left _ _))]
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)

theorem upperBalance (s z : ℝ) (hs : 7 ≤ s)
    (h : z ≤ 1/(s+8)) (hz : 0 ≤ z) : 5*z < 1/2 := by
  rw [le_div_iff₀ (by linarith)] at h
  nlinarith

-- A fiber of mean m requires at least 1-m total oscillatory mass.
theorem majorant (q m c : ℝ) (hq : 2 ≤ q) (h : m ≤ 1/2)
    (hf : (q^4-1)*(1-m) ≤ (q-1)*c) :
    (q^3+q^2+q+1)/2 ≤ c := by
  apply le_of_mul_le_mul_left _ (show 0 < q-1 by linarith)
  have hq' : 1 ≤ q^4 := one_le_pow₀ (by linarith)
  linarith only [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr h),hf]

theorem linePrice (q : ℝ) (h : 1 < q) :
    (q^4-1)/(q-1) = q^3+q^2+q+1 := by
  rw [div_eq_iff (by linarith : q-1 ≠ 0)]
  ring

theorem twoEvents (r u v : ℝ) (h : 0 ≤ u) (g : u ≤ v)
    (k : v ≤ 1/2) (hr : 0 ≤ r) :
    r*u/2 ≤ r*(min u v-u*v) := by
  rw [min_eq_left g]
  nlinarith only [mul_nonneg hr (mul_nonneg h (sub_nonneg.mpr k))]

theorem exponents :
    floorExp 8 = 25/34 ∧ floorExp 9 = 13/18 ∧
    floorExp 10 = 27/38 ∧ floorExp 12 = 29/42 := by norm_num [floorExp]

end SieveCutoff

#print axioms SieveCutoff.expensive
#print axioms SieveCutoff.coarse
#print axioms SieveCutoff.higher
#print axioms SieveCutoff.switchPoint
#print axioms SieveCutoff.aliases
#print axioms SieveCutoff.inside
#print axioms SieveCutoff.curve
#print axioms SieveCutoff.upperBalance
#print axioms SieveCutoff.majorant
#print axioms SieveCutoff.linePrice
#print axioms SieveCutoff.twoEvents
#print axioms SieveCutoff.exponents
