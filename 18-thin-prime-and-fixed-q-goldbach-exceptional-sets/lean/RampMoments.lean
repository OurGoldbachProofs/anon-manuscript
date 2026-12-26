import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RampMoments

theorem affine_three {x y z a : ℝ} (h : x+y+z=1) (ha : 3*a<1) :
    (x-a)/(1-3*a)+(y-a)/(1-3*a)+(z-a)/(1-3*a) = 1 := by
  rw [← add_div, ← add_div]
  apply (div_eq_iff (by linarith : 1-3*a ≠ 0)).2
  linarith

theorem clipped_loss {x y z : ℝ} (h : x+y+z=1) :
    1-min 1 x-min 1 y-min 1 z =
    max 0 (x-1)+max 0 (y-1)+max 0 (z-1) := by
  have aux (r : ℝ) : min 1 r + max 0 (r-1) = r := by
    rcases le_total 1 r with hr|hr
    · rw [min_eq_left hr, max_eq_right (by linarith : 0 ≤ r-1)]
      ring
    · rw [min_eq_right hr, max_eq_left (by linarith : r-1 ≤ 0)]
      ring
  linarith [aux x, aux y, aux z]

theorem energy_envelope {m a t B M A T u v : ℝ}
    (h : m+a+t=B) (hm : m ≤ u) (ha : a ≤ v) (hM : T ≤ M) (hA : T ≤ A) :
    M*m+A*a+T*t ≤ B*T+(M-T)*u+(A-T)*v := by
  rw [← h]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hm),
    mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr ha)]

theorem odd_guard {p t d : ℝ} (h : p+2*t<d) (ht : 0 ≤ t) : p+t<d := by linarith

theorem leaf_sign {k : ℕ} (h : Even k) :
    (-1 : ℤ)^(k+1) = -1 := by rw [pow_succ, h.neg_one_pow, one_mul]

end RampMoments

#print axioms RampMoments.affine_three
#print axioms RampMoments.clipped_loss
#print axioms RampMoments.energy_envelope
#print axioms RampMoments.odd_guard
#print axioms RampMoments.leaf_sign
