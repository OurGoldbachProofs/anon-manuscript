import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HighLayer

theorem rank_cost {r x k F : ℝ} (lo : 282/1000 ≤ r) (hi : r ≤ 49/100)
    (peak : x ≤ 1/100) (grid : 3-x ≤ 2*(2-2*r)+k)
    (ranks : k ≤ 6*r-2 ∨ 2*F ≥ 2*r+k ∨ F ≥ 2*r-x ∨ 3*F ≥ 1) :
    1/3 ≤ F := by
  rcases ranks with a | a | a | a <;> linarith

theorem held_moment {rho : ℝ} (hr : rho ≤ 76636/1000000) :
    3/2 - 2/3*(1-2/(202/100)) + 2/(202/100)*(rho-1) < 57919/100000 := by
  linarith

theorem two_vectors {c d l u : ℝ}
    (h₁ : d < 2*c) (h₂ : u < 2*l) (hd : 0 < d) (hu : 0 < u) :
    0 < c*u + d*l - d*u := by
  linarith [mul_lt_mul_of_pos_right h₁ hu, mul_lt_mul_of_pos_left h₂ hd]

theorem support_bound {m a t M A c₁ c₂ c₃ B : ℝ}
    (h : m+a+t = B) (hm : m ≤ M) (ha : a ≤ A)
    (h₁ : c₃ ≤ c₁) (h₂ : c₃ ≤ c₂) :
    m*c₁ + a*c₂ + t*c₃ ≤ B*c₃ + (c₁-c₃)*M + (c₂-c₃)*A := by
  rw [← h]
  nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h₂)]

theorem denominator_layer {k g t : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 500)
    (gu : g ≤ 79218/1000000)
    (ht : 1 ≤ 2*(k+1)*t) : 1-(k+1-2*k*g)*t < 57919/100000 := by
  have hpos : 0 ≤ k+1-2*k*g := by nlinarith
  have h : (57919/100000-(1-(k+1-2*k*g)*t))*(2*(k+1)) > 0 := by
    nlinarith [mul_le_mul_of_nonneg_right ht hpos,
      mul_le_mul_of_nonneg_left gu (show 0 ≤ k by linarith)]
  by_contra! hbad
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hbad) (show (0:ℝ) ≤ 2*(k+1) by linarith))) h

end HighLayer

#print axioms HighLayer.rank_cost
#print axioms HighLayer.held_moment
#print axioms HighLayer.two_vectors
#print axioms HighLayer.support_bound
#print axioms HighLayer.denominator_layer
