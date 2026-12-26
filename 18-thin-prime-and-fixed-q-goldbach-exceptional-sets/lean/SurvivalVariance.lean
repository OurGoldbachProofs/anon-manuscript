import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SurvivalVariance

theorem reflection_identity (a b m l : ℝ) :
    (1-l*a)*(1-l*b) =
      2*(1-l*m)^2 - ((1-l*a)^2+(1-l*b)^2)/2 +
      l^2*(a+b-2*m)^2/2 + 2*l*(1-l*m)*(2*m-a-b) := by ring

theorem one_sided_square {x y h c : ℝ} (hx : h ≤ x) (hy : h ≤ y)
    (hc : h ≤ c) :
    max 0 (x+h-2*c) ^ 2 + max 0 (y+h-2*c) ^ 2 ≤ (x+y-2*c)^2 := by
  rcases le_total 0 (x+h-2*c) with a|a <;>
    rcases le_total 0 (y+h-2*c) with b|b
  · rw [max_eq_right a, max_eq_right b]
    have h₁ := mul_nonneg a b
    have h₂ : (x+h-2*c + (y+h-2*c))^2 ≤ (x+y-2*c)^2 :=
      pow_le_pow_left₀ (add_nonneg a b) (by linarith) 2
    nlinarith only [h₁,h₂]
  · rw [max_eq_right a, max_eq_left b, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact pow_le_pow_left₀ a (by linarith) 2
  · rw [max_eq_left a, max_eq_right b, zero_pow (by decide : 2 ≠ 0), zero_add]
    exact pow_le_pow_left₀ b (by linarith) 2
  · rw [max_eq_left a, max_eq_left b, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact sq_nonneg _

theorem cap_chord {ι : Type} (s : Finset ι) (y w : ι → ℝ) (a x z : ℝ)
    (hm : ∑ i ∈ s, y i = x) (h : ∀ i ∈ s, a * w i ≤ y i * z) :
    a * ∑ i ∈ s, w i ≤ x * z := by
  rw [← hm, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem chord_gap (i t a b : ℝ) :
    (i+t)*((1-t)*a+t*b) - ((1-t)*i*a+t*(i+1)*b) =
      t*(1-t)*(a-b) := by ring

theorem mesh_allowance {a b u : ℝ} (h : 0 ≤ u) (hu : u ≤ 1) :
    4*(u*(1-u)*(a-b)) ≤ max 0 (a-b) := by
  rcases le_total a b with hle|hle
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg h (sub_nonneg.mpr hu)) (sub_nonpos.mpr hle)
    linarith [le_max_left (0 : ℝ) (a-b)]
  · have h₁ := mul_nonneg (sq_nonneg (2*u-1)) (sub_nonneg.mpr hle)
    linarith [le_max_right (0 : ℝ) (a-b)]

theorem sign_choice {k x lo hi : ℝ} (hl : lo ≤ x) (hu : x ≤ hi) :
    min (k*lo) (k*hi) ≤ k*x := by
  rcases le_total 0 k with hk|hk
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hk)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu hk)

end SurvivalVariance

#print axioms SurvivalVariance.reflection_identity
#print axioms SurvivalVariance.one_sided_square
#print axioms SurvivalVariance.cap_chord
#print axioms SurvivalVariance.chord_gap
#print axioms SurvivalVariance.mesh_allowance
#print axioms SurvivalVariance.sign_choice
