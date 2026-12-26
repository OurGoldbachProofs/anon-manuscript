import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DigitFrame

open scoped RealInnerProductSpace

theorem cross_bound {k t : ℝ} (h : |t| ≤ k) (a b : ℝ) :
    2*a*b*t ≤ k*(a^2+b^2) := by
  rw [abs_le] at h
  linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg (a+b)),
    mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg (a-b))]

/-- Rotate the two tested characters separately before taking real inner products. -/
theorem gram_two {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u v : E) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {k : ℝ} (h : |⟪u, v⟫| ≤ k) :
    ⟪x,u⟫^2 + ⟪x,v⟫^2 ≤ 1+k := by
  let a := ⟪x,u⟫
  let b := ⟪x,v⟫
  let w := a • u + b • v
  have hs : a^2 + b^2 = ⟪x,w⟫ := by
    simp only [w, inner_add_right, real_inner_smul_right, a, b, sq]
  have hn : ‖w‖^2 ≤ (1+k)*(a^2+b^2) := by
    simp only [w, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu, hv, mul_one,
      sq_abs, real_inner_smul_left, real_inner_smul_right]
    linarith only [cross_bound h a b]
  have hh : a^2+b^2 ≤ ‖w‖ := by
    rw [hs]
    simpa only [hx, one_mul] using real_inner_le_norm x w
  have nn : 0 ≤ a^2+b^2 := by positivity
  have sqb := (pow_le_pow_left₀ nn hh 2).trans hn
  change a^2+b^2 ≤ 1+k
  by_contra! hg
  have nk := (abs_nonneg _).trans h
  have hp : 0 < a^2+b^2 := by linarith
  linarith only [sqb, mul_pos hp (sub_pos.mpr hg)]

theorem balance_loss {h D J η : ℝ} (hh : 0 < h) (he : η = (D+J)/(h+2)) :
    D-2*η = h*η-J ∧ h*η-J = (h*D-2*J)/(h+2) := by
  have hn : 0 < h+2 := by linarith
  rw [he]
  constructor <;> field_simp <;> ring

theorem unequal_window {a c k h l v d m : ℝ}
    (hh : d ≤ h) (hm : m*v+2*h < l-(a-c)-k+h)
    (hr : m ≥ 1) (hv : 0 < v) :
    v+2*d < l-(a-c)-k+d := by
  nlinarith

theorem end_gate {n t x e c : ℝ} (ht : t < 1/3)
    (hx : x < 1/6) (he : 2 < 7*e) (hq : 0 ≤ c)
    (h : 2 ≤ n) (hs : n*e/2+c*e ≤ 1) (whole : 1 ≤ n*x+c*t) :
    6 < n+2*c ∧ n+2*c < 7 := by
  constructor
  · nlinarith only [whole, mul_lt_mul_of_pos_left hx (show 0 < n by linarith),
      mul_le_mul_of_nonneg_left ht.le hq]
  · nlinarith only [hs, mul_lt_mul_of_pos_left he (show 0 < n+2*c by linarith)]

end DigitFrame

#print axioms DigitFrame.cross_bound
#print axioms DigitFrame.gram_two
#print axioms DigitFrame.balance_loss
#print axioms DigitFrame.unequal_window
#print axioms DigitFrame.end_gate
