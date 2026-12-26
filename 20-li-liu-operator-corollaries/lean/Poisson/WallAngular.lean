import Poisson.Grid
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Grid

/-- Vertex lower bounds for a price affine in the marked jump and the
    quadratic power sum. The fourth vertex uses the tangent at half mass. -/
theorem vertex (x y j a b c l : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hj : y^2 ≤ j) (hk : j ≤ x^2)
    (h₀ : l ≤ a) (h₁ : l ≤ a+c*x^2) (h₂ : l ≤ a+b*x+c*x^2)
    (h₃ : l ≤ a+b*(x/2)) : l ≤ a+b*y+c*j := by
  have H : 2*x*y ≤ x^2+j := by nlinarith only [hj,sq_nonneg (x-y)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  by_cases h : 0 ≤ b
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h₀),
      mul_nonneg ((sq_nonneg y).trans hj) (sub_nonneg.mpr h₁),
      mul_nonneg (sq_nonneg x) (mul_nonneg h hy)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h₃),
      mul_nonneg ((sq_nonneg y).trans hj) (sub_nonneg.mpr h₂),
      mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (mul_nonneg hx.le (sub_nonneg.mpr H))]

theorem deletion {ι : Type} [Fintype ι] (y : ι → ℝ) (s j m a b : ℝ)
    (hs : ∑ i, y i = s) (hj : ∑ i, (y i)^2 = j) :
    ∑ i, y i*(m+a*y i+b*j) = s*m+(a+s*b)*j := by
  simp_rw [show ∀ i, y i*(m+a*y i+b*j) = y i*(m+b*j)+(y i)^2*a from fun _ => by ring]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs, hj]
  ring

theorem interpolate (f₀ f₁ u : ℝ) (h₀ : 0 ≤ f₀) (h₁ : 0 ≤ f₁)
    (hu : 0 ≤ u) (hv : u ≤ 1) : 0 ≤ (1-u)*f₀+u*f₁ :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hv) h₀) (mul_nonneg hu h₁)

def angular (L low τ d k : ℚ) (dual : Bool) (lam x h : ℚ)
    (p₀ p₁ p₂ p₃ bands cells full : List Cell) : Bool :=
  check L low τ d k dual lam x h p₀ bands cells &&
    [p₁,p₂,p₃].all (fun ps => cover 0 1 ps && ps.all above) &&
    check L low τ d k dual lam x h p₀ bands full

#print axioms vertex
#print axioms deletion
#print axioms interpolate
end Poisson.Grid
