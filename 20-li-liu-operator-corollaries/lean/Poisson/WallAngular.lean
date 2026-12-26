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

/-- Ground state on the half interval and the cleared square identity. -/
theorem ground (t U V : ℝ) :
    let w := t*(1-t)
    let f := w*(1-2*t)
    let d := 1-6*t+6*t^2
    let dd := -6+12*t
    w*(V*f-U*d)^2 + w*(2*U*V*d*f+U^2*(dd*f-d^2)) =
      (w*V^2-6*U^2)*f^2 := by
  dsimp
  ring

theorem projectionCost (v m l p : ℝ) (hm : m ≤ v/12) (hp : 1/l ≤ p) :
    m*p + (v/4-m)*(1/l) ≤ v*(2/l+p)/12 := by
  rw [show 2/l = 2*(1/l) by ring]
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hp)]

/-- Square left after charging only the centered true solution. -/
theorem centeredSquare (r R e c u : ℝ) :
    R*r*(u-e*c)^2 = R*r*u^2-2*R*r*c*u*e+R*r*(c*e)^2 := by ring

/-- Difference numerator for two nested narrow windows. -/
theorem narrowDifference (s a b z m L : ℝ) :
    (b-s)*(L-z*a-(m-z)*s)-(a-s)*(L-z*b-(m-z)*s) = (b-a)*(L-m*s) := by ring

#print axioms centeredSquare
#print axioms narrowDifference

def improved (L low τ d k : ℚ) (dual : Bool) (lam x h : ℚ)
    (prices bands cells : List Cell) : Bool :=
  let A := h-1
  let m : ℚ := 77/50
  let z : ℚ := if k = 2 then 9/4 else if dual then 1+1/(2*m) else 1367/1000
  let ρ := 1/(low-1/2)
  let fee := (1+1/d)*ρ
  let reserve := L-(2/L+(1+d)*ρ)/12
  let R := L-(2/L+ρ)/12
  let cap : ℚ := if k = 2 then 9/2 else 9/4
  let width := low-1/(4*low)
  let credit := 1/2 < R ∧ R*τ < (R-1/2)^2 ∧ max 1 (cap/(2*low)) ≤ width
  let charge := fun b => (h-b)*L ≤ 4*τ*(L-z*b)*(L-z*A)
  decide (1/2 < low ∧ low ≤ L ∧ 0 < d ∧ 0 ≤ τ ∧ 0 < reserve ∧ 0 < fee ∧
    1/L ≤ (1+d)*ρ ∧ 1 < L ∧ L+2/10^9 < lam ∧ x = 1/(2*(lam-1)) ∧
    h = max 1 (2-1/x) ∧ 1 ≤ h ∧ h < 3/2 ∧ z*h/2 < L ∧
    (if k = 2 then h = 1 ∧ dual = false ∧ credit ∧ charge A ∧ charge (h/2) else
      k = 1 ∧ (if dual then credit ∧ m > z ∧ L > m*h/2 ∧
        2*(m-z)*L < m*(L-z*h/2-(m-z)*A) ∧ charge A ∧ charge (h/2) else True))) &&
  cover 0 1 prices && cover A (h/2) bands && cover 0 1 cells &&
  prices.all above && bands.all above && cells.all (budget fee reserve)

def angular (L low τ d k : ℚ) (dual : Bool) (lam x h : ℚ)
    (p₀ p₁ p₂ p₃ bands cells full : List Cell) : Bool :=
  improved L low τ d k dual lam x h p₀ bands cells &&
    [p₁,p₂,p₃].all (fun ps => cover 0 1 ps && ps.all above) &&
    improved L low τ d k dual lam x h p₀ bands full

#print axioms ground
#print axioms projectionCost
#print axioms vertex
#print axioms deletion
#print axioms interpolate
end Poisson.Grid
