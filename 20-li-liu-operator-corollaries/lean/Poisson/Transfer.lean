import Poisson.Matrix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Poisson.Transfer

/-- Combine a cap on each of the four states with the good-set probability. -/
theorem proportion (b G E V k d p q D err gain : ℝ)
    (hb : 0 < b) (hd : 0 ≤ d) (bound : gain ≤ D+d*q+err)
    (bad : b*(k*V+2*E-gain) ≤ G)
    (gap : G < b*(k*V+2*E-D-d*p-err)) : p < q := by
  by_contra! h
  have h' : k*V+2*E-D-d*p-err ≤ k*V+2*E-gain := by
    linarith only [bound,mul_le_mul_of_nonneg_left h hd]
  exact gap.not_ge ((mul_le_mul_of_nonneg_left h' hb.le).trans bad)

/-- The two events in a branch are disjoint. A residual coefficient
    can always be paid for by a positive diagonal. -/
theorem repair (x y z : ℝ) :
    z*x*y ≤ |z| * ((x^2+y^2)/2) := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg h (sq_nonneg (x-y))]
  · rw [abs_of_nonpos h]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x+y))]

theorem state (u g d a c : ℝ) (hg : g = 0 ∨ g = 1) :
    (1-g)*a+g*c+2*g*u^2 =
      a+d*g+g*(c-a+2*u^2-d) ∧
    0 ≤ g ∧ g ≤ 1 := by
  exact ⟨by ring,by rcases hg with rfl|rfl <;> norm_num⟩

theorem mixture (u w g d a b c e : ℝ) (hw : w^2 = 1) (hg : g = 0 ∨ g = 1) :
    let bad := (1+w)*a/2 + (1-w)*b/2
    let good := (1+w)*c/2 + (1-w)*e/2
    (1-g)*bad+g*good+(2*g+w/2)*u^2 =
      (a+b)/2 + w*(a-b+u^2)/2 + g*d +
      g*(1+w)/2*(c-a+2*u^2-d) + g*(1-w)/2*(e-b+2*u^2-d) ∧
      0 ≤ g*(1+w)/2 ∧ 0 ≤ g*(1-w)/2 ∧ g*(1+w)/2+g*(1-w)/2 ≤ 1 := by
  have pos : 0 ≤ g := by rcases hg with rfl|rfl <;> norm_num
  have hi : g ≤ 1 := by rcases hg with rfl|rfl <;> norm_num
  dsimp
  exact ⟨by ring,div_nonneg (mul_nonneg pos (by nlinarith [sq_nonneg (1+w)])) (by norm_num),
    div_nonneg (mul_nonneg pos (by nlinarith [sq_nonneg (1-w)])) (by norm_num),by linarith⟩

theorem subtractGram (L M P X : ℝ) (h : 4*L-2*M ≤ 2*(P-X)) :
    X ≤ P-(2*L-M) := by linarith only [h]

#print axioms proportion
#print axioms repair
#print axioms state
#print axioms mixture
#print axioms subtractGram
end Poisson.Transfer
