import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace ShiftDiskBranches

variable {K E : Type*} [Field K] [Field E] (φ : K →+* E)

/-- Divide the update of a surviving successor by its nonzero edge weight.
Two labels whose difference is nonconstant cannot both kill that successor. -/
theorem oneForbidden {x y c : E} (h : ∀ a : K, x-y ≠ φ a)
    {u v : K} (hx : c+x = φ u) (hy : c+y = φ v) : False := by
  apply h (u-v)
  rw [map_sub]
  linear_combination hx - hy

theorem forcedUpdate {x c a e : E} (h : c + a * (-x) = e) :
    c + a * x = 2 * a * x + e := by
  linear_combination h

/-- No quadratic relation over the constants is needed beyond degree two. -/
def IndependentSquare (x : E) : Prop :=
  ∀ p q r : K, φ p * x^2 + φ q * x + φ r = 0 → p = 0 ∧ q = 0

/-- After a forced sign every outstanding input is affine in x. At the
next nonconstant square root y no sign can make a successor constant. -/
theorem nextRootFree {x y : E} (hx : IndependentSquare φ x)
    {a b c e f h : K} (ha : a ≠ 0) (hh : h ≠ 0)
    (hy : y^2 = φ a * x + φ b)
    (bad : φ c * x + φ e + φ h * (-y) = φ f) : False := by
  have hl : φ c * x + φ (e-f) = φ h * y := by
    rw [map_sub]
    linear_combination bad
  have hs : (φ c * x + φ (e-f))^2 = (φ h)^2 * (φ a * x + φ b) := by
    rw [hl, mul_pow, hy]
  rw [map_sub] at hs
  obtain ⟨hc, hq⟩ := hx (c^2) (c*(e-f)+c*(e-f)-h^2*a) ((e-f)^2-h^2*b) (by
    simp only [map_pow, map_mul, map_add, map_sub]
    linear_combination hs)
  have cz : c = 0 := by
    by_contra h
    exact pow_ne_zero 2 h hc
  apply (mul_ne_zero (pow_ne_zero 2 hh) ha)
  simpa only [cz, zero_mul, zero_add, zero_sub, neg_eq_zero] using hq

/-- Two distinct targets of a degree n polynomial in residual
characteristic zero cannot both have only multiple preimages. -/
theorem simplePreimage {n a b : ℕ} (hn : 0 < n)
    (ramification : (n-a)+(n-b) ≤ n-1)
    (first : 2*a ≤ n) (second : 2*b ≤ n) : False := by
  omega

theorem balancedCount (d b l : ℕ) :
    (d^l)^(b+1) = d^((b+1)*l) := by
  rw [← pow_mul, Nat.mul_comm l]

/-- The Gauss norm on a small ball costs at most the low-degree part
times the log inverse radius, plus the common digit bound. -/
theorem localMinorGain {C A p cost digits G : ℝ}
    (large : C+1 ≤ A) (hp : 0 < p)
    (small : 4*(cost+digits) ≤ p)
    (norm : p*A-cost ≤ G+digits) : p*C+p/2 < G := by
  have e := mul_le_mul_of_nonneg_left large hp.le
  linarith only [e, hp, small, norm]

/-- The logarithmic determinant estimates conflict when the balanced
column count pays for the height of the original evaluation matrix. -/
theorem replacement {R p C loss V : ℝ} (pay : 2*loss < p*R)
    (minor : -loss + R*(p*C+p/2) ≤ V) (values : V ≤ R*(p*C)) : False := by
  linarith only [pay, minor, values]

#print axioms oneForbidden
#print axioms forcedUpdate
#print axioms nextRootFree
#print axioms simplePreimage
#print axioms balancedCount
#print axioms localMinorGain
#print axioms replacement

end ShiftDiskBranches
