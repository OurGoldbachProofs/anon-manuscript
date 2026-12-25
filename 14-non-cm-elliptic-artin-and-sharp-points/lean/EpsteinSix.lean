import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace EpsteinSix

-- D₅ invariant quartics in five coordinates and one orthogonal coordinate.
-- Reflection in (1,1,1,1,1,√3)/2, evaluated at three integral test vectors.
theorem invariantQuartic (a b c d : ℝ)
    (h₁ : 171*a-42*b-39*c-9*d = 0)
    (h₂ : -405*a-810*b-135*c+2295*d = 0)
    (h₃ : 432*a+96*b-240*c-144*d = 0) :
    b = 2*a ∧ c = 2*a ∧ d = a := by
  constructor
  · linarith
  constructor <;> linarith

theorem fourthMoment (a n : ℝ) (tr : 6*a+30*(a/3)=n) :
    a = n/16 ∧ a/3 = n/48 := by constructor <;> linarith

-- The affine second derivative plus the acceleration of the determinant constraint.
theorem constrained (e tr h : ℝ) :
    20*(e/48)*(tr^2+2*h) - 4*(e/6)*h = 5*e/12*tr^2 + e/6*h := by ring

theorem tangent (e : ℝ) (v : Fin 20 → ℝ) (he : 0 < e) (hv : v ≠ 0) :
    0 < e/6 * ∑ i, v i ^ 2 := by
  apply mul_pos (by positivity)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

theorem eigenvalues (e d : ℚ)
    (he : 1529357004979 < 10^11*e ∧ 10^11*e < 1529357004980)
    (hd : 1534733990344 < 10^11*d ∧ 10^11*d < 1534733990345) :
    254892834163 < 10^11*(e/6) ∧ 10^11*(e/6) < 254892834164 ∧
    255788998390 < 10^11*(d/6) ∧ 10^11*(d/6) < 255788998391 := by
  obtain ⟨a,b⟩ := he
  obtain ⟨c,f⟩ := hd
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem ranks : (6*7/2 : ℕ) = 21 ∧ 21 - (1 : ℕ) = 20 ∧
    20*2*6 > 4*48 ∧ 20*2*6 - 4*48 = (48 : ℕ) := by decide +kernel

end EpsteinSix

#print axioms EpsteinSix.invariantQuartic
#print axioms EpsteinSix.fourthMoment
#print axioms EpsteinSix.constrained
#print axioms EpsteinSix.tangent
#print axioms EpsteinSix.eigenvalues
#print axioms EpsteinSix.ranks
