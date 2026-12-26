import Poisson.Transfer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Poisson.Events.Blend

/-- The sign correction for a convex combination is charged only on the difference. -/
theorem charge (g w η u v t : ℝ) (hg : 0 ≤ g) (hw : 0 ≤ w/2 + η)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (2*g+w/2)*(t*u+(1-t)*v)^2 ≤
      t*((2*g+w/2)*u^2)+(1-t)*((2*g+w/2)*v^2)+η*t*(1-t)*(u-v)^2 := by
  have hn : 0 ≤ 2*g+w/2+η := by linarith only [hg,hw]
  have h := mul_nonneg (mul_nonneg hn (mul_nonneg ht (sub_nonneg.mpr hu))) (sq_nonneg (u-v))
  linarith only [h]

def interpolate (t x y diff : ℝ) := t*x+(1-t)*y-t*(1-t)*diff

/-- Combining the two state inequalities pays the full cross term of the actual kernels. -/
theorem gain (b k η t G₁ G₂ Gd V₁ V₂ Vd E₁ E₂ Ed c₁ c₂ h : ℝ)
    (hb : 0 < b)
    (hc : h ≤ t*c₁+(1-t)*c₂+η*t*(1-t)*Vd) :
    t*(b*(k*V₁+2*E₁-c₁)-G₁)+(1-t)*(b*(k*V₂+2*E₂-c₂)-G₂)
       +t*(1-t)*(Gd-b*((k+η)*Vd+2*Ed)) ≤
      b*(k*interpolate t V₁ V₂ Vd+2*interpolate t E₁ E₂ Ed-h)-
        interpolate t G₁ G₂ Gd := by
  unfold interpolate
  linarith only [mul_le_mul_of_nonneg_left hc hb.le]

theorem budgets :
    (2:ℚ)+1/2=5/2 ∧ (5/2:ℚ)+0=5/2 ∧ (-1:ℚ)/2+1/2=0 ∧ (0:ℚ)/2+0=0 :=
  by decide +kernel

#print axioms charge
#print axioms gain
#print axioms budgets
end Poisson.Events.Blend
