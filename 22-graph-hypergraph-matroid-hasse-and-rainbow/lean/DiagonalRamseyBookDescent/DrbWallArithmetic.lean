import Mathlib
import DiagonalRamseyBookDescent.DrbWallPolygon

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem wallLogWitness {x z : ℝ} (hx : 0 < x) (hz : z < 256)
    (h : 1 ≤ x * (1 - z/256)^256) : z ≤ Real.log x := by
  have hy : 0 < 1 - z/256 := by linarith
  have h1 := Real.log_nonneg h
  rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h1
  push_cast at h1
  linarith [Real.log_le_sub_one_of_pos hy]

theorem wallDensityCost {d ρ P : ℝ} (hd : 0 < d) (hr : 0 < ρ)
    (he : d ≤ Real.log ρ⁻¹) (hP : P ≤ Real.log (1-ρ)⁻¹) :
    P ≤ -Real.log (wallCut d) := by
  rw [Real.log_inv] at he hP
  have hexp := Real.exp_le_exp.mpr (show Real.log ρ ≤ -d by linarith)
  rw [Real.exp_log hr] at hexp
  have hpos : 0 < 1 - Real.exp (-d) := by
    have h := Real.exp_lt_exp.mpr (show -d < 0 by linarith)
    rw [Real.exp_zero] at h
    linarith
  unfold wallCut
  exact hP.trans (neg_le_neg (Real.log_le_log hpos (by linarith)))

theorem wallLogTangent {x a c : ℝ} (hx : 0 < x) (ha : 0 < a) (hc : c ≤ Real.log a) :
    c + 1 - a*x ≤ -Real.log x := by
  have h := Real.log_le_sub_one_of_pos (mul_pos ha hx)
  rw [Real.log_mul ha.ne' hx.ne'] at h
  linarith

noncomputable def wallCubicValue (r v : ℝ) : ℝ :=
  (1+r) * Real.log (1+r) - r * Real.log r + r * Real.exp (-r) * v

theorem wallCubicBound {r v a b c : ℝ} (hr : 0 < r) (hv : v ≤ 0)
    (ha : a ≤ Real.log (1+r)) (hb : b ≤ Real.log r⁻¹)
    (hc : c ≤ (1+r) * a + r * b + r * (1+r)⁻¹ * v) :
    c ≤ wallCubicValue r v := by
  rw [Real.log_inv] at hb
  have h := Real.add_one_le_exp r
  rw [add_comm] at h
  have he : Real.exp (-r) ≤ (1+r)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+r by linarith)
  have h2 := mul_le_mul_of_nonneg_left hb hr.le
  have h3 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left he hr.le) hv
  unfold wallCubicValue
  linarith only [h1, h2, h3, hc]

theorem wallTestFromSupport {f F D : ℝ → ℝ} {s t μ r c P : ℝ}
    (hs : 0 < s) (hμ : μ < 1) (hk : 0 ≤ 1-s*r) (hk1 : 1-s*r ≤ 1)
    (hf : c ≤ f r) (hp : P ≤ -Real.log (wallCut (D s)))
    (he : F t ≤ t * (-Real.log μ) + (1-s*r) * (-Real.log (1-μ)))
    (hc : (F s - s*c)*(1-μ) ≤ (1-s*r)*P) :
    wallTest f F D s t μ (1-s*r) := by
  refine ⟨hk, hk1, by linarith only [he], ?_⟩
  rw [show (1 - (1-s*r))/s = r by field_simp; ring, ← mul_div_assoc]
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hp hk)
  have h1 := (le_div_iff₀ (sub_pos.mpr hμ)).mpr hc'
  linarith only [h1, mul_le_mul_of_nonneg_left hf hs.le]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallLogWitness
#print axioms DiagonalRamseyBookDescent.wallDensityCost
#print axioms DiagonalRamseyBookDescent.wallLogTangent
#print axioms DiagonalRamseyBookDescent.wallCubicBound
#print axioms DiagonalRamseyBookDescent.wallTestFromSupport
