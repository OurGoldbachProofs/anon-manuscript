import VizingCartesianDominationSystems.VcdImprovement
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

noncomputable def steinerConstant : ℝ := (5 + Real.sqrt 73) / 24

theorem radical : Real.sqrt 73 * Real.sqrt 73 = 73 :=
  Real.mul_self_sqrt (by norm_num)

theorem sqrt_band : 8 ≤ Real.sqrt 73 ∧ Real.sqrt 73 ≤ 9 := by
  constructor <;> nlinarith [radical,Real.sqrt_nonneg 73]

theorem steiner_equation : 12 * steinerConstant^2 - 5 * steinerConstant - 1 = 0 := by
  unfold steinerConstant
  nlinarith only [radical]

theorem steiner_between : 1 / 2 < steinerConstant ∧ steinerConstant < 2 / 3 := by
  unfold steinerConstant
  constructor <;> linarith [sqrt_band.1,sqrt_band.2]

variable {V W : Type*} [Fintype V] [Fintype W]

theorem steiner (G : SimpleGraph V) (H : SimpleGraph W) :
    steinerConstant * gamma G * gamma H ≤ (gamma (G.boxProd H) : ℝ) := by
  have h : (2 : ℝ) * gamma G * gamma H ≤ 3 * (gamma (G.boxProd H) : ℝ) := by
    exact_mod_cast aliabadi_krop G H
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right steiner_between.2.le
    (Nat.cast_nonneg (α := ℝ) (gamma G))) (Nat.cast_nonneg (gamma H))
  linarith only [h,hi]

end VizingCartesianDominationSystems
