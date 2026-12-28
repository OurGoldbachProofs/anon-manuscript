module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

/-- Even allowing arbitrary fixed real powers, a polylogarithmic box cannot
contain a positive delta satisfying P delta = 4 b c - b - c. -/
theorem smallBox (A : ℝ) :
    ∀ᶠ P : ℝ in Filter.atTop, ∀ b c δ : ℝ, 0 ≤ b → 0 ≤ c → 1 ≤ δ →
    b ≤ Real.log P ^ A → c ≤ Real.log P ^ A → P*δ + b + c ≠ 4*b*c := by
  have t := (isLittleO_log_rpow_rpow_atTop (A+A) (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [t, Filter.eventually_gt_atTop (1:ℝ)] with P u hp
  have pl := Real.log_pos hp
  have pp : 0 < P := by linarith only [hp]
  simp only [Real.rpow_one,Real.norm_of_nonneg pp.le,
    Real.rpow_add pl, Real.norm_of_nonneg (mul_self_nonneg (Real.log P ^ A))] at u
  intro b c δ hb hc hd h1 h2 eq
  have w := mul_le_mul h1 h2 hc (hb.trans h1)
  nlinarith only [u,w,hb,hc,eq,pp,mul_le_mul_of_nonneg_left hd pp.le]

end Ese
