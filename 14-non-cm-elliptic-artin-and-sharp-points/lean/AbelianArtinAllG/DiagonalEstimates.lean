import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.DiagonalEstimates

def flagSave (g : ℚ) := 1/(2*g^2+g+2)

theorem flag_equilibrium {g : ℚ} (hg : 0 < g) :
    1/2 + (g^2+g/2)*flagSave g = 1-flagSave g := by
  unfold flagSave
  field_simp
  ring

theorem variable_branches {g : ℚ} (hg : 3 ≤ g) : flagSave g < g/2-1 := by
  unfold flagSave
  have h : 2 < 2*g^2+g+2 := by nlinarith
  have u : 1/(2*g^2+g+2) < (1:ℚ)/2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

theorem surface_constant : flagSave 2 = 1/12 ∧ (1:ℚ)/2+7/2*(1/9) = 8/9 := by
  norm_num [flagSave]

theorem residual_gain {g r : ℚ} (hg : 0 < g) (hr : 0 < r) :
    1-(g-1)*(1/g+2/r) = (r-2*g*(g-1))/(g*r) := by
  field_simp
  ring

theorem diagonal_power {g r : ℚ} (hg : 0 < g) (hr : 0 < r) :
    (g-1)*(1/g+2/r) < 1 ↔ 2*g*(g-1) < r := by
  rw [← sub_pos, residual_gain hg hr, div_pos_iff_of_pos_right (by positivity), sub_pos]

theorem quadratic_factor {p u v j : ℤ} (h : (u-1)*(v-1) = (j-2)*p) (hj : j = 2) :
    u = 1 ∨ v = 1 := by
  rw [hj, sub_self, zero_mul, mul_eq_zero] at h
  exact h.imp sub_eq_zero.mp sub_eq_zero.mp

end AbelianArtinAllG.DiagonalEstimates

#print axioms AbelianArtinAllG.DiagonalEstimates.flag_equilibrium
#print axioms AbelianArtinAllG.DiagonalEstimates.variable_branches
#print axioms AbelianArtinAllG.DiagonalEstimates.surface_constant
#print axioms AbelianArtinAllG.DiagonalEstimates.residual_gain
#print axioms AbelianArtinAllG.DiagonalEstimates.diagonal_power
#print axioms AbelianArtinAllG.DiagonalEstimates.quadratic_factor
