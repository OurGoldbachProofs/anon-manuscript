import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.DimensionBalance

/-- Denominator in the two balanced errors. -/
def weight (g r : ℚ) : ℚ := (2*g^2+1)*r+2*g

def cost (g : ℚ) : ℚ := 2*g*(4*g^2-1)

def cut (g r : ℚ) : ℚ := g*(r+4*g)/(2*weight g r)

def gain (g r : ℚ) : ℚ := (r-cost g)/(2*weight g r)

theorem weight_pos {g r : ℚ} (hg : 0 < g) (hr : 0 < r) : 0 < weight g r := by
  unfold weight
  positivity

theorem strict {g r : ℚ} (hg : 0 < g) (hr : 0 < r) :
    0 < gain g r ↔ cost g < r := by
  have h := weight_pos hg hr
  rw [gain, div_pos_iff_of_pos_right (by positivity : 0 < 2 * weight g r), sub_pos]

theorem line_balance {g r : ℚ} (hg : 0 < g) (hr : 0 < r) :
    1/2 + 2*g*cut g r = 1-gain g r := by
  have h := weight_pos hg hr
  unfold cut gain
  field_simp
  unfold weight cost
  ring

theorem height_balance {g r : ℚ} (hg : 0 < g) (hr : 0 < r) :
    (g-cut g r)*(1/g+2/r) = 1-gain g r := by
  have h := weight_pos hg hr
  unfold cut gain
  field_simp
  unfold weight cost
  ring

theorem overlap {g r : ℚ} (hg : 0 < g) (hr : 0 < r) :
    (g-1/(4*g))*(1/g+2/r) < 1 ↔ cost g < r := by
  field_simp
  unfold cost
  constructor <;> intro h <;> linarith

theorem critical_moment {g : ℚ} (hg : 1 ≤ g) :
    1/g + 2/cost g = 4*g/(4*g^2-1) := by
  have h : 0 < 4*g^2-1 := by nlinarith
  have gp : 0 < g := by linarith
  have hh : g^2*4-1 ≠ 0 := by linarith
  unfold cost
  field_simp [hh, h.ne']
  ring

theorem critical_weights (g : ℚ) :
    2 * (2*g) * (4*g^2-1) = (4*g^2-1)*(4*g) ∧
    2 + (4*g^2-1) = 4*g^2+1 := by constructor <;> ring

theorem torsion_exponent {g : ℚ} (hg : 1 ≤ g) :
    (2/cost g)*((4*g^2-1)/(4*g^2+1)) = 1/(g*(4*g^2+1)) := by
  have h : 0 < 4*g^2-1 := by nlinarith
  have gp : 0 < g := by linarith
  have hh : g^2*4-1 ≠ 0 := by linarith
  unfold cost
  field_simp [hh, h.ne']

theorem critical_cases :
    cost 1 = 6 ∧ cost 2 = 60 ∧ cost 3 = 210 ∧ cost 4 = 504 := by
  norm_num [cost]

theorem strict_cases :
    gain 1 7 = 1/46 ∧ gain 2 61 = 1/1106 ∧ gain 3 211 = 1/8030 ∧
    gain 4 505 = 1/33346 := by norm_num [cost, gain, weight]

theorem optimal_cut {g r z a : ℚ} (hg : 0 < g) (hr : 0 < r)
    (hs : 1/2 + 2*g*z ≤ a) (ht : (g-z)*(1/g+2/r) ≤ a) :
    1-gain g r ≤ a := by
  rcases le_total (cut g r) z with h|h
  · rw [← line_balance hg hr]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _) hs
  · rw [← height_balance hg hr]
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h g) (by positivity)) ht

end AbelianArtinAllG.DimensionBalance

#print axioms AbelianArtinAllG.DimensionBalance.weight_pos
#print axioms AbelianArtinAllG.DimensionBalance.strict
#print axioms AbelianArtinAllG.DimensionBalance.line_balance
#print axioms AbelianArtinAllG.DimensionBalance.height_balance
#print axioms AbelianArtinAllG.DimensionBalance.overlap
#print axioms AbelianArtinAllG.DimensionBalance.critical_moment
#print axioms AbelianArtinAllG.DimensionBalance.critical_weights
#print axioms AbelianArtinAllG.DimensionBalance.torsion_exponent
#print axioms AbelianArtinAllG.DimensionBalance.critical_cases
#print axioms AbelianArtinAllG.DimensionBalance.strict_cases
#print axioms AbelianArtinAllG.DimensionBalance.optimal_cut
