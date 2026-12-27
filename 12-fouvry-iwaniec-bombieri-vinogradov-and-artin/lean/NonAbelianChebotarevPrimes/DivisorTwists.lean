import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes.DivisorTwists

noncomputable def localTotal (l : ℝ) := 1 + l / (l-1)^2

noncomputable def conductorTail (l : ℝ) (e : ℕ) := l^2 / (l^e * (l-1)^2)

theorem geometricTail (l : ℝ) (hl : 1 < l) (e : ℕ) :
    conductorTail l e - conductorTail l (e+1) = l / (l^e * (l-1)) := by
  have : 0 < l := by linarith
  have : 0 < l - 1 := by linarith
  unfold conductorTail
  rw [pow_succ]
  field_simp
  ring

theorem deletedFactor (l : ℝ) (hl : 1 < l) :
    (localTotal l)⁻¹ = (l-1)^2 / (l^2-l+1) := by
  have hp : 0 < l - 1 := by linarith
  have hd : 0 < l^2-l+1 := by nlinarith
  have ha : 0 < localTotal l := by
    unfold localTotal
    have : 0 < l := by linarith
    positivity
  rw [inv_eq_one_div, div_eq_div_iff ha.ne' hd.ne']
  unfold localTotal
  field_simp
  ring

theorem ramifiedFactor (l : ℝ) (hl : 1 < l) (e : ℕ) :
    conductorTail l e / localTotal l = l^2 / (l^e * (l^2-l+1)) := by
  have : 0 < l := by linarith
  have : 0 < l - 1 := by linarith
  have : 0 < l^2-l+1 := by nlinarith
  rw [div_eq_mul_inv, deletedFactor l hl]
  unfold conductorTail
  field_simp

theorem sumChannels {α β : Type} (D : Finset α) (X : Finset β)
    (inc : α → β → ℝ) (wt : α → ℝ) (phase : β → ℝ) :
    ∑ d ∈ D, wt d * (∑ χ ∈ X, inc d χ * phase χ) =
      ∑ χ ∈ X, phase χ * ∑ d ∈ D, wt d * inc d χ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem cubicSplit :
    (1:ℝ)/6 * (1 + conductorTail 3 1 / localTotal 3) = 5/21 ∧
    (1:ℝ)/6 * (1 - conductorTail 3 1 / localTotal 3) = 2/21 := by
  norm_num [conductorTail, localTotal]

theorem quarticSplit :
    (1:ℝ)/8 * (1 + (conductorTail 2 2 + 2*conductorTail 2 3) / localTotal 2) = 5/24 := by
  norm_num [conductorTail, localTotal]

end NonAbelianChebotarevPrimes.DivisorTwists
