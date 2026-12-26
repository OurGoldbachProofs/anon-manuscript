import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClippedTags

/-- Nonnegative jumps and their indicators in a fixed order. -/
structure Jump where
  amount : ℝ
  active : Bool
  nonneg : 0 ≤ amount

noncomputable def value (c : ℝ) : List Jump → ℝ
  | [] => c
  | j :: js => value (if j.active then c + j.amount else c) js

/-- Cost of the affine extension on the ordered chain of vertices. -/
noncomputable def fee (c : ℝ) : List Jump → ℝ
  | [] => 0
  | j :: js =>
    (if j.active then max (c + j.amount) 0 - max c 0 else 0) +
      fee (c + j.amount) js

theorem fee_nonneg (c : ℝ) (js : List Jump) : 0 ≤ fee c js := by
  induction js generalizing c with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [fee]
    refine add_nonneg ?_ (ih _)
    split
    · exact sub_nonneg.mpr (max_le_max (le_add_of_nonneg_right j.nonneg) le_rfl)
    · exact le_rfl

theorem translate (x y : ℝ) (js : List Jump) :
    value x js - value y js = x - y := by
  induction js generalizing x y with
  | nil => rfl
  | cons j js ih =>
    rw [value, value, ih]
    split <;> ring

theorem cap (c : ℝ) (js : List Jump) :
    max (value c js) 0 ≤ max c 0 + fee c js := by
  induction js generalizing c with
  | nil => simp [value, fee]
  | cons j js ih =>
    have upper := le_trans (le_max_left _ _) (ih (c + j.amount))
    rw [value, fee]
    split
    · linarith only [ih (c + j.amount)]
    · apply max_le
      · have step : max (c + j.amount) 0 ≤ max c 0 + j.amount :=
          max_le (add_le_add_left (le_max_left _ _) _)
            (add_nonneg (le_max_right _ _) j.nonneg)
        linarith only [upper, step, translate c (c + j.amount) js]
      · exact add_nonneg (le_max_right _ _) (add_nonneg le_rfl (fee_nonneg _ _))

theorem charged_loss (c : ℝ) (js : List Jump) :
    max (-(value c js)) (3 * value c js) ≤
      4 * (max c 0 + fee c js) - value c js := by
  have h := cap c js
  exact max_le (by linarith only [h, le_max_right (value c js) 0])
    (by linarith only [h, le_max_left (value c js) 0])

/-- Secant upper bound for the reciprocal-product density. -/
theorem density {w s q t a b : ℝ}
    (h : w ≤ 1 - s + (s^2 + q) / 2) (hq : q ≤ t)
    (lo : a ≤ s) (hi : s ≤ b) :
    w ≤ 1 - a*b/2 - (1 - (a+b)/2)*s + t/2 := by
  linarith only [h, hq, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

end ClippedTags
#print axioms ClippedTags.fee_nonneg
#print axioms ClippedTags.translate
#print axioms ClippedTags.cap
#print axioms ClippedTags.charged_loss
#print axioms ClippedTags.density
