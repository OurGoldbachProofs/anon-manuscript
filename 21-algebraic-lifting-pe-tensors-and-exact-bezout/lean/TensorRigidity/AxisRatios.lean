import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.AxisRatios

variable {k ι : Type} [Field k]

/-- Off-diagonal entries of a square determine the axis if three coordinates
are active. No extraction of a square root is required. -/
theorem square_axis (u w : ι → k) (c : k) (hc : c ≠ 0)
    (h : ∀ i j, i ≠ j → u i * u j = c * w i * w j)
    (a b d : ι) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : w a ≠ 0) (hb : w b ≠ 0) (hd : w d ≠ 0) :
    ∃ t : k, ∀ i, u i = t * w i := by
  have hua : u a ≠ 0 := by
    intro hz
    have he := h a b hab
    rw [hz, zero_mul] at he
    exact mul_ne_zero (mul_ne_zero hc ha) hb he.symm
  let t := c * w a / u a
  have ht : t * u a = c * w a := div_mul_cancel₀ _ hua
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ht
    exact mul_ne_zero hc ha ht.symm
  have hi (i : ι) (hne : i ≠ a) : u i = t * w i := by
    apply mul_left_cancel₀ hua
    rw [h a i (Ne.symm hne), ← mul_assoc, mul_comm (u a) t, ht]
  have htt : t*t = c := by
    apply mul_right_cancel₀ (mul_ne_zero hb hd)
    calc
      _ = (t*w b)*(t*w d) := by ring
      _ = c*(w b*w d) := by rw [← hi b (Ne.symm hab), ← hi d (Ne.symm had), h b d hbd, mul_assoc]
  refine ⟨t, fun i => ?_⟩
  by_cases e : i = a
  · subst i
    apply mul_left_cancel₀ ht0
    rw [ht, ← mul_assoc, htt]
  · exact hi i e

theorem distinct_ratio (a b x y : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (s t : k) (hs : x + s*a = 0) (ht : y + t*b = 0) (hne : s ≠ t) :
    x / a ≠ y / b := by
  have hx : x / a = -s := (div_eq_iff ha).mpr (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hs)
  have hy : y / b = -t := (div_eq_iff hb).mpr (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left ht)
  rw [hx, hy]
  exact fun he => hne (neg_injective he)

theorem ratio_zero (a b x y : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : x / a = y / b) : ∃ z, x = z*a ∧ y = z*b :=
  ⟨y/b, (div_eq_iff ha).mp h, (div_mul_cancel₀ y hb).symm⟩

end TensorRigidity.AxisRatios
