import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

def toll (a b : ℤ) : ℤ :=
  if a = 5 then
    if b = 17 then 513 else if b = 18 then 323 else if b = 19 then 153 else 0
  else 0

theorem ordinary_charge (a b : ℤ) (lo : 5 ≤ a) (ord : a ≤ b) (pair : 22 ≤ a+b) :
    14535 * (4*b + 4*a) ≤ (14535 + toll a b) * a * b := by
  by_cases h : 8 ≤ a
  · have ha : a ≠ 5 := by omega
    simp only [toll, ha, ↓reduceIte, add_zero]
    have hb : 8 ≤ b := h.trans ord
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb), h, hb]
  · have hi : a ≤ 7 := by omega
    interval_cases a <;> unfold toll <;> split_ifs <;> omega

theorem exact_bad_charges :
    14535 * (4*17 + 4*5) = (14535 + toll 5 17) * 5 * 17 ∧
    14535 * (4*18 + 4*5) = (14535 + toll 5 18) * 5 * 18 ∧
    14535 * (4*19 + 4*5) = (14535 + toll 5 19) * 5 * 19 := by
  decide

theorem star_charge (a b c d : ℚ) (ha : 18 ≤ a) (hb : 18 ≤ b)
    (hc : 18 ≤ c) (hd : 18 ≤ d) :
    4/a + 4/b + 4/c + 4/d ≤ 1 := by
  have bound (x : ℚ) (hx : 18 ≤ x) : 4/x ≤ 4/18 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
  linarith only [bound a ha, bound b hb, bound c hc, bound d hd]

theorem charged_partition (m r cost : ℤ)
    (h : 14535 * (4*r) ≤ 14535*m + cost + 17100)
    (small : cost < 55575) : 4*(r-1) ≤ m := by omega

theorem unrooted_partition (m r cost : ℤ)
    (h : 14535 * (4*r) ≤ 14535*m + cost)
    (small : cost < 72675) : 4*(r-1) ≤ m := by omega

theorem endpoint_check :
    513 * 108 < 55575 ∧ 55575 ≤ 513 * 109 ∧
    17 * 17100 = 20 * 14535 ∧ 17 * 55575 = 65 * 14535 := by decide

theorem four_tree_shortfall (s : ℕ) (h : 4 < s) :
    95*s < 4*(19*s + 5*s - 1) := by omega

end Tfb
