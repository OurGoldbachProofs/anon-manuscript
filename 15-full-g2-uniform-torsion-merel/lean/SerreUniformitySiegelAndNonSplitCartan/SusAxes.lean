import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

theorem offBaseInjective {K L : Type} [Field K] [Field L] (i : K →+* L)
    (a : L) (ha : ∀ t, i t ≠ a) (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0)
    {v : L} (hv : (i y - i x * a) * v = 0) : v = 0 := by
  refine (mul_eq_zero.mp hv).resolve_left ?_
  intro e
  have hy := sub_eq_zero.mp e
  by_cases hx : x = 0
  · have : y = 0 := i.injective (by simpa [hx] using hy)
    exact (hxy.resolve_left (not_not.mpr hx)) this
  · apply ha (y / x)
    rw [map_div₀, hy, mul_div_cancel_left₀ _ ((map_ne_zero_iff i i.injective).mpr hx)]

theorem unitAxes {a b : ℤ} (h : a ^ 2 + b ^ 2 = 1) :
    ((a = 1 ∨ a = -1) ∧ b = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1)) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨ha, ha2⟩ := ha
  obtain ⟨hb, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at *

theorem minimumEllipticDegree {a b p : ℤ} (hp : 0 < p)
    (h : a ≠ 0 ∨ b ≠ 0) (hdeg : p * (a ^ 2 + b ^ 2) < 2 * p) :
    ((a = 1 ∨ a = -1) ∧ b = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1)) := by
  have hl : 0 < a ^ 2 + b ^ 2 := by
    rcases h with h|h <;> positivity
  have hu := (mul_lt_mul_iff_right₀ hp).mp (hdeg.trans_eq (mul_comm 2 p))
  exact unitAxes (by omega)

theorem pullbackBinary (a b c p : ℤ) (h : a*c - p*b^2 = 1) :
    a*(p*c) - (p*b)^2 = p ∧ (2*(p*b))^2 - 4*a*(p*c) = -4*p := by
  constructor
  · linear_combination p * h
  · linear_combination -4*p * h

end SerreUniformitySiegelAndNonSplitCartan
