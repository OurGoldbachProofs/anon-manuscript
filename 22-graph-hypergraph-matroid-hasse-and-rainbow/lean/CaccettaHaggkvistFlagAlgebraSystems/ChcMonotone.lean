import CaccettaHaggkvistFlagAlgebraSystems.ChcProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Four

/-! Variation of the threshold. In all comparisons p/q is the
requested coefficient, r/s is the coefficient of a fixed witness. -/

theorem sum3_cross {f g : Mark → ℤ} {q s : ℤ}
    (h : ∀ x, q * f x ≤ s * g x) : q * sum3 f ≤ s * sum3 g := by
  simp only [sum3, mul_add]
  exact add_le_add (add_le_add (h .blank) (h .arrow)) (h .back)

theorem cross_nonneg {x y q s : ℤ} (hq : 0 < q) (hs : 0 < s)
    (hx : 0 ≤ x) (hc : q * x ≤ s * y) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right ((mul_nonneg hq.le hx).trans hc) hs

theorem degree_cross {p q r s w : ℤ} (hle : p * s ≤ r * q) (hw : 0 ≤ w)
    (P : Prop) [Decidable P] :
    q * (w * ((if P then s else 0) - r)) ≤ s * (w * ((if P then q else 0) - p)) := by
  rw [mul_left_comm q, mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ hw
  split <;> linarith only [hle]

theorem supply_cross {p q r s w : ℤ} (hle : p * s ≤ r * q) (hw : 0 ≤ w)
    (P T : Prop) [Decidable P] [Decidable T] :
    q * (w * ((if P then s else 0) - r - (if T then s - r else 0))) ≤
    s * (w * ((if P then q else 0) - p - (if T then q - p else 0))) := by
  rw [mul_left_comm q, mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ hw
  split <;> split <;> linarith only [hle]

theorem surplus_cross {p q r s w : ℤ} (hle : p * s ≤ r * q) (hw : 0 ≤ w)
    (P T : Prop) [Decidable P] [Decidable T] :
    q * (w * ((if P then s else 0) - (if T then s else 0) - r)) ≤
    s * (w * ((if P then q else 0) - (if T then q else 0) - p)) := by
  rw [mul_left_comm q, mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ hw
  split <;> split <;> linarith only [hle]

theorem transfer_tangent {q s n u v g a b : ℤ}
    (hn : 0 < n) (hd : u ^ 2 ≤ n * (g * s ^ 2))
    (hs : 0 < s) (hle : q * u ≤ s * v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ g * (b * q) ^ 2 + 2 * a * b * v + a ^ 2 * n := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos hn (sq_pos_of_pos hs))
  have ht := mul_le_mul_of_nonneg_left hle
    (show 0 ≤ 2 * a * b * n * s by positivity)
  have hg := mul_le_mul_of_nonneg_left hd (sq_nonneg (b * q))
  linarith only [ht, hg, sq_nonneg (u * b * q + a * n * s)]

end Chc.Four
