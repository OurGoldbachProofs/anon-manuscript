import HigherOrderTwists.Residues
import HigherOrderTwists.Smith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace Digits
variable {R : Type} [CommRing R]

/-- A first-order expansion with the exact quadratic remainder. -/
theorem square_step (a h t : R) :
    (a+h*t)^2 = a^2 + h*(2*a*t) + h^2*t^2 := by ring

theorem lift_test (a b x t p h w : R) (unitStep : IsRegular h)
    (hw : a + x*b = h*w) :
    h*p ∣ a + (x+h*t)*b ↔ p ∣ w + t*b := by
  have eq : a + (x+h*t)*b = h*(w+t*b) := by rw [mul_add, ← hw]; ring
  rw [eq]
  constructor
  · rintro ⟨y,hy⟩
    rw [mul_assoc] at hy
    exact ⟨y,unitStep.1 hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,by rw [hy,mul_assoc]⟩

theorem unique_digit (w b : R) (h : IsUnit b) :
    ∃! t : R, w+t*b=0 := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨-w*↑u⁻¹,by simp [mul_assoc],?_⟩
  intro t ht
  have hh : t * ↑u = -w := eq_neg_of_add_eq_zero_right ht
  rw [← hh,mul_assoc,Units.mul_inv,mul_one]

theorem stalled (w b : R) (h : b=0) : (∃ t : R, w+t*b=0) ↔ w=0 := by simp [h]

/-- Sharp prefix example: successive row differences reduce the first
two leading determinants to the indicated linear factors. -/
theorem distinct_prefix (t p a b : R) :
    (t-a)*(p^2*(t-b)) - (p*(t-b))^2 = p^2*(b-a)*(t-b) := by ring

/-- The determinant of the scaled three-level example. -/
theorem three_levels (t p a b c : R) :
    (t-a)*((p^2*(t-b))*(p^4*(t-c))-(p^3*(t-c))^2)
      - p*(t-b)*(p*(t-b)*(p^4*(t-c)) - p^3*(t-c)*(p^2*(t-c)))
      + p^2*(t-c)*(p*(t-b)*(p^3*(t-c)) - p^2*(t-b)*(p^2*(t-c))) =
      p^6*(b-a)*(c-b)*(t-c) := by ring

theorem no_three : ∀ t : ZMod 243,
    (81 : ZMod 243)*t=0 ∨ 81*(t-1)=0 ∨ 81*(t-2)=0 := by decide +kernel

end Digits

end HigherOrderTwists
