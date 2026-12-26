import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PressureEnvelope

/-- Ordered secants provide a bound for a linear tilt even when the
maximizer is unknown. The two outer intervals exclude the two tails. -/
def ordered (P : ℝ → ℝ) : Prop :=
  ∀ x y u v : ℝ, x < y → y ≤ u → u < v →
    (P y - P x) / (y - x) ≤ (P v - P u) / (v - u)

theorem local_cap (P : ℝ → ℝ) {y c h d x : ℝ} (hh : 0 < h) (hd : 0 ≤ d)
    (lo : c-2*h ≤ x) (hi : x ≤ c+2*h) (ord : ordered P)
    (left : y-d ≤ (P c - P (c-h)) / (c-(c-h)))
    (right : (P (c+h) - P c) / (c+h-c) ≤ y+d) :
    y*x-P x ≤ y*c-P c + 2*h*d := by
  rcases lt_trichotomy x c with h₁|rfl|h₁
  · have h₂ := (div_le_iff₀ (sub_pos.mpr h₁)).mp
      ((ord x c c (c+h) h₁ le_rfl (by linarith)).trans right)
    nlinarith only [h₂, mul_le_mul_of_nonneg_right lo hd]
  · linarith only [mul_nonneg hh.le hd]
  · have h₂ := (le_div_iff₀ (sub_pos.mpr h₁)).mp
      (left.trans (ord (c-h) c c x (by linarith) le_rfl h₁))
    nlinarith only [h₂, mul_le_mul_of_nonneg_right hi hd]

theorem global_cap (P : ℝ → ℝ) {y c h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d)
    (ord : ordered P)
    (left : y-d ≤ (P c - P (c-h)) / (c-(c-h)))
    (right : (P (c+h) - P c) / (c+h-c) ≤ y+d)
    (tailL : (P (c-h) - P (c-2*h)) / (c-h-(c-2*h)) ≤ y)
    (tailR : y ≤ (P (c+2*h) - P (c+h)) / (c+2*h-(c+h)))
    (x : ℝ) : y*x-P x ≤ y*c-P c+2*h*d := by
  have cap : ∀ t, c-2*h ≤ t → t ≤ c+2*h → y*t-P t ≤ y*c-P c+2*h*d :=
    fun _ u v => local_cap P hh hd u v ord left right
  rcases lt_or_ge x (c-2*h) with hx|hx
  · have hm := (div_le_iff₀ (sub_pos.mpr hx)).mp
      ((ord x (c-2*h) (c-2*h) (c-h) hx le_rfl (by linarith)).trans tailL)
    linarith only [hm, cap (c-2*h) le_rfl (by linarith)]
  rcases lt_or_ge (c+2*h) x with hx'|hx'
  · have hm := (le_div_iff₀ (sub_pos.mpr hx')).mp
      (tailR.trans (ord (c+h) (c+2*h) (c+2*h) x (by linarith) le_rfl hx'))
    linarith only [hm, cap (c+2*h) (by linarith) le_rfl]
  exact cap x hx hx'

end PressureEnvelope

#print axioms PressureEnvelope.local_cap
#print axioms PressureEnvelope.global_cap
