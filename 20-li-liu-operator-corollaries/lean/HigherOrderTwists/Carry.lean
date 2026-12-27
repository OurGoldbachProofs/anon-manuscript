import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace Carry

theorem symmetric_line {R : Type} [CommRing R] (p t : R) :
    t * (p^2*(t-1)) - (p*(t-1))^2 = p^2*(t-1) := by ring

theorem lost_pair : ∀ t : ZMod 8,
    t^4 ≠ 0 → t * (4*(t-1)) - (2*(t-1))^2 = 0 := by decide +kernel

theorem separate_hits :
    (1 : ZMod 8)^4 ≠ 0 ∧ (4 : ZMod 8)*(0-1) ≠ 0 := by decide +kernel

theorem diagonal : ∀ t : ZMod 8, t^2 = 1 ∨ t^3 = 0 := by decide +kernel
theorem unit_four : ∀ t : ZMod 4, 2*t = 0 ∨ 2*(t-1) = 0 := by decide +kernel
theorem unit_nine : ∀ t : ZMod 9, 3*t = 0 ∨ 3*(t^2-1) = 0 := by decide +kernel
theorem no_linearization : (2 : ZMod 4)^2 ≠ 2 := by decide +kernel
theorem higher_digit : (1 : ZMod 9) - 1 = 0 ∧ (4 : ZMod 9) - 1 = 3 ∧
    (3 : ZMod 9)*3 = 0 ∧ (3 : ZMod 9) ≠ 0 := by decide +kernel
theorem repeated_root : ∀ t : ZMod 9, 3*t = 0 → t^2 = 0 ∧ t^2 ≠ 3 := by decide +kernel
theorem carry_four : ∀ t : ZMod 4, t^2 ≠ 2 := by decide +kernel
theorem carry_eight : ∀ t : ZMod 8, t^2 ≠ 5 := by decide +kernel
theorem collapse : ∀ t : ZMod 4, 2*t*(t-1)=0 := by decide +kernel
theorem nilpotent : ∀ t : ZMod 25, 5*t=0 ↔ t^2=0 := by decide +kernel

/-- A simple unit slope gives unique lifting even in the presence of zero divisors. -/
theorem affine_lift {R : Type} [CommRing R] (a b y : R) (h : IsUnit b) :
    ∃! t, a + t*b = y := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨(y-a)*↑u⁻¹, ?_, ?_⟩
  · simp [mul_assoc]
  · intro x hx
    rw [← hx, add_sub_cancel_left, mul_assoc, Units.mul_inv, mul_one]

end Carry

end HigherOrderTwists
