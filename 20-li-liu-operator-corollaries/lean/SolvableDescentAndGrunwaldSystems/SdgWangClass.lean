import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! The half-order class in a cyclic target. -/
def wangClass (m a : ℕ) : ZMod (2*m) := ↑(m*a)

theorem wang_zero {m : ℕ} (hm : 0 < m) (a : ℕ) :
    wangClass m a = 0 ↔ 2 ∣ a := by
  rw [wangClass,ZMod.natCast_eq_zero_iff,Nat.mul_comm 2 m]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left hm, Nat.mul_dvd_mul_left m⟩

theorem wang_add (m a b : ℕ) :
    wangClass m (a+b) = wangClass m a + wangClass m b := by
  simp [wangClass,Nat.mul_add]

theorem wang_period (m a : ℕ) : wangClass m (a+2) = wangClass m a := by
  rw [wang_add]
  have h : wangClass m 2 = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [Nat.mul_comm])
  rw [h, add_zero]

theorem wang_twice (m a : ℕ) : wangClass m a + wangClass m a = 0 := by
  rw [← wang_add,← two_mul]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [← Nat.mul_assoc,Nat.mul_comm m]; exact dvd_mul_right _ _)

end SolvableDescentAndGrunwaldSystems
