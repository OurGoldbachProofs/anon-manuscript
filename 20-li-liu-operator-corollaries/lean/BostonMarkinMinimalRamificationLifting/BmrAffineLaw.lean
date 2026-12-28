import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

-- The extra two bits in b keep the slope parameter canonical.
@[ext] structure Rotor (c : ℕ) where
  t : ZMod (4^c)
  b : ZMod (4^c)

variable {c : ℕ}

def rotorMul (u v : Rotor c) : Rotor c :=
  ⟨u.t + (1 + 4 * u.b) * v.t, u.b + v.b + 4 * u.b * v.b⟩

theorem four_power_zero (c : ℕ) : (4 : ZMod (4^c))^c = 0 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff (4^c) (4^c)).mpr dvd_rfl

theorem rotor_unit (a : ZMod (4^c)) : IsUnit (1 + 4 * a) := by
  apply IsNilpotent.isUnit_one_add
  exact ⟨c, by rw [mul_pow, four_power_zero, zero_mul]⟩

theorem rotor_left (u : Rotor c) : ∃ v, rotorMul v u = ⟨0,0⟩ := by
  obtain ⟨r,hr⟩ := (rotor_unit u.b).exists_right_inv
  refine ⟨⟨-r * u.t, -r * u.b⟩, ?_⟩
  ext <;> simp only [rotorMul]
  · linear_combination -u.t * hr
  · linear_combination -u.b * hr

instance rotorGroup : Group (Rotor c) where
  mul := rotorMul
  one := ⟨0,0⟩
  inv u := (rotor_left u).choose
  mul_assoc u v w := by
    change rotorMul (rotorMul u v) w = rotorMul u (rotorMul v w)
    ext <;> simp only [rotorMul] <;> ring
  mul_one u := by
    change rotorMul u ⟨0,0⟩ = u
    ext <;> simp [rotorMul]
  one_mul u := by
    change rotorMul ⟨0,0⟩ u = u
    ext <;> simp [rotorMul]
  inv_mul_cancel u := (rotor_left u).choose_spec

end BostonMarkinMinimalRamificationLifting

end
