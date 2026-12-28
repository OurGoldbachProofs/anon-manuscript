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

namespace LabuteMildnessAndTameGaloisSystems

-- The slope coordinate is retained even when the action has a kernel.
@[ext] structure Rotor (p c : ℕ) where
  t : ZMod (p^c)
  b : ZMod (p^c)

variable {p c : ℕ}

def rotorMul (u v : Rotor p c) : Rotor p c :=
  ⟨u.t + (1 + (p : ZMod (p^c)) * u.b) * v.t, u.b + v.b + (p : ZMod (p^c)) * u.b * v.b⟩

theorem modulus_nil (p c : ℕ) : (p : ZMod (p^c))^c = 0 := by
  simpa only [Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (p^c) (p^c)).mpr dvd_rfl

theorem slope_unit (a : ZMod (p^c)) : IsUnit (1 + (p : ZMod (p^c)) * a) := by
  apply IsNilpotent.isUnit_one_add
  exact ⟨c, by rw [mul_pow, modulus_nil, zero_mul]⟩

theorem affine_left_inverse (u : Rotor p c) : ∃ v, rotorMul v u = ⟨0,0⟩ := by
  obtain ⟨r,hr⟩ := (slope_unit u.b).exists_right_inv
  refine ⟨⟨-r * u.t, -r * u.b⟩, ?_⟩
  ext <;> simp only [rotorMul]
  · linear_combination -u.t * hr
  · linear_combination -u.b * hr

instance rotorGroup : Group (Rotor p c) where
  mul := rotorMul
  one := ⟨0,0⟩
  inv u := (affine_left_inverse u).choose
  mul_assoc u v w := by
    change rotorMul (rotorMul u v) w = rotorMul u (rotorMul v w)
    ext <;> simp only [rotorMul] <;> ring
  mul_one u := by
    change rotorMul u ⟨0,0⟩ = u
    ext <;> simp [rotorMul]
  one_mul u := by
    change rotorMul ⟨0,0⟩ u = u
    ext <;> simp [rotorMul]
  inv_mul_cancel u := (affine_left_inverse u).choose_spec

end LabuteMildnessAndTameGaloisSystems

end
