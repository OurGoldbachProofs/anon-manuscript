import BostonMarkinMinimalRamificationLifting.BmrTranslation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {c : ℕ}

theorem rotor_bracket (u v : Rotor c) :
    ⁅u,v⁆ = shift (4 * (u.b * v.t - v.b * u.t)) := by
  apply mul_right_cancel (b := v * u)
  rw [commutatorElement_def]
  have h : u * v * u⁻¹ * v⁻¹ * (v * u) = u * v := by group
  rw [h]
  change rotorMul u v = rotorMul _ (rotorMul v u)
  ext <;> simp only [rotorMul, shift] <;> ring

theorem rotor_ladder (a : ZMod (4^c)) :
    ⁅shift a, wheel c⁆ = shift (-4 * a) := by
  rw [rotor_bracket]
  simp [shift, wheel]

theorem rotor_conj (v : Rotor c) (a : ZMod (4^c)) :
    v * shift a * v⁻¹ = shift ((1 + 4 * v.b) * a) := by
  rw [mul_inv_eq_iff_eq_mul]
  change rotorMul _ _ = rotorMul _ _
  ext <;> simp only [shift, rotorMul] <;> ring

theorem rotor_koch (v : Rotor c) (q : ℕ) :
    v * shift 1 * v⁻¹ = (shift (1 : ZMod (4^c)))^q ↔ 1 + 4 * v.b = q := by
  rw [rotor_conj, shift_pow, mul_one, mul_one]
  exact ⟨fun h => congrArg Rotor.t h, congrArg shift⟩

end BostonMarkinMinimalRamificationLifting

end
