import BostonMarkinMinimalRamificationLifting.BmrMarkRelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c m d : ℕ}

theorem extra_row (i : Fin d) (y : model c m d) (q : ℕ) (hq : q % 8 = 1) :
    let x := inertia c m (some (some i))
    y * x * y⁻¹ = x^q := by
  apply diagonal_ext <;> rw [map_mul, map_mul, map_inv, map_pow]
  · change toJet y * 1 * (toJet y)⁻¹ = (1 : Jet)^q
    simp
  · change toRotor y * 1 * (toRotor y)⁻¹ = (1 : Rotor c)^q
    simp
  · exact mark_fixed _ (tame_mark _ (by simp)) _ q (by omega)

end BostonMarkinMinimalRamificationLifting

end
