import BostonMarkinMinimalRamificationLifting.BmrAffineBracket

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c : ℕ}

theorem shift_depth (i k : ℕ) (hk : c ≤ i + k) (a : ZMod (4^c)) :
    shift (4^i * a) ∈ Subgroup.upperCentralSeries (Rotor c) k := by
  induction k generalizing i a with
  | zero =>
    apply Subgroup.mem_bot.mpr
    apply (shift_eq_one _).mpr
    rw [pow_eq_zero_of_le (show c ≤ i by omega) (four_power_zero c), zero_mul]
  | succ k ih =>
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro v
    rw [rotor_bracket]
    have he : (4 : ZMod (4^c)) * ((shift (4^i * a)).b * v.t - v.b * (shift (4^i * a)).t)
        = 4^(i+1) * (-v.b * a) := by
      simp only [shift, pow_succ]
      ring
    rw [he]
    exact ih (i+1) (by omega) _

theorem rotor_nil (c : ℕ) : (⊤ : Subgroup (Rotor c)).lowerCentralSeries c = ⊥ := by
  rw [Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top, eq_top_iff]
  intro u _
  cases c with
  | zero =>
    apply Subgroup.mem_bot.mpr
    ext <;> exact @Subsingleton.elim (ZMod 1) _ _ _
  | succ k =>
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro v
    rw [rotor_bracket]
    simpa only [pow_one] using shift_depth 1 k (show k+1 ≤ 1+k by omega) (u.b*v.t-v.b*u.t)

end BostonMarkinMinimalRamificationLifting

end
