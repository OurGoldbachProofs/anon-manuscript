import LabuteMildnessAndTameGaloisSystems.LmtSlopeCommutator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c : ℕ}

theorem shift_depth (i k : ℕ) (hk : c ≤ i + k) (a : ZMod (p^c)) :
    shift ((p : ZMod (p^c))^i * a) ∈ Subgroup.upperCentralSeries (Rotor p c) k := by
  induction k generalizing i a with
  | zero =>
    apply Subgroup.mem_bot.mpr
    apply (shift_eq_one _).mpr
    rw [pow_eq_zero_of_le (show c ≤ i by omega) (modulus_nil p c), zero_mul]
  | succ k ih =>
    apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
    intro v
    rw [rotor_bracket]
    have he : (p : ZMod (p^c)) * ((shift ((p : ZMod (p^c))^i * a)).b * v.t - v.b * (shift ((p : ZMod (p^c))^i * a)).t)
        = (p : ZMod (p^c))^(i+1) * (-v.b * a) := by
      simp only [shift, pow_succ]
      ring
    rw [he]
    exact ih (i+1) (by omega) _

theorem rotor_nil (p c : ℕ) : (⊤ : Subgroup (Rotor p c)).lowerCentralSeries c = ⊥ := by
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

end LabuteMildnessAndTameGaloisSystems

end
