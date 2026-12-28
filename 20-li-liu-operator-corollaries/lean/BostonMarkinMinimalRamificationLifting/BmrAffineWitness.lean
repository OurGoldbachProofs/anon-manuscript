import BostonMarkinMinimalRamificationLifting.BmrAffineBracket
import BostonMarkinMinimalRamificationLifting.BmrBracketChain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c : ℕ}

theorem ladder_value (n : ℕ) :
    ladder (shift 1) (wheel c) n = shift ((-4)^n) := by
  induction n with
  | zero => rw [ladder_zero, pow_zero]
  | succ n ih => rw [ladder_succ, ih, rotor_ladder, pow_succ']

theorem ladder_survives {n : ℕ} (hn : n < c) :
    ladder (shift 1) (wheel c) n ≠ 1 := by
  rw [ladder_value, ne_eq, shift_eq_one]
  have hlt : 4^n < (4:ℕ)^c := Nat.pow_lt_pow_right (by decide) hn
  have hne : (4 : ZMod (4^c)) ^ n ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff (4^n) (4^c)).mp
      (Nat.not_dvd_of_pos_of_lt (by positivity) hlt)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  intro h
  have hb : (-(-4 : ZMod (4^c))) ^ n = 0 := by rw [neg_pow, h, mul_zero]
  exact hne (by simpa only [neg_neg] using hb)

theorem lower_via_rotor {G : Type} [Group G] [Group.IsNilpotent G] (f : G →* Rotor c)
    (x y : G) (hx : f x = shift 1) (hy : f y = wheel c) :
    c ≤ Group.nilpotencyClass G := by
  by_contra! hlt
  have hh := ladder_forces x y (Group.nilpotencyClass G) (by
    intro h
    have hc := congrArg f h
    rw [ladder_map, hx, hy, map_one] at hc
    exact ladder_survives hlt hc)
  exact (lt_irrefl _ hh)

end BostonMarkinMinimalRamificationLifting

end
