import LabuteMildnessAndTameGaloisSystems.LmtSlopeCommutator
import LabuteMildnessAndTameGaloisSystems.LmtIterated

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c : ℕ}

theorem iterBracket_value (n : ℕ) :
    iterBracket (shift 1) (wheel p c) n = shift ((-(p : ZMod (p^c)))^n) := by
  induction n with
  | zero => rw [iterBracket_zero, pow_zero]
  | succ n ih => rw [iterBracket_succ, ih, rotor_ladder, pow_succ']

variable [Fact p.Prime]

theorem iterBracket_survives {n : ℕ} (hn : n < c) :
    iterBracket (shift 1) (wheel p c) n ≠ 1 := by
  rw [iterBracket_value, ne_eq, shift_eq_one]
  have hlt : p^n < (p:ℕ)^c := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hn
  have hne : (p : ZMod (p^c)) ^ n ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff (p^n) (p^c)).mp
      (Nat.not_dvd_of_pos_of_lt (pow_pos (Fact.out : p.Prime).pos n) hlt)
    simpa only [Nat.cast_pow] using h
  intro h
  have hb : (-(-(p : ZMod (p^c)) : ZMod (p^c))) ^ n = 0 := by rw [neg_pow, h, mul_zero]
  exact hne (by simpa only [neg_neg] using hb)

theorem lower_via_rotor {G : Type} [Group G] [Group.IsNilpotent G] (f : G →* Rotor p c)
    (x y : G) (hx : f x = shift 1) (hy : f y = wheel p c) :
    c ≤ Group.nilpotencyClass G := by
  by_contra! hlt
  have hh := iterBracket_forces x y (Group.nilpotencyClass G) (by
    intro h
    have hc := congrArg f h
    rw [iterBracket_map, hx, hy, map_one] at hc
    exact iterBracket_survives hlt hc)
  exact (lt_irrefl _ hh)

end LabuteMildnessAndTameGaloisSystems

end
