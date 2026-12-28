import Mathlib.FieldTheory.Finite.Basic
import LabuteMildnessAndTameGaloisSystems.LmtResidueMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c : ℕ}

theorem double_action (u v : Rotor p c) :
    (commutatorElement.bracket ((commutatorElement.bracket (u) (v))) (u)) = shift ((p : ZMod (p^c))^2 * (-u.b * (u.b*v.t - v.b*u.t))) := by
  rw [rotor_bracket, rotor_bracket]
  simp only [shift]
  congr 1
  ring

theorem slope_test [Fact p.Prime] (hc : 3 ≤ c) (h : 0 < c) (u v : Rotor p c)
    (ht : (baseChar p h v).toAdd = 1) (hb : slopeChar p h v = 1)
    (he : (commutatorElement.bracket ((commutatorElement.bracket (u) (v))) (u)) = 1) : slopeChar p h u = 1 := by
  change reduce p h v.t = 1 at ht
  change reduce p h v.b = 0 at hb
  apply Multiplicative.toAdd.injective
  change reduce p h u.b = 0
  by_contra hn
  have hu : IsUnit (-u.b * (u.b*v.t - v.b*u.t)) := by
    apply unit_of_residue h
    simp [ht,hb,hn]
  rw [double_action,shift_eq_one,hu.mul_left_eq_zero] at he
  have he' : ((p^2 : ℕ) : ZMod (p^c)) = 0 := by rw [Nat.cast_pow, he]
  exact Nat.not_dvd_of_pos_of_lt (pow_pos (Fact.out : p.Prime).pos 2)
    (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc) ((ZMod.natCast_eq_zero_iff _ _).mp he')

end LabuteMildnessAndTameGaloisSystems

end
