import LabuteMildnessAndTameGaloisSystems.LmtSlopeCommutator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {p c : ℕ}

def reduce (p : ℕ) {c : ℕ} (h : 0 < c) : ZMod (p^c) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ h.ne') _

theorem reduce_p (p : ℕ) (h : 0 < c) : reduce p h (p : ZMod (p^c)) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

theorem unit_of_residue [Fact p.Prime] (h : 0 < c) {x : ZMod (p^c)}
    (hx : reduce p h x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
  intro hd
  exact hx (by rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]; exact hd)

def baseChar (p : ℕ) (h : 0 < c) : Rotor p c →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (reduce p h g.t)
  map_one' := congrArg Multiplicative.ofAdd (map_zero (reduce p h))
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change reduce p h (rotorMul u v).t = reduce p h u.t + reduce p h v.t
    simp [rotorMul]

def slopeChar (p : ℕ) (h : 0 < c) : Rotor p c →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (reduce p h g.b)
  map_one' := congrArg Multiplicative.ofAdd (map_zero (reduce p h))
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change reduce p h (rotorMul u v).b = reduce p h u.b + reduce p h v.b
    simp [rotorMul]

end LabuteMildnessAndTameGaloisSystems

end
