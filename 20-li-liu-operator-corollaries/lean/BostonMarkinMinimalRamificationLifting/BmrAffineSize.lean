import BostonMarkinMinimalRamificationLifting.BmrAffineLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

def rotorCoords (c : ℕ) : Rotor c ≃ ZMod (4^c) × ZMod (4^c) where
  toFun g := (g.t,g.b)
  invFun a := ⟨a.1,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance rotorFinite (c : ℕ) : Finite (Rotor c) :=
  Finite.of_injective _ (rotorCoords c).injective

theorem rotor_card (c : ℕ) : Nat.card (Rotor c) = 2 ^ (4*c) := by
  rw [Nat.card_congr (rotorCoords c), Nat.card_prod, Nat.card_zmod,
    pow_mul, ← mul_pow]
  norm_num

theorem rotor_two (c : ℕ) : IsPGroup 2 (Rotor c) :=
  IsPGroup.of_card (rotor_card c)

end BostonMarkinMinimalRamificationLifting

end
