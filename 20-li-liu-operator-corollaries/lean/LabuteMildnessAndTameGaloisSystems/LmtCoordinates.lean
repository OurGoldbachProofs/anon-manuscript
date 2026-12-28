import LabuteMildnessAndTameGaloisSystems.LmtDilation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

def rotorCoords (p c : ℕ) : Rotor p c ≃ ZMod (p^c) × ZMod (p^c) where
  toFun g := (g.t,g.b)
  invFun a := ⟨a.1,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance rotorFinite (p c : ℕ) [NeZero p] : Finite (Rotor p c) :=
  Finite.of_injective _ (rotorCoords p c).injective


theorem rotor_card (p c : ℕ) : Nat.card (Rotor p c) = p^(c+c) := by
  rw [Nat.card_congr (rotorCoords p c), Nat.card_prod, Nat.card_zmod, pow_add]

theorem rotor_primary (p c : ℕ) : IsPGroup p (Rotor p c) :=
  IsPGroup.of_card (rotor_card p c)

end LabuteMildnessAndTameGaloisSystems

end
