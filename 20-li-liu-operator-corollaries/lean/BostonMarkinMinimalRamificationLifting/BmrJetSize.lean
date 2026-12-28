import BostonMarkinMinimalRamificationLifting.BmrJet

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

def jetCoordinates : Jet ≃
    ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 where
  toFun a := (a.x,a.y,a.xx,a.xy,a.yy,a.xxy,a.xyy)
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance jetFinite : Finite Jet := Finite.of_injective _ jetCoordinates.injective

theorem jet_card : Nat.card Jet = 2^7 := by
  rw [Nat.card_congr jetCoordinates]
  simp only [Nat.card_prod, Nat.card_zmod]
  decide

theorem jet_two : IsPGroup 2 Jet := IsPGroup.of_card jet_card

end BostonMarkinMinimalRamificationLifting

end
