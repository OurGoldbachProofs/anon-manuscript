import BostonMarkinMinimalRamificationLifting.BmrDiagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem ambient_card (c m d : ℕ) :
    Nat.card (Ambient c m d) = 2^(7 + (4*c + (2*(d+2)+m))) := by
  simp only [Ambient, Markings, Nat.card_prod, jet_card, rotor_card]
  change 2^7 * (2^(4*c) * (Nat.card (Places d → ZMod 4) * Nat.card (ZMod (2^m)))) = _
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_zmod, Nat.card_eq_fintype_card, places_card]
  rw [pow_add 2 7, pow_add 2 (4*c), pow_add 2 (2*(d+2)), pow_mul 2 2]
  norm_num

theorem model_two (c m d : ℕ) : IsPGroup 2 (model c m d) :=
  (IsPGroup.of_card (ambient_card c m d)).to_subgroup _

end BostonMarkinMinimalRamificationLifting

end
