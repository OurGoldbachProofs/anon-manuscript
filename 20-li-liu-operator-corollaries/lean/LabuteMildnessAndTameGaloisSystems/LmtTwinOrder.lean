import LabuteMildnessAndTameGaloisSystems.LmtTwinAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem twin_ambient_card (p c m d : ℕ) :
    Nat.card (Ambient p c m d) = p^((3+3) + ((c+c) + ((d+2)+m))) := by
  simp only [Ambient, Marks, Nat.card_prod, rotor_card]
  change p^(3+3) * (p^(c+c) * (Nat.card (Places d → ZMod p) * Nat.card (ZMod (p^m)))) = _
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_zmod, Nat.card_eq_fintype_card, places_card,
    pow_add p (3+3), pow_add p (c+c), pow_add p (d+2)]

theorem twin_primary (p c m d : ℕ) : IsPGroup p (twin p c m d) :=
  (IsPGroup.of_card (twin_ambient_card p c m d)).to_subgroup _

end LabuteMildnessAndTameGaloisSystems

end
