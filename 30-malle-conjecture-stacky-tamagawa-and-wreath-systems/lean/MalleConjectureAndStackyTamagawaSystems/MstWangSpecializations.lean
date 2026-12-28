import MalleConjectureAndStackyTamagawaSystems.MstWangCharacter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {A : Type*} [Group A] {m : ℕ}

theorem noInertEight (hm : Nat.Coprime 2 m) (χ : (ZMod m)ˣ →* A) (h : Nat.card A = 8) :
    orderOf (χ (ZMod.unitOfCoprime 2 hm)) ≠ 8 :=
  wangExclusion hm χ 0 fun x => by
    change x ^ 8 = 1
    rw [← h, pow_card_eq_one']

theorem noInertSixteen (hm : Nat.Coprime 2 m) (χ : (ZMod m)ˣ →* A) (h : Nat.card A = 16) :
    orderOf (χ (ZMod.unitOfCoprime 2 hm)) ≠ 16 :=
  wangExclusion hm χ 1 fun x => by
    change x ^ 16 = 1
    rw [← h, pow_card_eq_one']

end MalleConjectureAndStackyTamagawaSystems
