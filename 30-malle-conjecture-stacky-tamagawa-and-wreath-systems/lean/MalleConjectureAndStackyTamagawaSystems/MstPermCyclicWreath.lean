import MalleConjectureAndStackyTamagawaSystems.MstPermWreathMinimum
import MalleConjectureAndStackyTamagawaSystems.MstPermCyclic
import MalleConjectureAndStackyTamagawaSystems.MstPermTransitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The action of a cyclic wreath product on its standard system of blocks. -/
def cyclicWreath (n m : ℕ) : Subgroup (Equiv.Perm (ZMod m × ZMod n)) :=
  blockGroup (translationGroup (ZMod n)) (translationGroup (ZMod m))

theorem cyclicWreath_transitive (n m : ℕ) : PermTransitive (cyclicWreath n m) :=
  (translation_transitive _).wreath (translation_transitive _)

theorem cyclicWreath_card (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (cyclicWreath n m) = n ^ m * m := by
  rw [cyclicWreath, blockGroup_card, translation_card, translation_card, ZMod.card,
    Nat.card_zmod, Nat.card_zmod]

theorem cyclicWreath_minimum (hn : 1 < n) (m : ℕ) [NeZero m] :
    IsPermMinimum (cyclicWreath n m) (n - n / n.minFac) :=
  (cyclic_translation_minimum hn).wreath _

theorem cyclicWreath_exponent (hn : 1 < n) (m : ℕ) [NeZero m] :
    permExponent (cyclicWreath n m) = ((n - n / n.minFac : ℕ) : ℚ)⁻¹ :=
  (cyclicWreath_minimum hn m).exponent

theorem cyclicWreath_prime_minimum (hp : n.Prime) (m : ℕ) [NeZero m] :
    IsPermMinimum (cyclicWreath n m) (n - 1) :=
  (prime_translation_minimum hp).wreath _

theorem cyclicWreath_prime_exponent (hp : n.Prime) (m : ℕ) [NeZero m] :
    permExponent (cyclicWreath n m) = ((n - 1 : ℕ) : ℚ)⁻¹ :=
  (cyclicWreath_prime_minimum hp m).exponent

theorem klueners_minimum : IsPermMinimum (cyclicWreath 3 2) 2 :=
  cyclicWreath_prime_minimum (n := 3) (by decide) 2

theorem klueners_exponent : permExponent (cyclicWreath 3 2) = (1 : ℚ) / 2 := by
  rw [klueners_minimum.exponent]
  norm_num

end MalleConjectureAndStackyTamagawaSystems
