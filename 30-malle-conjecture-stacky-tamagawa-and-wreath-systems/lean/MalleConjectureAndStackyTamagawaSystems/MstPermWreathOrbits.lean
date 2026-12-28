import MalleConjectureAndStackyTamagawaSystems.MstPermCyclicCount
import MalleConjectureAndStackyTamagawaSystems.MstPermWreathCount
import MalleConjectureAndStackyTamagawaSystems.MstPermCyclicWreath

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {β : Type*} [Fintype β] [Nonempty β]
    {H : Subgroup (Equiv.Perm β)} {n p : ℕ} [NeZero n] [Fact p.Prime]

omit [Fact p.Prime] in
theorem cyclic_base_minimum (hn : 1 < n) (he : n.minFac = p) :
    IsPermMinimum (translationGroup (ZMod n)) (n - n / p) := by
  rw [← he]
  exact cyclic_translation_minimum hn

omit [Nonempty β] in
theorem cyclic_base_layer_card (hn : 1 < n) (he : n.minFac = p)
    (H : Subgroup (Equiv.Perm β)) :
    Nat.card (indexLayer (blockGroup (translationGroup (ZMod n)) H) (n - n / p)) =
      Fintype.card β * (p - 1) := by
  classical
  rw [blockLayer_card (cyclic_base_minimum hn he) H, cyclicLayer_card he]

/-- Count conjugacy and allowed power orbits directly on the minimal
permutations in the imprimitive action. -/
theorem cyclic_base_power_count (hn : 1 < n) (he : n.minFac = p) (hh : PermTransitive H)
    (U : Subgroup (ZMod p)ˣ) :
    permPowerCount (blockGroup (translationGroup (ZMod n)) H) (n - n / p)
      (residuePowers U) = primeLabels p U := by
  rw [permPowerCount_wreath (cyclic_base_minimum hn he) hh (residuePowers_one U)]
  exact permPowerCount_cyclic he U

theorem cyclicWreath_power_count (hn : 1 < n) (he : n.minFac = p)
    (m : ℕ) [NeZero m] (U : Subgroup (ZMod p)ˣ) :
    permPowerCount (cyclicWreath n m) (n - n / p) (residuePowers U) = primeLabels p U :=
  cyclic_base_power_count hn he (translation_transitive _) U

theorem cyclicWreath_power_mass (hn : 1 < n) (he : n.minFac = p)
    (m : ℕ) [NeZero m] (U : Subgroup (ZMod p)ˣ) :
    permPowerCount (cyclicWreath n m) (n - n / p) (residuePowers U) * Nat.card U = p - 1 := by
  rw [cyclicWreath_power_count hn he, primeLabelMass]

theorem cyclicWreath_rational_count (hn : 1 < n) (he : n.minFac = p)
    (m : ℕ) [NeZero m] :
    permPowerCount (cyclicWreath n m) (n - n / p)
      (residuePowers (⊤ : Subgroup (ZMod p)ˣ)) = 1 := by
  rw [cyclicWreath_power_count hn he, rationalPrimeLabels]

theorem cyclicWreath_jump (hn : 1 < n) (he : n.minFac = p)
    (m : ℕ) [NeZero m] {U V : Subgroup (ZMod p)ˣ} (h : V ≤ U) :
    permPowerCount (cyclicWreath n m) (n - n / p) (residuePowers U) <
      permPowerCount (cyclicWreath n m) (n - n / p) (residuePowers V) ↔ V < U := by
  rw [cyclicWreath_power_count hn he, cyclicWreath_power_count hn he, primeFiberJump _ _ _ h]

end MalleConjectureAndStackyTamagawaSystems
