import MalleConjectureAndStackyTamagawaSystems.MstPermWreathOrbits
import MalleConjectureAndStackyTamagawaSystems.MstCyclicFiber
import MalleConjectureAndStackyTamagawaSystems.MstKluners

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {Γ Y : Type*} [Group Γ] [MulAction Γ Y]
    {n p : ℕ} [NeZero n] [Fact p.Prime]

/-- The fiber orbit count matches the power count restricted to the
cyclotomic image of a point stabilizer. -/
theorem cyclicWreath_fiber_count (hn : 1 < n) (he : n.minFac = p)
    (m : ℕ) [NeZero m] (χ : Γ →* (ZMod p)ˣ) (y : Y) (ht : ∀ z : Y, ∃ g : Γ, g • y = z) :
    letI := MulAction.compHom (ZMod p)ˣ χ
    orbitNumber (MulAction.orbitRel Γ (Y × (ZMod p)ˣ)) =
      permPowerCount (cyclicWreath n m) (n - n / p)
        (residuePowers ((MulAction.stabilizer Γ y).map χ)) := by
  let _ := MulAction.compHom (ZMod p)ˣ χ
  rw [fiberViaStabilizer χ y ht, cyclicWreath_power_count hn he]
  rfl

theorem cyclicWreath_fiber_jump (hn : 1 < n) (he : n.minFac = p)
    (m : ℕ) [NeZero m] (χ : Γ →* (ZMod p)ˣ) (y : Y) (ht : ∀ z : Y, ∃ g : Γ, g • y = z) :
    letI := MulAction.compHom (ZMod p)ˣ χ
    permPowerCount (cyclicWreath n m) (n - n / p) (residuePowers χ.range) <
      orbitNumber (MulAction.orbitRel Γ (Y × (ZMod p)ˣ)) ↔
      (MulAction.stabilizer Γ y).map χ < χ.range := by
  let _ := MulAction.compHom (ZMod p)ˣ χ
  rw [cyclicWreath_fiber_count hn he m χ y ht, cyclicWreath_jump hn he m (stabilizerInRange χ y)]

/-- In degree six the raw count is taken on actual permutations.
The diagonal fiber uses the regular action on the two embeddings. -/
theorem klueners_permutation_jump :
    permPowerCount (cyclicWreath 3 2) 2 (residuePowers (⊤ : Subgroup (ZMod 3)ˣ)) = 1 ∧
    permPowerCount (cyclicWreath 3 2) 2 (residuePowers (⊥ : Subgroup (ZMod 3)ˣ)) = 2 ∧
    orbitNumber (MulAction.orbitRel (ZMod 3)ˣ ((ZMod 3)ˣ × (ZMod 3)ˣ)) = 2 := by
  have h := cyclicWreath_power_count (n := 3) (p := 3) (by decide) Nat.prime_three.minFac_eq 2
  exact ⟨(h ⊤).trans (rationalPrimeLabels 3), (h ⊥).trans (splitPrimeLabels 3), klunersDiagonal⟩

end MalleConjectureAndStackyTamagawaSystems
