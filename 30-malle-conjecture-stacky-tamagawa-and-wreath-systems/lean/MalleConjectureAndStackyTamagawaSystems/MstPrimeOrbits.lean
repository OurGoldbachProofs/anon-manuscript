import MalleConjectureAndStackyTamagawaSystems.MstScalarIndex
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable (p : ℕ) [Fact p.Prime]

noncomputable def primeLabels (U : Subgroup (ZMod p)ˣ) : ℕ :=
  orbitNumber (powerRelation (X := (ZMod p)ˣ) U)

theorem primeLabelMass (U : Subgroup (ZMod p)ˣ) :
    primeLabels p U * Nat.card U = p - 1 := by
  rw [primeLabels, scalarOrbitMass, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]

theorem rationalPrimeLabels : primeLabels p ⊤ = 1 := by
  rw [primeLabels, scalarOrbitIndex, Subgroup.index_top]

theorem splitPrimeLabels : primeLabels p ⊥ = p - 1 := by
  rw [primeLabels, scalarOrbitIndex, Subgroup.index_bot, Nat.card_units,
    Nat.card_eq_fintype_card, ZMod.card]

theorem primeFiberJump (U V : Subgroup (ZMod p)ˣ) (h : V ≤ U) :
    primeLabels p U < primeLabels p V ↔ V < U := scalarJumpIff h

end MalleConjectureAndStackyTamagawaSystems
