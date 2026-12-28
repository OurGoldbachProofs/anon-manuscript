import MalleConjectureAndStackyTamagawaSystems.MstStackMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem transporterSum (x y : G) :
    (Nat.card (transport x y) : ℚ) = ∑ f : G, if f * x * f⁻¹ = y then 1 else 0 := by
  unfold transport
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
  simp

theorem localExpansion (q : ℕ) (c : ConjClasses G) [Fintype c.carrier] :
    classMass q c = (∑ x : c.carrier, ∑ f : G,
      if f * x.val * f⁻¹ = x.val ^ q then (1 : ℚ) else 0) / Nat.card G := by
  rw [classMass, pairCount, Nat.cast_sum]
  simp only [transporterSum]

theorem frobeniusCount (q : ℕ) (c : ConjClasses G) [Fintype c.carrier] (h : fixedClass q c) :
    (∑ x : c.carrier, ∑ f : G, if f * x.val * f⁻¹ = x.val ^ q then (1 : ℚ) else 0) =
      Nat.card G := by
  simp only [← transporterSum, ← Nat.cast_sum, ← pairCount, stableVolume q c h]

end MalleConjectureAndStackyTamagawaSystems
