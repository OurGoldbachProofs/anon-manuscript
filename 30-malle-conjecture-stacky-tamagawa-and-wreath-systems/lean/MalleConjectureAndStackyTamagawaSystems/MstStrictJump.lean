import MalleConjectureAndStackyTamagawaSystems.MstOrbitMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {X : Type*} [Finite X] (R S : Setoid X)

theorem orbitRefinement (h : ∀ x y, R x y → S x y) :
    orbitNumber S ≤ orbitNumber R :=
  Nat.card_le_card_of_surjective _ (mergeSurjective R S h)

theorem equalOrbitCounts (h : ∀ x y, R x y → S x y) :
    orbitNumber R = orbitNumber S ↔ ∀ x y, S x y → R x y := by
  rw [← mergeInjective R S h]
  constructor
  · exact fun he => ((Nat.bijective_iff_surjective_and_card _).2
      ⟨mergeSurjective R S h, he⟩).1
  · exact fun hi => Nat.card_congr (Equiv.ofBijective _ ⟨hi, mergeSurjective R S h⟩)

theorem strictJump (h : ∀ x y, R x y → S x y) :
    orbitNumber S < orbitNumber R ↔ ∃ x y, S x y ∧ ¬ R x y := by
  rw [lt_iff_le_and_ne, and_iff_right (orbitRefinement R S h), ne_comm, Ne,
    equalOrbitCounts R S h]
  push Not
  rfl

end MalleConjectureAndStackyTamagawaSystems
