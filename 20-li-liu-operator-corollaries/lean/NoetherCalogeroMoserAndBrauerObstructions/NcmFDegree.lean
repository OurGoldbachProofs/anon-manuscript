import NoetherCalogeroMoserAndBrauerObstructions.NcmFFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Module

variable (k : Type*) [Field k] (n : ℕ)

/-- Artin's degree theorem applied directly to the finite image, without
assuming that the function field has finite dimension over its constants. -/
theorem permFixed_degree (H : Subgroup (Equiv.Perm (Fin n))) :
    finrank (permFixed k n H) (ratField k n) = Nat.card H := by
  classical
  let e := H.equivMapOfInjective (permAction k n) (permAction_injective k n)
  let : Fintype (H.map (permAction k n)) := Fintype.ofEquiv H e.toEquiv
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card (H.map (permAction k n)) (ratField k n)

theorem symField_degree :
    finrank (symField k n) (ratField k n) = Nat.card (Equiv.Perm (Fin n)) := by
  rw [symField, permFixed_degree, Nat.card_congr Subgroup.topEquiv.toEquiv]

theorem altField_degree :
    finrank (altField k n) (ratField k n) = Nat.card (alternatingGroup (Fin n)) :=
  permFixed_degree k n _

/-- The same tower as an intermediate field over the symmetric invariant field. -/
def altOverSym : IntermediateField (symField k n) (ratField k n) :=
  IntermediateField.extendScalars (symField_le_altField k n)

theorem altOverSym_degree (hn : 2 ≤ n) :
    finrank (symField k n) (altOverSym k n) = 2 := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  apply Nat.eq_of_mul_eq_mul_right (show 0 < finrank (altOverSym k n) (ratField k n) from
    (altField_degree k n).symm ▸ Nat.card_pos)
  rw [finrank_mul_finrank, symField_degree]
  change _ = 2 * finrank (altField k n) (ratField k n)
  rw [altField_degree, two_mul_nat_card_alternatingGroup]

end

end NoetherCalogeroMoserAndBrauerObstructions
