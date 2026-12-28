import MalleConjectureAndStackyTamagawaSystems.MstInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {k : Type} [Field k] [NumberField k] {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} {E : Type} (F : FieldCatalogue k G E)

theorem fieldMonotone {Ω Ω' : Set E} (h : Ω ⊆ Ω') (X : ℝ) :
    FieldCount F Ω' X ≤ FieldCount F Ω X :=
  Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right h)
    ((F.bounded X).subset Set.sdiff_subset)

theorem fieldPartition (Ω : Set E) (X : ℝ) :
    FieldCount F Ω X + FieldCount F Ωᶜ X = FieldCount F ∅ X := by
  let s : Set E := {x | (F.height x : ℝ) ≤ X}
  have h : s \ (s \ Ωᶜ) = s \ Ω := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_compl_iff]
    tauto
  have e := Set.ncard_sdiff_add_ncard_of_subset (show s \ Ωᶜ ⊆ s from Set.sdiff_subset)
    (F.bounded X)
  rw [h] at e
  simpa only [FieldCount,Set.sdiff_empty] using e

end MalleConjectureAndStackyTamagawaSystems
