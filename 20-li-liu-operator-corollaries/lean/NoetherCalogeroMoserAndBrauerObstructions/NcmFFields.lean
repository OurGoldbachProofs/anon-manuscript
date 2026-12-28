import NoetherCalogeroMoserAndBrauerObstructions.NcmFAction
import Mathlib.FieldTheory.Galois.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

variable (k : Type*) [Field k] (n : ℕ)

/-- Invariants under a specified subgroup of the full permutation group. -/
def permFixed (H : Subgroup (Equiv.Perm (Fin n))) : IntermediateField k (ratField k n) :=
  IntermediateField.fixedField (H.map (permAction k n))

theorem mem_permFixed (H : Subgroup (Equiv.Perm (Fin n))) (x : ratField k n) :
    x ∈ permFixed k n H ↔ ∀ σ ∈ H, permAction k n σ x = x := by
  rw [permFixed, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ hσ
    exact h _ ⟨σ, hσ, rfl⟩
  · rintro h _ ⟨σ, hσ, rfl⟩
    exact h σ hσ

def symField : IntermediateField k (ratField k n) := permFixed k n ⊤

def altField : IntermediateField k (ratField k n) := permFixed k n (alternatingGroup (Fin n))

theorem mem_symField (x : ratField k n) :
    x ∈ symField k n ↔ ∀ σ, permAction k n σ x = x := by
  simp only [symField, mem_permFixed, Subgroup.mem_top, forall_const]

theorem mem_altField (x : ratField k n) :
    x ∈ altField k n ↔ ∀ σ, Equiv.Perm.sign σ = 1 → permAction k n σ x = x := by
  simp only [altField, mem_permFixed, Equiv.Perm.mem_alternatingGroup]

theorem symField_le_altField : symField k n ≤ altField k n := by
  intro x hx
  exact (mem_altField k n x).2 fun σ _ => (mem_symField k n x).1 hx σ

theorem permFixed_antitone : Antitone (permFixed k n) := by
  intro H G h x hx
  exact (mem_permFixed k n H x).2 fun σ hσ => (mem_permFixed k n G x).1 hx σ (h hσ)

end

end NoetherCalogeroMoserAndBrauerObstructions
