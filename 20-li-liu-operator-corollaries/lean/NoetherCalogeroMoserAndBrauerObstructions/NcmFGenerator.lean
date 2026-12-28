import NoetherCalogeroMoserAndBrauerObstructions.NcmFTrace
import NoetherCalogeroMoserAndBrauerObstructions.NcmFSymmetric
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

/-- Two traces reconstruct any alternating invariant. This formula is valid
in characteristic two as long as the chosen element has distinct conjugates. -/
theorem altField_le_of_generator (K : IntermediateField k (ratField k n))
    (hK : symField k n ≤ K) (p : ratField k n) (hp : p ∈ altField k n) (hmem : p ∈ K)
    (τ : Equiv.Perm (Fin n)) (hτ : sign τ = -1) (hsep : permAction k n τ p ≠ p) :
    altField k n ≤ K := by
  intro x hx
  let q := permAction k n τ p
  let y := permAction k n τ x
  have hq : q ∈ K := by
    have h := K.sub_mem (hK (quadratic_trace_mem k n p hp τ hτ)) hmem
    rw [add_sub_cancel_left] at h
    exact h
  have hu : x + y ∈ K := hK (quadratic_trace_mem k n x hx τ hτ)
  have hv : x * p + y * q ∈ K := by
    have h := hK (quadratic_trace_mem k n (x * p) ((altField k n).mul_mem hx hp) τ hτ)
    rw [map_mul] at h
    exact h
  have heq : x = (x * p + y * q - (x + y) * q) / (p - q) := by
    apply (eq_div_iff (sub_ne_zero.mpr hsep.symm)).mpr
    ring
  rw [heq]
  exact K.div_mem (K.sub_mem hv (K.mul_mem hu hq)) (K.sub_mem hmem hq)

theorem altField_eq_adjoin_generator (p : ratField k n) (hp : p ∈ altField k n)
    (τ : Equiv.Perm (Fin n)) (hτ : sign τ = -1) (hsep : permAction k n τ p ≠ p) :
    altField k n = IntermediateField.adjoin k (insert p (Set.range (elemVar k n))) := by
  let K := IntermediateField.adjoin k (insert p (Set.range (elemVar k n)))
  have hK := IntermediateField.subset_adjoin k (insert p (Set.range (elemVar k n)))
  apply le_antisymm
  · exact altField_le_of_generator k n K ((symField_le_iff k n K).2 fun i =>
      hK (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p hp (hK (Set.mem_insert _ _)) τ hτ hsep
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hp
    · exact symField_le_altField k n (elemVar_mem k n i)

end

end NoetherCalogeroMoserAndBrauerObstructions
