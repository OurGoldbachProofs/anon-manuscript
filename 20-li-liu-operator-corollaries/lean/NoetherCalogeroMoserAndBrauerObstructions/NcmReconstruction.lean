import NoetherCalogeroMoserAndBrauerObstructions.NcmDescent
import NoetherCalogeroMoserAndBrauerObstructions.NcmLimitOrbit
import NoetherCalogeroMoserAndBrauerObstructions.NcmLimitSeparation
import NoetherCalogeroMoserAndBrauerObstructions.NcmFVieta

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix
variable (k : Type*) [Field k] (n : ℕ)

/-- Explicit rational recovery over any subfield containing the input data. -/
theorem reconstruct_symmetric (L : IntermediateField k (ratField k n))
    (hc : ∀ i : Fin n, (spectral (rootVar k n)).charpoly.coeff i.val ∈ L)
    (hb : ∀ i : Fin n, traceList (rootVar k n) i ∈ L) :
    symField k n ≤ L := by
  let c : ℕ → L := fun i => if h : i < n then ⟨_, hc ⟨i,h⟩⟩ else 0
  let v : Fin n → L := fun i => ⟨_, hb i⟩
  let f := algebraMap L (ratField k n)
  have hf : ∀ i : Fin n, f (c i.val) = (spectral (rootVar k n)).charpoly.coeff i.val := by
    intro i
    unfold c
    rw [dite_eq_left i.isLt]
    rfl
  have he : spectral (rootVar k n) * krylov (spectral (rootVar k n)) =
      krylov (spectral (rootVar k n)) * (shiftTable c).map f := by
    rw [map_shiftTable _ _ _ hf, companion_relation]
  obtain ⟨B,hB⟩ := spectral_descent f _ (rootVar_injective k n) (generic_cyclic k n)
    (generic_separation k n) _ v he rfl
  apply symField_le_of_charpoly
  intro i
  rw [hB, Polynomial.coeff_map]
  exact (B.charpoly.coeff i).property

end

end NoetherCalogeroMoserAndBrauerObstructions
