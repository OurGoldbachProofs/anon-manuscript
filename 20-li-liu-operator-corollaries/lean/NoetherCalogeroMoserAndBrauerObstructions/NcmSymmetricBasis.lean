import NoetherCalogeroMoserAndBrauerObstructions.NcmReconstruction
import NoetherCalogeroMoserAndBrauerObstructions.NcmCoordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix
variable (k : Type*) [Field k] (n : ℕ)

theorem symmetric_recovery (L : IntermediateField k (ratField k n))
    (h : ∀ i : Fin n, i.val ≠ 1 → spectralTuple k n i ∈ L)
    (he : (spectral (rootVar k n)).charpoly.coeff (n - 2) ∈ L) :
    symField k n ≤ L := by
  apply reconstruct_symmetric k n L _ (recover_traces k n L h)
  intro i
  by_cases e : i.val = n-2
  · rwa [e]
  exact recover_coefficients _ _ L h _ i.isLt e

theorem symmetric_basis (hn : 2 ≤ n) :
    symField k n = IntermediateField.adjoin k (Set.range (spectralTuple k n)) := by
  have h (i : Fin n) := IntermediateField.subset_adjoin k (Set.range (spectralTuple k n))
    (Set.mem_range_self i)
  apply le_antisymm
  · apply symmetric_recovery k n _ (fun i _ => h i)
    simpa [spectralTuple] using h ⟨1,by omega⟩
  · exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr (spectralTuple_mem k n))

theorem spectral_independence (hn : 2 ≤ n) :
    AlgebraicIndependent k (spectralTuple k n) :=
  (permFixed_transcendenceBasis k n ⊤ _ (symmetric_basis k n hn)).1

def orientedTuple (p : ratField k n) (i : Fin n) :=
  if i.val = 1 then p else spectralTuple k n i

theorem oriented_basis (hn : 2 ≤ n) (p : ratField k n) (hp : p ∈ altField k n)
    (hs : ∀ L : IntermediateField k (ratField k n), symField k n ≤ L → p ∈ L → altField k n ≤ L)
    (he : ∀ L : IntermediateField k (ratField k n), p ∈ L →
      (∀ i : Fin n, i.val ≠ 1 → spectralTuple k n i ∈ L) →
      (spectral (rootVar k n)).charpoly.coeff (n - 2) ∈ L) :
    altField k n = IntermediateField.adjoin k (Set.range (orientedTuple k n p)) := by
  let L := IntermediateField.adjoin k (Set.range (orientedTuple k n p))
  have h (i : Fin n) : orientedTuple k n p i ∈ L :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have h1 : p ∈ L := by simpa [orientedTuple] using h ⟨1,by omega⟩
  have ht : ∀ i : Fin n, i.val ≠ 1 → spectralTuple k n i ∈ L := by
    intro i hi
    simpa [orientedTuple, hi] using h i
  apply le_antisymm
  · exact hs L (symmetric_recovery k n L ht (he L h1 ht)) h1
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    unfold orientedTuple
    split
    · exact hp
    · exact symField_le_altField k n (spectralTuple_mem k n i)

end

end NoetherCalogeroMoserAndBrauerObstructions
