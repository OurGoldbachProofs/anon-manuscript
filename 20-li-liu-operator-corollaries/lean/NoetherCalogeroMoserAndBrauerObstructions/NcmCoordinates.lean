import NoetherCalogeroMoserAndBrauerObstructions.NcmParity
import NoetherCalogeroMoserAndBrauerObstructions.NcmInvariant
import NoetherCalogeroMoserAndBrauerObstructions.NcmTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix
variable (k : Type*) [Field k] (n : ℕ)

/-- Even positions contain moments and odd positions contain spectral coefficients.
The first odd position will be replaced by an orientation coordinate. -/
def spectralTuple (i : Fin n) : ratField k n :=
  if i.val % 2 = 0 then traceList (rootVar k n) i
  else (spectral (rootVar k n)).charpoly.coeff (n - (i.val+1))

theorem spectralTuple_mem (i : Fin n) :
    spectralTuple k n i ∈ symField k n := by
  unfold spectralTuple
  split
  · exact spectral_trace_mem _ _ _
  · exact charpoly_invariant _ _ _

theorem recover_traces (L : IntermediateField k (ratField k n))
    (h : ∀ i : Fin n, i.val ≠ 1 → spectralTuple k n i ∈ L) (i : Fin n) :
    traceList (rootVar k n) i ∈ L := by
  by_cases e : i.val % 2 = 0
  · simpa only [spectralTuple, e, ↓reduceIte] using h i (by omega)
  · unfold traceList
    rw [show i.val = 2 * (i.val / 2) + 1 by omega, spectral_odd_trace _ (rootVar_injective k n)]
    exact L.zero_mem

theorem recover_coefficients (L : IntermediateField k (ratField k n))
    (h : ∀ i : Fin n, i.val ≠ 1 → spectralTuple k n i ∈ L)
    (t : ℕ) (ht : t < n) (he : t ≠ n - 2) :
    (spectral (rootVar k n)).charpoly.coeff t ∈ L := by
  by_cases e : (n-t) % 2 = 0
  · let i : Fin n := ⟨n-t-1, by omega⟩
    have hi : i.val = n-t-1 := rfl
    have p := h i (by omega)
    rw [spectralTuple, ite_eq_right (by omega), show n - (i.val + 1) = t by omega] at p
    exact p
  · have p := odd_coeff_zero (rootVar k n) (t := n-t) (by rw [Fintype.card_fin]; omega)
      ⟨(n-t)/2, by omega⟩
    rw [Fintype.card_fin, Nat.sub_sub_self ht.le] at p
    rw [p]
    exact L.zero_mem

end

end NoetherCalogeroMoserAndBrauerObstructions
