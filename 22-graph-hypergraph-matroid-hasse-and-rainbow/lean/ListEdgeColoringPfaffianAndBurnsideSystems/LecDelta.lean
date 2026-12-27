import ListEdgeColoringPfaffianAndBurnsideSystems.LecDeltaColumns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Delta

variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime] (e : Option (I × Bool) ≃ Fin p)

/-- Removing paired differences leaves a factor independent of all row shifts
except their product. Reversed pairs contribute their fixed signs to the second product. -/
theorem paired_product (d x : I → ZMod p) :
    (∏ z ∈ chords e, difference e d x z) =
      (∏ i, d i) * ∏ z ∈ chords e, difference e 1 0 z := by
  rw [chords, Finset.prod_image (chord_injective e).injOn,
    Finset.prod_image (chord_injective e).injOn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => difference_chord e d x i

theorem split_vandermonde (d x : I → ZMod p) :
    (Matrix.vandermonde (col d x ∘ e.symm)).det =
      (∏ z ∈ rest e, difference e d x z) *
        ((∏ i, d i) * ∏ z ∈ chords e, difference e 1 0 z) := by
  rw [vandermonde_product, ← paired_product e d x, rest,
    Finset.prod_sdiff (chords_subset e)]
  rfl

variable [DecidableEq I]

/-- Summing the complete Vandermonde absorbs all affine shifts outside the
paired differences. No invertibility of the prescribed differences is assumed. -/
theorem sum_vandermonde (d : I → ZMod p) :
    (∑ x : I → ZMod p, (Matrix.vandermonde (col d x ∘ e.symm)).det) =
    (∏ i, d i) * ∑ x : I → ZMod p, (Matrix.vandermonde (col 1 x ∘ e.symm)).det := by
  simp only [split_vandermonde, ← Finset.sum_mul, sum_rest,
    Pi.one_apply, Finset.prod_const_one, one_mul]
  rw [mul_left_comm]

end Lec.Delta
