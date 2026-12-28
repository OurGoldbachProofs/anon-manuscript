import GracefulTreeLabelingAndDecompositions.GtlEvenDegree
import GracefulTreeLabelingAndDecompositions.GtlLengthSum
import GracefulTreeLabelingAndDecompositions.GtlResidues

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem IsGraceful.parity (h : IsGraceful G m f) (ev : ∀ x, Even (G.degree x)) :
    4 ∣ (m+1)*m := by
  rw [← h.twice_sum]
  have := even_iff_two_dvd.mp (sum_lengths_even f ev)
  omega

theorem rosa_parity (ev : ∀ x, Even (G.degree x)) (bad : m % 4 = 1 ∨ m % 4 = 2) :
    ¬Graceful G m := by
  rintro ⟨_,h⟩
  exact four_obstruction bad (h.parity ev)

theorem rosa_residues (ev : ∀ x, Even (G.degree x)) (h : Graceful G m) :
    m % 4 = 0 ∨ m % 4 = 3 := by
  have d : ¬(m % 4 = 1 ∨ m % 4 = 2) := fun b => rosa_parity ev b h
  omega

end GracefulTreeLabelingAndDecompositions
