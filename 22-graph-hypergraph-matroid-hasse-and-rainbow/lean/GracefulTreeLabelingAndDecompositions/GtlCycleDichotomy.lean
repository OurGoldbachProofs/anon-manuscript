import GracefulTreeLabelingAndDecompositions.GtlCycleEven
import GracefulTreeLabelingAndDecompositions.GtlCycleOdd
import GracefulTreeLabelingAndDecompositions.GtlCycleWalls
import GracefulTreeLabelingAndDecompositions.GtlRosaMultiple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem cycle_classification {m : ℕ} (p : 3 ≤ m) :
    Graceful (SimpleGraph.cycleGraph m) m ↔ m%4 = 0 ∨ m%4 = 3 := by
  constructor
  · exact rosa_residues (fun x => by rw [cycle_degree p x]; exact even_two)
  · rintro (a|b)
    · obtain ⟨q,h,rfl⟩ : ∃ q, 0 < q ∧ m = 4*q := ⟨m/4,by omega,by omega⟩
      exact ⟨_,(cycle_four_alpha q h).toIsGraceful⟩
    · obtain ⟨q,rfl⟩ : ∃ q, m = 4*q+3 := ⟨m/4,by omega⟩
      exact ⟨_,cycle_three_mod q⟩

theorem cycle_four_decomposition (q : ℕ) (h : 0 < q) (r : ℕ) :
    Decomposes (SimpleGraph.cycleGraph (4*q)) (orbit ((cycle_four_alpha q h).starters r)) :=
  rosa_kfold (cycle_four_alpha q h) r

theorem cycle_three_decomposition (q : ℕ) :
    Decomposes (SimpleGraph.cycleGraph (4*q+3))
      (fun s : Fin (2*(4*q+3)+1) => orbit (cycle_three_mod q).starters ((),s)) :=
  rosa_cyclic (cycle_three_mod q)

end GracefulTreeLabelingAndDecompositions
