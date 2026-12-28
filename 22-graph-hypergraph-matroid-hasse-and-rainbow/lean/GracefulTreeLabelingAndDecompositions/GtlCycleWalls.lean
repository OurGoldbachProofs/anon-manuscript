import GracefulTreeLabelingAndDecompositions.GtlRosaParity
import GracefulTreeLabelingAndDecompositions.GtlCycleEdges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem cycle_obstruction {n : ℕ} (p : 3 ≤ n) (b : n%4 = 1 ∨ n%4 = 2) :
    ¬ Graceful (SimpleGraph.cycleGraph n) n :=
  rosa_parity (fun v => by rw [cycle_degree p v]; exact even_two) b

theorem cycle_one_mod (q : ℕ) (p : 0 < q) :
    ¬ Graceful (SimpleGraph.cycleGraph (4*q+1)) (4*q+1) :=
  cycle_obstruction (by omega) (by omega)

theorem cycle_two_mod (q : ℕ) (p : 0 < q) :
    ¬ Graceful (SimpleGraph.cycleGraph (4*q+2)) (4*q+2) :=
  cycle_obstruction (by omega) (by omega)

theorem C5_not_graceful : ¬Graceful (SimpleGraph.cycleGraph 5) 5 :=
  cycle_one_mod 1 (by decide)

theorem C6_not_graceful : ¬Graceful (SimpleGraph.cycleGraph 6) 6 :=
  cycle_two_mod 1 (by decide)

end GracefulTreeLabelingAndDecompositions
