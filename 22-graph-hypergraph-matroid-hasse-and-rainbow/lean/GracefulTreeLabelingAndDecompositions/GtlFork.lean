import GracefulTreeLabelingAndDecompositions.GtlSmallCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- The hub is 0; the paths are 0-1-2, 0-3-4 and 0-5-6.
def fork : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun x y =>
    (x = 0 ∧ (y = 1 ∨ y = 3 ∨ y = 5)) ∨
    (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4) ∨ (x = 5 ∧ y = 6)

def forkLabel (i : Fin 7) := match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 3
  | 5 => 6
  | _ => 2

set_option synthInstance.maxSize 1024 in
theorem fork_graceful : IsGraceful fork 6 forkLabel := by
  unfold fork; apply graceful_of_finite <;> decide +kernel

theorem fork_tree : fork.IsTree := by
  apply fork_graceful.tree (by decide)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0,?_⟩
  have a : fork.Adj 0 1 := by unfold fork; decide
  have b : fork.Adj 0 3 := by unfold fork; decide
  have c : fork.Adj 0 5 := by unfold fork; decide
  intro x
  fin_cases x
  · exact SimpleGraph.Reachable.refl _
  · exact a.reachable
  · exact a.reachable.trans (SimpleGraph.Adj.reachable (by unfold fork; decide))
  · exact b.reachable
  · exact b.reachable.trans (SimpleGraph.Adj.reachable (by unfold fork; decide))
  · exact c.reachable
  · exact c.reachable.trans (SimpleGraph.Adj.reachable (by unfold fork; decide))

end GracefulTreeLabelingAndDecompositions
