import GracefulTreeLabelingAndDecompositions.GtlSmallCertificate
import GracefulTreeLabelingAndDecompositions.GtlComplement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- Two leaves at 0 and the handle 0-3-4-5.
def broom : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨
    (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 5)

def broomLabel (x : Fin 6) := match x.val with
  | 0 => 0
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | 4 => 1
  | _ => 2

set_option synthInstance.maxSize 1024 in
theorem broom_graceful : IsGraceful broom 5 broomLabel := by
  unfold broom; apply graceful_of_finite <;> decide +kernel

theorem broom_tree : broom.IsTree := by
  apply broom_graceful.tree (by decide)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0,?_⟩
  have a : broom.Adj 0 3 := by unfold broom; decide
  have b : broom.Adj 3 4 := by unfold broom; decide
  intro x
  fin_cases x
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by unfold broom; decide)
  · exact SimpleGraph.Adj.reachable (by unfold broom; decide)
  · exact a.reachable
  · exact a.reachable.trans b.reachable
  · exact (a.reachable.trans b.reachable).trans (SimpleGraph.Adj.reachable (by unfold broom; decide))

end GracefulTreeLabelingAndDecompositions
