import GracefulTreeLabelingAndDecompositions.GtlSpiderPair
import GracefulTreeLabelingAndDecompositions.GtlPathCopies

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- Packaging permits different canonical vertex types for each set of arm lengths.
structure Model where
  carrier : Type
  graph : SimpleGraph carrier

def Matches {V : Type} (G : SimpleGraph V) (s : Model) : Prop := Nonempty (G ≃g s.graph)

theorem realize_model {V : Type} {G : SimpleGraph V} {s : Model} {m : ℕ}
    (e : Matches G s) (g : Graceful s.graph m) : Graceful G m := by
  obtain ⟨i⟩ := e
  obtain ⟨_,p⟩ := g
  exact ⟨_,pull_graceful i p⟩

def arm (r : ℕ) := SimpleGraph.pathGraph (r+1)

theorem arm_zero (r : ℕ) : ∃ f, IsGraceful (arm r) r f ∧ f 0 = 0 :=
  ⟨_,(path_alpha r).toIsGraceful,by simp [zig]⟩

theorem join_unequal {p q r s : ℕ} (b : p < q) (c : r < s) :
    Graceful (onPair p q (arm (r+s)) (⟨r,by omega⟩ : Fin (r+s+1))) (p+q+(r+s)) := by
  obtain ⟨_,_,h,z⟩ := path_socket c
  exact attach_pair b h.toIsGraceful z

end GracefulTreeLabelingAndDecompositions
