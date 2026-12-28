import GracefulTreeLabelingAndDecompositions.GtlSymmetry
import GracefulTreeLabelingAndDecompositions.GtlPathAlpha

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def equalLegs (d n : ℕ) := bouquet (SimpleGraph.pathGraph (n+1)) 0 d

theorem equal_legs_zero (d n : ℕ) :
    ∃ u, IsGraceful (equalLegs (d+1) n) ((d+1)*(n+1)) u ∧ u none = 0 := by
  have r := (path_alpha n).toIsGraceful
  have p := r.tree (Fintype.card_fin _) (SimpleGraph.connected_pathGraph_add_one _)
  obtain ⟨t⟩ := delta_color p
  exact bouquet_zero r t (a := 0) (by simp [zig]) d

theorem equal_legs (d n : ℕ) : Graceful (equalLegs (d+1) n) ((d+1)*(n+1)) := by
  obtain ⟨_,t,_⟩ := equal_legs_zero d n
  exact ⟨_,t⟩

theorem equal_legs_tree (d n : ℕ) : (equalLegs (d+1) n).IsTree := by
  obtain ⟨_,r⟩ := equal_legs d n
  refine r.tree ?_ (bouquet_connected 0 _ (SimpleGraph.connected_pathGraph_add_one _))
  simp

end GracefulTreeLabelingAndDecompositions
