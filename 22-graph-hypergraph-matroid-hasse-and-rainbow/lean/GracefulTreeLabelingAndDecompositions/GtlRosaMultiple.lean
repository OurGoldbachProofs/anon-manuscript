import GracefulTreeLabelingAndDecompositions.GtlRosaCyclic
import GracefulTreeLabelingAndDecompositions.GtlEdgeCount
import GracefulTreeLabelingAndDecompositions.GtlRosaStretch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem rosa_kfold (h : IsAlpha G m k f) (r : ℕ) :
    Decomposes G (orbit (h.starters r)) := starters_decompose _

theorem rosa_copy_count (r n : ℕ) :
    Fintype.card (Fin r × Fin (2*(r*n)+1)) = r * (2*(r*n)+1) := by simp

theorem rosa_edge_count (r n : ℕ) :
    Fintype.card (Fin r × Fin (2*(r*n)+1)) * n = Nat.choose (2*(r*n)+1) 2 := by
  rw [rosa_copy_count,Nat.choose_two_right, Nat.add_sub_cancel]
  have t : (2*(r*n)+1)*(2*(r*n)) = r*(2*(r*n)+1)*n*2 := by ring
  rw [t,Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem rosa_total [Fintype G.edgeSet] (h : IsAlpha G m k f) (r : ℕ) :
    Fintype.card (Fin r × Fin (2*(r*m)+1)) * G.edgeFinset.card =
    Nat.choose (2*(r*m)+1) 2 := by
  rw [h.toIsGraceful.edge_count,rosa_edge_count]

end GracefulTreeLabelingAndDecompositions
