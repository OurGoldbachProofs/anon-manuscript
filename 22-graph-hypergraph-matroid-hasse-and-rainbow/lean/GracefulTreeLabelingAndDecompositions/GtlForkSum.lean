import Mathlib.Tactic.NormNum
import GracefulTreeLabelingAndDecompositions.GtlFork
import GracefulTreeLabelingAndDecompositions.GtlLengthSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem fork_sum {f : Fin 7 → ℕ} (h : IsGraceful fork 6 f) :
    gap (f 0) (f 1) +
    gap (f 1) (f 2) +
    gap (f 0) (f 3) +
    gap (f 3) (f 4) +
    gap (f 0) (f 5) +
    gap (f 5) (f 6) = 21 := by
  classical
  have a : fork.edgeFinset = {s(0,1),s(1,2),s(0,3),s(3,4),s(0,5),s(5,6)} := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      simp only [Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]
      revert x y
      unfold fork
      decide +kernel
  have r := h.sum_lengths
  rw [a,Finset.sum_range_id] at r
  norm_num [Finset.sum_insert,Sym2.eq_iff,weight_pair] at r
  omega

end GracefulTreeLabelingAndDecompositions
