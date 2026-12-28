import GracefulTreeLabelingAndDecompositions.GtlRankAlpha
import GracefulTreeLabelingAndDecompositions.GtlRankEndpoint
import GracefulTreeLabelingAndDecompositions.GtlRankException

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def ZeroPath (p q : ℕ) : Prop :=
  ∃ k f, IsAlpha (SimpleGraph.pathGraph (p+q+1)) (p+q) k f ∧ f ⟨p,by omega⟩ = 0

theorem zero_by_prefix {p q l : ℕ} (lo : p < l) (hi : l ≤ p+2)
    (b : Feasible (p+q+1-l) ((l-1)/2)) : ZeroPath p q := by
  obtain ⟨a,h,z⟩ := prescribed_endpoint _ _ b
  have s := ranks_prepend (l := l) h (by omega) z
  have t : l ≤ p+q+1 := by unfold Feasible at b; omega
  rw [Nat.add_sub_of_le t] at s
  refine ⟨_,_,ranked_alpha s p (by omega),?_⟩
  simp only [rankedLabel,prependRanks,lo,↓reduceIte]
  omega

theorem path_socket {p q : ℕ} (lt : p < q) : ZeroPath p q := by
  by_cases t : Feasible q (p/2)
  · apply zero_by_prefix (l := p+1) (by omega) (by omega)
    rwa [show p+q+1-(p+1) = q by omega,Nat.add_sub_cancel]
  by_cases b : p = 3
  · have e : q = 5 := by unfold Feasible at t; omega
    subst p q
    exact ⟨_,_,eight_alpha,rfl⟩
  apply zero_by_prefix (l := p+2) (by omega) (by omega)
  unfold Feasible at *
  omega

theorem path_equal_odd {p : ℕ} (h : p%2 = 1) : ZeroPath p p := by
  apply zero_by_prefix (l := p+1) (by omega) (by omega)
  unfold Feasible
  omega

end GracefulTreeLabelingAndDecompositions
