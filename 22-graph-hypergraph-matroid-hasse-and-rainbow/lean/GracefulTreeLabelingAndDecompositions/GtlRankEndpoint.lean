import GracefulTreeLabelingAndDecompositions.GtlRankPrefix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def Feasible (q r : ℕ) := 2*r < q ∧ (r = 0 ∨ q ≠ 4*r+1)

theorem endpoint_prepend {q l r : ℕ} (p : 0 < l) (b : l ≤ q) (e : (l-1)/2 = r)
    (h : Endpoint (q-l) r) : Endpoint q r := by
  obtain ⟨a,s,w⟩ := h
  have t := ranks_prepend s p (w.trans e.symm)
  rw [Nat.add_sub_of_le b] at t
  exact ⟨_,t,by simp [prependRanks,p,e]⟩

theorem endpoint_small {q r : ℕ} (b : 4*r+2 ≤ q)
    (ih : ∀ n, n < q → ∀ k, Feasible n k → Endpoint n k) : Endpoint q r := by
  by_cases z : r = 0
  · subst r
    exact ⟨_,ranks_forward q,rfl⟩
  by_cases t : q = 6*r+2
  · apply endpoint_prepend (l := 2*r+2) (by omega) (by omega) (by omega)
    exact ih _ (by omega) r (by unfold Feasible; omega)
  · apply endpoint_prepend (l := 2*r+1) (by omega) (by omega) (by omega)
    exact ih _ (by omega) r (by unfold Feasible; omega)

theorem prescribed_endpoint (q r : ℕ) (b : Feasible q r) : Endpoint q r := by
  induction q using Nat.strong_induction_on generalizing r with
  | ind q ih =>
    unfold Feasible at b
    by_cases z : r = 0
    · subst r
      exact ⟨_,ranks_forward q,rfl⟩
    by_cases t : 4*r+2 ≤ q
    · exact endpoint_small t ih
    apply endpoint_reverse _ b.1
    exact endpoint_small (by omega) ih

end GracefulTreeLabelingAndDecompositions
