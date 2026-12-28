import GracefulTreeLabelingAndDecompositions.GtlModels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- Lengths p+1, q+1, r+1 are sorted. For unequal extremes run a
-- path between them and attach the remaining arm at the branch point.
def triple (p q r : ℕ) : Model :=
  if p = r then ⟨_,equalLegs 3 p⟩
  else ⟨_,onPair (p+1) (r+1) (arm (q+1)) 0⟩

theorem three_spider {p q r : ℕ} (u : p ≤ q) (v : q ≤ r) :
    Graceful (triple p q r).graph (p+q+r+3) := by
  unfold triple
  by_cases h : p = r
  · rw [ite_eq_left h]
    rw [show p+q+r+3 = (2+1)*(p+1) by omega]
    exact equal_legs 2 p
  · rw [ite_eq_right h]
    obtain ⟨g,h,z⟩ := arm_zero (q+1)
    rw [show p+q+r+3 = p+1+(r+1)+(q+1) by omega]
    exact attach_pair (by omega : p+1 < r+1) h z

theorem three_arm_tree {V : Type} {G : SimpleGraph V} {p q r : ℕ}
    (u : p ≤ q) (v : q ≤ r) (e : Matches G (triple p q r)) :
    Graceful G (p+q+r+3) := realize_model e (three_spider u v)

end GracefulTreeLabelingAndDecompositions
