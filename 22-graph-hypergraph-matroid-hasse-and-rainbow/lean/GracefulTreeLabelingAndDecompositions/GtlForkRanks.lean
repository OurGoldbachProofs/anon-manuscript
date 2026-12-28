import GracefulTreeLabelingAndDecompositions.GtlLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem low_four {a b c d k : ℕ} (u : a ≤ k) (v : b ≤ k) (w : c ≤ k) (t : d ≤ k)
    (i : a ≠ b) (j : a ≠ c) (l : a ≠ d) (s : b ≠ c) (r : b ≠ d) (h : c ≠ d) :
    3 ≤ k ∧ (k = 3 → a+b+c+d = 6) := by omega

theorem high_three {a b c k : ℕ} (u : k < a) (v : k < b) (w : k < c)
    (x : a ≤ 6) (y : b ≤ 6) (z : c ≤ 6) (i : a ≠ b) (j : a ≠ c) (l : b ≠ c) :
    k ≤ 3 ∧ (k = 3 → a+b+c = 15) := by omega

end GracefulTreeLabelingAndDecompositions
