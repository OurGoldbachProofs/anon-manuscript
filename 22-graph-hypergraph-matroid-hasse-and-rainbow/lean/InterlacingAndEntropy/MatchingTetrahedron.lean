module
public import InterlacingAndEntropy.MatchingSmallGraphs

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Matching
open Finset

set_option maxHeartbeats 3000000 in
theorem tetrahedron_value {R : Type} [CommRing R] (x : R) :
    value tetrahedron univ x = x^4 - 6 * x^2 + 3 := by
  have h0 := value_empty tetrahedron x
  have h1 : value tetrahedron {3} x = x := by
    apply (evaluate_zero tetrahedron x (S := {3}) 3 h0 (by decide)).trans
    ring
  have h2 : value tetrahedron {2,3} x = x^2 - 1 := by
    apply (evaluate_one tetrahedron x (S := {2,3}) 2 3 h1 h0 (by decide)).trans
    ring
  have h3 : value tetrahedron {2} x = x := by
    apply (evaluate_zero tetrahedron x (S := {2}) 2 h0 (by decide)).trans
    ring
  have h4 : value tetrahedron {1,2,3} x = x^3 - 3 * x := by
    apply (evaluate_two tetrahedron x (S := {1,2,3}) 1 2 3 h2 h1 h3 (by decide)).trans
    ring
  have h5 : value tetrahedron {1,3} x = x^2 - 1 := by
    apply (evaluate_one tetrahedron x (S := {1,3}) 1 3 h1 h0 (by decide)).trans
    ring
  have h6 : value tetrahedron {1,2} x = x^2 - 1 := by
    apply (evaluate_one tetrahedron x (S := {1,2}) 1 2 h3 h0 (by decide)).trans
    ring
  have h7 : value tetrahedron univ x = x^4 - 6 * x^2 + 3 := by
    apply (evaluate_three tetrahedron x (S := univ) 0 1 2 3 h4 h2 h5 h6 (by decide)).trans
    ring
  exact h7

end InterlacingAndEntropy.Matching
