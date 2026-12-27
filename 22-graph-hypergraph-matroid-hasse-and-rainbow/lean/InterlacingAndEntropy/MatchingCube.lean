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
theorem cube_value {R : Type} [CommRing R] (x : R) :
    value cube univ x = x^8 - 12 * x^6 + 42 * x^4 - 44 * x^2 + 9 := by
  have h0 := value_empty cube x
  have h1 : value cube {7} x = x := by
    apply (evaluate_zero cube x (S := {7}) 7 h0 (by decide)).trans
    ring
  have h2 : value cube {6,7} x = x^2 - 1 := by
    apply (evaluate_one cube x (S := {6,7}) 6 7 h1 h0 (by decide)).trans
    ring
  have h3 : value cube {6} x = x := by
    apply (evaluate_zero cube x (S := {6}) 6 h0 (by decide)).trans
    ring
  have h4 : value cube {5,6,7} x = x^3 - 2 * x := by
    apply (evaluate_one cube x (S := {5,6,7}) 5 7 h2 h3 (by decide)).trans
    ring
  have h5 : value cube {5,7} x = x^2 - 1 := by
    apply (evaluate_one cube x (S := {5,7}) 5 7 h1 h0 (by decide)).trans
    ring
  have h6 : value cube {4,5,6,7} x = x^4 - 4 * x^2 + 2 := by
    apply (evaluate_two cube x (S := {4,5,6,7}) 4 5 6 h4 h2 h5 (by decide)).trans
    ring
  have h7 : value cube {4,6} x = x^2 - 1 := by
    apply (evaluate_one cube x (S := {4,6}) 4 6 h3 h0 (by decide)).trans
    ring
  have h8 : value cube {4,5,6} x = x^3 - 2 * x := by
    apply (evaluate_one cube x (S := {4,5,6}) 5 4 h7 h3 (by decide)).trans
    ring
  have h9 : value cube {3,4,5,6,7} x = x^5 - 5 * x^3 + 4 * x := by
    apply (evaluate_one cube x (S := {3,4,5,6,7}) 3 7 h6 h8 (by decide)).trans
    ring
  have h10 : value cube {4,5,7} x = x^3 - 2 * x := by
    apply (evaluate_one cube x (S := {4,5,7}) 4 5 h5 h1 (by decide)).trans
    ring
  have h11 : value cube {5} x = x := by
    apply (evaluate_zero cube x (S := {5}) 5 h0 (by decide)).trans
    ring
  have h12 : value cube {4,5} x = x^2 - 1 := by
    apply (evaluate_one cube x (S := {4,5}) 4 5 h11 h0 (by decide)).trans
    ring
  have h13 : value cube {3,4,5,7} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one cube x (S := {3,4,5,7}) 3 7 h10 h12 (by decide)).trans
    ring
  have h14 : value cube {2,3,4,5,6,7} x = x^6 - 7 * x^4 + 11 * x^2 - 3 := by
    apply (evaluate_two cube x (S := {2,3,4,5,6,7}) 2 3 6 h9 h6 h13 (by decide)).trans
    ring
  have h15 : value cube {2,4,5,6,7} x = x^5 - 5 * x^3 + 4 * x := by
    apply (evaluate_one cube x (S := {2,4,5,6,7}) 2 6 h6 h10 (by decide)).trans
    ring
  have h16 : value cube {3,6,7} x = x^3 - 2 * x := by
    apply (evaluate_one cube x (S := {3,6,7}) 3 7 h2 h3 (by decide)).trans
    ring
  have h17 : value cube {3,7} x = x^2 - 1 := by
    apply (evaluate_one cube x (S := {3,7}) 3 7 h1 h0 (by decide)).trans
    ring
  have h18 : value cube {2,3,6,7} x = x^4 - 4 * x^2 + 2 := by
    apply (evaluate_two cube x (S := {2,3,6,7}) 2 3 6 h16 h2 h17 (by decide)).trans
    ring
  have h19 : value cube {2,3,7} x = x^3 - 2 * x := by
    apply (evaluate_one cube x (S := {2,3,7}) 2 3 h17 h1 (by decide)).trans
    ring
  have h20 : value cube {2,3,4,6,7} x = x^5 - 5 * x^3 + 4 * x := by
    apply (evaluate_one cube x (S := {2,3,4,6,7}) 4 6 h18 h19 (by decide)).trans
    ring
  have h21 : value cube {1,2,3,4,5,6,7} x = x^7 - 9 * x^5 + 21 * x^3 - 11 * x := by
    apply (evaluate_two cube x (S := {1,2,3,4,5,6,7}) 1 3 5 h14 h15 h20 (by decide)).trans
    ring
  have h22 : value cube {4,6,7} x = x^3 - 2 * x := by
    apply (evaluate_one cube x (S := {4,6,7}) 4 6 h2 h1 (by decide)).trans
    ring
  have h23 : value cube {3,4,6,7} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one cube x (S := {3,4,6,7}) 3 7 h22 h7 (by decide)).trans
    ring
  have h24 : value cube {1,3,4,5,6,7} x = x^6 - 7 * x^4 + 11 * x^2 - 3 := by
    apply (evaluate_two cube x (S := {1,3,4,5,6,7}) 1 3 5 h9 h6 h23 (by decide)).trans
    ring
  have h25 : value cube {2,6} x = x^2 - 1 := by
    apply (evaluate_one cube x (S := {2,6}) 2 6 h3 h0 (by decide)).trans
    ring
  have h26 : value cube {2,3,6} x = x^3 - 2 * x := by
    apply (evaluate_one cube x (S := {2,3,6}) 3 2 h25 h3 (by decide)).trans
    ring
  have h27 : value cube {2,3,5,6,7} x = x^5 - 5 * x^3 + 4 * x := by
    apply (evaluate_one cube x (S := {2,3,5,6,7}) 5 7 h18 h26 (by decide)).trans
    ring
  have h28 : value cube {2,5,6,7} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one cube x (S := {2,5,6,7}) 2 6 h4 h5 (by decide)).trans
    ring
  have h29 : value cube {1,2,3,5,6,7} x = x^6 - 7 * x^4 + 11 * x^2 - 3 := by
    apply (evaluate_two cube x (S := {1,2,3,5,6,7}) 1 3 5 h27 h28 h18 (by decide)).trans
    ring
  have h30 : value cube univ x = x^8 - 12 * x^6 + 42 * x^4 - 44 * x^2 + 9 := by
    apply (evaluate_three cube x (S := univ) 0 1 2 4 h21 h14 h24 h29 (by decide)).trans
    ring
  exact h30

end InterlacingAndEntropy.Matching
