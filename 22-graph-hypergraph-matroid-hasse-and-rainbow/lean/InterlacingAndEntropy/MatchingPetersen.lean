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
theorem petersen_value {R : Type} [CommRing R] (x : R) :
    value petersen univ x = x^10 - 15 * x^8 + 75 * x^6 - 145 * x^4 + 90 * x^2 - 6 := by
  have h0 := value_empty petersen x
  have h1 : value petersen {9} x = x := by
    apply (evaluate_zero petersen x (S := {9}) 9 h0 (by decide)).trans
    ring
  have h2 : value petersen {6,9} x = x^2 - 1 := by
    apply (evaluate_one petersen x (S := {6,9}) 6 9 h1 h0 (by decide)).trans
    ring
  have h3 : value petersen {6,8,9} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {6,8,9}) 8 6 h2 h1 (by decide)).trans
    ring
  have h4 : value petersen {8} x = x := by
    apply (evaluate_zero petersen x (S := {8}) 8 h0 (by decide)).trans
    ring
  have h5 : value petersen {6,8} x = x^2 - 1 := by
    apply (evaluate_one petersen x (S := {6,8}) 6 8 h4 h0 (by decide)).trans
    ring
  have h6 : value petersen {6,7,8,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {6,7,8,9}) 7 9 h3 h5 (by decide)).trans
    ring
  have h7 : value petersen {7,9} x = x^2 - 1 := by
    apply (evaluate_one petersen x (S := {7,9}) 7 9 h1 h0 (by decide)).trans
    ring
  have h8 : value petersen {7} x = x := by
    apply (evaluate_zero petersen x (S := {7}) 7 h0 (by decide)).trans
    ring
  have h9 : value petersen {6,7,9} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {6,7,9}) 6 9 h7 h8 (by decide)).trans
    ring
  have h10 : value petersen {5,6,7,8,9} x = x^5 - 5 * x^3 + 5 * x := by
    apply (evaluate_two petersen x (S := {5,6,7,8,9}) 5 7 8 h6 h3 h9 (by decide)).trans
    ring
  have h11 : value petersen {5,8} x = x^2 - 1 := by
    apply (evaluate_one petersen x (S := {5,8}) 5 8 h4 h0 (by decide)).trans
    ring
  have h12 : value petersen {5,7,8} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {5,7,8}) 7 5 h11 h4 (by decide)).trans
    ring
  have h13 : value petersen {5,7} x = x^2 - 1 := by
    apply (evaluate_one petersen x (S := {5,7}) 5 7 h8 h0 (by decide)).trans
    ring
  have h14 : value petersen {5,6,7,8} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {5,6,7,8}) 6 8 h12 h13 (by decide)).trans
    ring
  have h15 : value petersen {4,5,6,7,8,9} x = x^6 - 6 * x^4 + 8 * x^2 - 1 := by
    apply (evaluate_one petersen x (S := {4,5,6,7,8,9}) 4 9 h10 h14 (by decide)).trans
    ring
  have h16 : value petersen {5,6,7,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {5,6,7,9}) 5 7 h9 h2 (by decide)).trans
    ring
  have h17 : value petersen {5,6,7} x = x^3 - x := by
    apply (evaluate_zero petersen x (S := {5,6,7}) 6 h13 (by decide)).trans
    ring
  have h18 : value petersen {4,5,6,7,9} x = x^5 - 4 * x^3 + 2 * x := by
    apply (evaluate_one petersen x (S := {4,5,6,7,9}) 4 9 h16 h17 (by decide)).trans
    ring
  have h19 : value petersen {3,4,5,6,7,8,9} x = x^7 - 8 * x^5 + 17 * x^3 - 8 * x := by
    apply (evaluate_two petersen x (S := {3,4,5,6,7,8,9}) 3 4 8 h15 h10 h18 (by decide)).trans
    ring
  have h20 : value petersen {4,6,8,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {4,6,8,9}) 4 9 h3 h5 (by decide)).trans
    ring
  have h21 : value petersen {6} x = x := by
    apply (evaluate_zero petersen x (S := {6}) 6 h0 (by decide)).trans
    ring
  have h22 : value petersen {4,6,9} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {4,6,9}) 4 9 h2 h21 (by decide)).trans
    ring
  have h23 : value petersen {3,4,6,8,9} x = x^5 - 5 * x^3 + 5 * x := by
    apply (evaluate_two petersen x (S := {3,4,6,8,9}) 3 4 8 h20 h3 h22 (by decide)).trans
    ring
  have h24 : value petersen {3,4,6,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {3,4,6,9}) 3 4 h22 h2 (by decide)).trans
    ring
  have h25 : value petersen {3,4,5,6,8,9} x = x^6 - 6 * x^4 + 8 * x^2 - 1 := by
    apply (evaluate_one petersen x (S := {3,4,5,6,8,9}) 5 8 h23 h24 (by decide)).trans
    ring
  have h26 : value petersen {2,3,4,5,6,7,8,9} x = x^8 - 10 * x^6 + 29 * x^4 - 24 * x^2 + 2 := by
    apply (evaluate_two petersen x (S := {2,3,4,5,6,7,8,9}) 2 3 7 h19 h15 h25 (by decide)).trans
    ring
  have h27 : value petersen {5,7,9} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {5,7,9}) 5 7 h7 h1 (by decide)).trans
    ring
  have h28 : value petersen {5,7,8,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {5,7,8,9}) 8 5 h27 h7 (by decide)).trans
    ring
  have h29 : value petersen {4,5,7,8,9} x = x^5 - 4 * x^3 + 3 * x := by
    apply (evaluate_one petersen x (S := {4,5,7,8,9}) 4 9 h28 h12 (by decide)).trans
    ring
  have h30 : value petersen {4,5,7,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {4,5,7,9}) 4 9 h27 h13 (by decide)).trans
    ring
  have h31 : value petersen {3,4,5,7,8,9} x = x^6 - 6 * x^4 + 9 * x^2 - 2 := by
    apply (evaluate_two petersen x (S := {3,4,5,7,8,9}) 3 4 8 h29 h28 h30 (by decide)).trans
    ring
  have h32 : value petersen {4,9} x = x^2 - 1 := by
    apply (evaluate_one petersen x (S := {4,9}) 4 9 h1 h0 (by decide)).trans
    ring
  have h33 : value petersen {3,4,9} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {3,4,9}) 3 4 h32 h1 (by decide)).trans
    ring
  have h34 : value petersen {3,4,8,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {3,4,8,9}) 8 3 h33 h32 (by decide)).trans
    ring
  have h35 : value petersen {3,4,5,8,9} x = x^5 - 4 * x^3 + 3 * x := by
    apply (evaluate_one petersen x (S := {3,4,5,8,9}) 5 8 h34 h33 (by decide)).trans
    ring
  have h36 : value petersen {2,3,4,5,7,8,9} x = x^7 - 8 * x^5 + 17 * x^3 - 8 * x := by
    apply (evaluate_two petersen x (S := {2,3,4,5,7,8,9}) 2 3 7 h31 h29 h35 (by decide)).trans
    ring
  have h37 : value petersen {1,2,3,4,5,6,7,8,9} x = x^9 - 12 * x^7 + 45 * x^5 - 58 * x^3 + 18 * x := by
    apply (evaluate_two petersen x (S := {1,2,3,4,5,6,7,8,9}) 1 2 6 h26 h19 h36 (by decide)).trans
    ring
  have h38 : value petersen {3,5,6,7,8,9} x = x^6 - 6 * x^4 + 8 * x^2 - 1 := by
    apply (evaluate_one petersen x (S := {3,5,6,7,8,9}) 3 8 h10 h16 (by decide)).trans
    ring
  have h39 : value petersen {5,6,8,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {5,6,8,9}) 5 8 h3 h2 (by decide)).trans
    ring
  have h40 : value petersen {5,6,9} x = x^3 - x := by
    apply (evaluate_zero petersen x (S := {5,6,9}) 5 h2 (by decide)).trans
    ring
  have h41 : value petersen {3,5,6,8,9} x = x^5 - 4 * x^3 + 2 * x := by
    apply (evaluate_one petersen x (S := {3,5,6,8,9}) 3 8 h39 h40 (by decide)).trans
    ring
  have h42 : value petersen {2,3,5,6,7,8,9} x = x^7 - 8 * x^5 + 17 * x^3 - 8 * x := by
    apply (evaluate_two petersen x (S := {2,3,5,6,7,8,9}) 2 3 7 h38 h10 h41 (by decide)).trans
    ring
  have h43 : value petersen {3,5,7,8} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {3,5,7,8}) 3 8 h12 h13 (by decide)).trans
    ring
  have h44 : value petersen {5} x = x := by
    apply (evaluate_zero petersen x (S := {5}) 5 h0 (by decide)).trans
    ring
  have h45 : value petersen {3,5,8} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {3,5,8}) 3 8 h11 h44 (by decide)).trans
    ring
  have h46 : value petersen {2,3,5,7,8} x = x^5 - 5 * x^3 + 5 * x := by
    apply (evaluate_two petersen x (S := {2,3,5,7,8}) 2 3 7 h43 h12 h45 (by decide)).trans
    ring
  have h47 : value petersen {2,3,5,8} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {2,3,5,8}) 2 3 h45 h11 (by decide)).trans
    ring
  have h48 : value petersen {2,3,5,7,8,9} x = x^6 - 6 * x^4 + 8 * x^2 - 1 := by
    apply (evaluate_one petersen x (S := {2,3,5,7,8,9}) 9 7 h46 h47 (by decide)).trans
    ring
  have h49 : value petersen {1,2,3,5,6,7,8,9} x = x^8 - 10 * x^6 + 29 * x^4 - 24 * x^2 + 2 := by
    apply (evaluate_two petersen x (S := {1,2,3,5,6,7,8,9}) 1 2 6 h42 h38 h48 (by decide)).trans
    ring
  have h50 : value petersen {3,6,8} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {3,6,8}) 3 8 h5 h21 (by decide)).trans
    ring
  have h51 : value petersen {3,4,6,8} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {3,4,6,8}) 4 3 h50 h5 (by decide)).trans
    ring
  have h52 : value petersen {3,4,6,7,8,9} x = x^6 - 6 * x^4 + 8 * x^2 - 1 := by
    apply (evaluate_one petersen x (S := {3,4,6,7,8,9}) 7 9 h23 h51 (by decide)).trans
    ring
  have h53 : value petersen {6,7,8} x = x^3 - x := by
    apply (evaluate_zero petersen x (S := {6,7,8}) 7 h5 (by decide)).trans
    ring
  have h54 : value petersen {4,6,7,8,9} x = x^5 - 4 * x^3 + 2 * x := by
    apply (evaluate_one petersen x (S := {4,6,7,8,9}) 4 9 h6 h53 (by decide)).trans
    ring
  have h55 : value petersen {2,3,4,6,7,8,9} x = x^7 - 8 * x^5 + 17 * x^3 - 8 * x := by
    apply (evaluate_two petersen x (S := {2,3,4,6,7,8,9}) 2 3 7 h52 h54 h23 (by decide)).trans
    ring
  have h56 : value petersen {4,7,9} x = x^3 - 2 * x := by
    apply (evaluate_one petersen x (S := {4,7,9}) 4 9 h7 h8 (by decide)).trans
    ring
  have h57 : value petersen {3,4,7,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {3,4,7,9}) 3 4 h56 h7 (by decide)).trans
    ring
  have h58 : value petersen {2,3,4,7,9} x = x^5 - 5 * x^3 + 5 * x := by
    apply (evaluate_two petersen x (S := {2,3,4,7,9}) 2 3 7 h57 h56 h33 (by decide)).trans
    ring
  have h59 : value petersen {2,4,7,9} x = x^4 - 3 * x^2 + 1 := by
    apply (evaluate_one petersen x (S := {2,4,7,9}) 2 7 h56 h32 (by decide)).trans
    ring
  have h60 : value petersen {2,3,4,7,8,9} x = x^6 - 6 * x^4 + 8 * x^2 - 1 := by
    apply (evaluate_one petersen x (S := {2,3,4,7,8,9}) 8 3 h58 h59 (by decide)).trans
    ring
  have h61 : value petersen {1,2,3,4,6,7,8,9} x = x^8 - 10 * x^6 + 29 * x^4 - 24 * x^2 + 2 := by
    apply (evaluate_two petersen x (S := {1,2,3,4,6,7,8,9}) 1 2 6 h55 h52 h60 (by decide)).trans
    ring
  have h62 : value petersen univ x = x^10 - 15 * x^8 + 75 * x^6 - 145 * x^4 + 90 * x^2 - 6 := by
    apply (evaluate_three petersen x (S := univ) 0 1 4 5 h37 h26 h49 h61 (by decide)).trans
    ring
  exact h62

end InterlacingAndEntropy.Matching
