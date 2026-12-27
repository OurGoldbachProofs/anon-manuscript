import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbLucas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Certificates

theorem lucas_101 : Nat.Prime 101 := by
  apply lucas_certificate 2 7 [(2, 2), (5, 2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_103 : Nat.Prime 103 := by
  apply lucas_certificate 5 7 [(2, 1), (3, 1), (17, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_53 : Nat.Prime 53 := by
  apply lucas_certificate 2 6 [(2, 2), (13, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_107 : Nat.Prime 107 := by
  apply lucas_certificate 2 7 [(2, 1), (53, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_53⟩
  · decide +kernel

theorem lucas_109 : Nat.Prime 109 := by
  apply lucas_certificate 6 7 [(2, 2), (3, 3)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_113 : Nat.Prime 113 := by
  apply lucas_certificate 3 7 [(2, 4), (7, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_127 : Nat.Prime 127 := by
  apply lucas_certificate 3 7 [(2, 1), (3, 2), (7, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_131 : Nat.Prime 131 := by
  apply lucas_certificate 2 8 [(2, 1), (5, 1), (13, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_181 : Nat.Prime 181 := by
  apply lucas_certificate 2 8 [(2, 2), (3, 2), (5, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_1861 : Nat.Prime 1861 := by
  apply lucas_certificate 2 11 [(2, 2), (3, 1), (5, 1), (31, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_139 : Nat.Prime 139 := by
  apply lucas_certificate 2 8 [(2, 1), (3, 1), (23, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_557 : Nat.Prime 557 := by
  apply lucas_certificate 2 10 [(2, 2), (139, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_139⟩
  · decide +kernel

theorem lucas_26737 : Nat.Prime 26737 := by
  apply lucas_certificate 10 15 [(2, 4), (3, 1), (557, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_557⟩
  · decide +kernel

theorem lucas_41 : Nat.Prime 41 := by
  apply lucas_certificate 6 6 [(2, 3), (5, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_59 : Nat.Prime 59 := by
  apply lucas_certificate 2 6 [(2, 1), (29, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_67733 : Nat.Prime 67733 := by
  apply lucas_certificate 2 17 [(2, 2), (7, 1), (41, 1), (59, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_41, lucas_59⟩
  · decide +kernel

theorem lucas_1152921504606847291 : Nat.Prime 1152921504606847291 := by
  apply lucas_certificate 2 61 [(2, 1), (3, 3), (5, 1), (7, 1), (181, 1), (1861, 1), (26737, 1), (67733, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, lucas_181, lucas_1861, lucas_26737, lucas_67733⟩
  · decide +kernel

theorem lucas_89 : Nat.Prime 89 := by
  apply lucas_certificate 3 7 [(2, 3), (11, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_1429 : Nat.Prime 1429 := by
  apply lucas_certificate 6 11 [(2, 2), (3, 1), (7, 1), (17, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_5717 : Nat.Prime 5717 := by
  apply lucas_certificate 2 13 [(2, 2), (1429, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_1429⟩
  · decide +kernel

theorem lucas_607 : Nat.Prime 607 := by
  apply lucas_certificate 3 10 [(2, 1), (3, 1), (101, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_101⟩
  · decide +kernel

theorem lucas_6031153 : Nat.Prime 6031153 := by
  apply lucas_certificate 5 23 [(2, 4), (3, 3), (23, 1), (607, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_607⟩
  · decide +kernel

theorem lucas_1152921504606847301 : Nat.Prime 1152921504606847301 := by
  apply lucas_certificate 2 61 [(2, 2), (5, 2), (13, 1), (17, 2), (89, 1), (5717, 1), (6031153, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, lucas_89, lucas_5717, lucas_6031153⟩
  · decide +kernel

theorem lucas_151 : Nat.Prime 151 := by
  apply lucas_certificate 6 8 [(2, 1), (3, 1), (5, 2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_6947 : Nat.Prime 6947 := by
  apply lucas_certificate 2 13 [(2, 1), (23, 1), (151, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_151⟩
  · decide +kernel

theorem lucas_332201 : Nat.Prime 332201 := by
  apply lucas_certificate 3 19 [(2, 3), (5, 2), (11, 1), (151, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_151⟩
  · decide +kernel

theorem lucas_277 : Nat.Prime 277 := by
  apply lucas_certificate 5 9 [(2, 2), (3, 1), (23, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_62603 : Nat.Prime 62603 := by
  apply lucas_certificate 2 16 [(2, 1), (113, 1), (277, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_113, lucas_277⟩
  · decide +kernel

theorem lucas_125207 : Nat.Prime 125207 := by
  apply lucas_certificate 5 17 [(2, 1), (62603, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_62603⟩
  · decide +kernel

theorem lucas_1152921504606847711 : Nat.Prime 1152921504606847711 := by
  apply lucas_certificate 3 61 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (6947, 1), (332201, 1), (125207, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, by decide, lucas_6947, lucas_332201, lucas_125207⟩
  · decide +kernel

theorem lucas_47 : Nat.Prime 47 := by
  apply lucas_certificate 5 6 [(2, 1), (23, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_283 : Nat.Prime 283 := by
  apply lucas_certificate 3 9 [(2, 1), (3, 1), (47, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_47⟩
  · decide +kernel

theorem lucas_102673 : Nat.Prime 102673 := by
  apply lucas_certificate 5 17 [(2, 4), (3, 2), (23, 1), (31, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_10499 : Nat.Prime 10499 := by
  apply lucas_certificate 2 14 [(2, 1), (29, 1), (181, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_181⟩
  · decide +kernel

theorem lucas_9134131 : Nat.Prime 9134131 := by
  apply lucas_certificate 2 24 [(2, 1), (3, 1), (5, 1), (29, 1), (10499, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, lucas_10499⟩
  · decide +kernel

theorem lucas_1152921504606848377 : Nat.Prime 1152921504606848377 := by
  apply lucas_certificate 5 61 [(2, 3), (3, 1), (181, 1), (283, 1), (102673, 1), (9134131, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_181, lucas_283, lucas_102673, lucas_9134131⟩
  · decide +kernel

theorem lucas_97 : Nat.Prime 97 := by
  apply lucas_certificate 5 7 [(2, 5), (3, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_1667 : Nat.Prime 1667 := by
  apply lucas_certificate 2 11 [(2, 1), (7, 2), (17, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_200041 : Nat.Prime 200041 := by
  apply lucas_certificate 11 18 [(2, 3), (3, 1), (5, 1), (1667, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_1667⟩
  · decide +kernel

theorem lucas_881 : Nat.Prime 881 := by
  apply lucas_certificate 3 10 [(2, 4), (5, 1), (11, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_6829513 : Nat.Prime 6829513 := by
  apply lucas_certificate 5 23 [(2, 3), (3, 1), (17, 1), (19, 1), (881, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, lucas_881⟩
  · decide +kernel

theorem lucas_1152921504606848701 : Nat.Prime 1152921504606848701 := by
  apply lucas_certificate 10 61 [(2, 2), (3, 1), (5, 2), (29, 1), (97, 1), (200041, 1), (6829513, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, lucas_97, lucas_200041, lucas_6829513⟩
  · decide +kernel

theorem lucas_137 : Nat.Prime 137 := by
  apply lucas_certificate 3 8 [(2, 3), (17, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_197 : Nat.Prime 197 := by
  apply lucas_certificate 2 8 [(2, 2), (7, 2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_4651 : Nat.Prime 4651 := by
  apply lucas_certificate 3 13 [(2, 1), (3, 1), (5, 2), (31, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_1288543 : Nat.Prime 1288543 := by
  apply lucas_certificate 3 21 [(2, 1), (3, 1), (19, 1), (89, 1), (127, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_89, lucas_127⟩
  · decide +kernel

theorem lucas_1152921504606848857 : Nat.Prime 1152921504606848857 := by
  apply lucas_certificate 5 61 [(2, 3), (3, 4), (11, 1), (137, 1), (197, 1), (4651, 1), (1288543, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_137, lucas_197, lucas_4651, lucas_1288543⟩
  · decide +kernel

theorem lucas_83 : Nat.Prime 83 := by
  apply lucas_certificate 2 7 [(2, 1), (41, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_41⟩
  · decide +kernel

theorem lucas_1993 : Nat.Prime 1993 := by
  apply lucas_certificate 5 11 [(2, 3), (3, 1), (83, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_83⟩
  · decide +kernel

theorem lucas_61 : Nat.Prime 61 := by
  apply lucas_certificate 2 6 [(2, 2), (3, 1), (5, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_367 : Nat.Prime 367 := by
  apply lucas_certificate 6 9 [(2, 1), (3, 1), (61, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_61⟩
  · decide +kernel

theorem lucas_2203 : Nat.Prime 2203 := by
  apply lucas_certificate 5 12 [(2, 1), (3, 1), (367, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_367⟩
  · decide +kernel

theorem lucas_3291283 : Nat.Prime 3291283 := by
  apply lucas_certificate 2 22 [(2, 1), (3, 2), (83, 1), (2203, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_83, lucas_2203⟩
  · decide +kernel

theorem lucas_233 : Nat.Prime 233 := by
  apply lucas_certificate 3 8 [(2, 3), (29, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_467 : Nat.Prime 467 := by
  apply lucas_certificate 2 9 [(2, 1), (233, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_233⟩
  · decide +kernel

theorem lucas_9341 : Nat.Prime 9341 := by
  apply lucas_certificate 2 14 [(2, 2), (5, 1), (467, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_467⟩
  · decide +kernel

theorem lucas_74729 : Nat.Prime 74729 := by
  apply lucas_certificate 3 17 [(2, 3), (9341, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_9341⟩
  · decide +kernel

theorem lucas_597833 : Nat.Prime 597833 := by
  apply lucas_certificate 3 20 [(2, 3), (74729, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_74729⟩
  · decide +kernel

theorem lucas_1152921504606849139 : Nat.Prime 1152921504606849139 := by
  apply lucas_certificate 2 61 [(2, 1), (3, 1), (7, 2), (1993, 1), (3291283, 1), (597833, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_1993, lucas_3291283, lucas_597833⟩
  · decide +kernel

end Certificates
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
