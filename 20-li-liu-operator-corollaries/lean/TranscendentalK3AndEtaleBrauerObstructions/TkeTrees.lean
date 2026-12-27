import TranscendentalK3AndEtaleBrauerObstructions.TkeLucas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Certificates

theorem lucas_5 : Nat.Prime 5 := by
  apply lucas_certificate 2 3 [(2, 2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact Nat.prime_two
  · decide +kernel

theorem lucas_3 : Nat.Prime 3 := by
  apply lucas_certificate 2 2 [(2, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact Nat.prime_two
  · decide +kernel

theorem lucas_13 : Nat.Prime 13 := by
  apply lucas_certificate 2 4 [(2, 2), (3, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3⟩
  · decide +kernel

theorem lucas_7 : Nat.Prime 7 := by
  apply lucas_certificate 3 3 [(2, 1), (3, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3⟩
  · decide +kernel

theorem lucas_29 : Nat.Prime 29 := by
  apply lucas_certificate 2 5 [(2, 2), (7, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_7⟩
  · decide +kernel

theorem lucas_37 : Nat.Prime 37 := by
  apply lucas_certificate 2 6 [(2, 2), (3, 2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3⟩
  · decide +kernel

theorem lucas_53 : Nat.Prime 53 := by
  apply lucas_certificate 2 6 [(2, 2), (13, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_13⟩
  · decide +kernel

theorem lucas_11 : Nat.Prime 11 := by
  apply lucas_certificate 2 4 [(2, 1), (5, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_5⟩
  · decide +kernel

theorem lucas_89 : Nat.Prime 89 := by
  apply lucas_certificate 3 7 [(2, 3), (11, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_11⟩
  · decide +kernel

theorem lucas_179 : Nat.Prime 179 := by
  apply lucas_certificate 2 8 [(2, 1), (89, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_89⟩
  · decide +kernel

theorem lucas_359 : Nat.Prime 359 := by
  apply lucas_certificate 7 9 [(2, 1), (179, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_179⟩
  · decide +kernel

theorem lucas_11489 : Nat.Prime 11489 := by
  apply lucas_certificate 3 14 [(2, 5), (359, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_359⟩
  · decide +kernel

theorem lucas_689341 : Nat.Prime 689341 := by
  apply lucas_certificate 2 20 [(2, 2), (3, 1), (5, 1), (11489, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_5, lucas_11489⟩
  · decide +kernel

theorem lucas_197 : Nat.Prime 197 := by
  apply lucas_certificate 2 8 [(2, 2), (7, 2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_7⟩
  · decide +kernel

theorem lucas_43 : Nat.Prime 43 := by
  apply lucas_certificate 3 6 [(2, 1), (3, 1), (7, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_7⟩
  · decide +kernel

theorem lucas_431 : Nat.Prime 431 := by
  apply lucas_certificate 7 9 [(2, 1), (5, 1), (43, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_5, lucas_43⟩
  · decide +kernel

theorem lucas_3449 : Nat.Prime 3449 := by
  apply lucas_certificate 3 12 [(2, 3), (431, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_431⟩
  · decide +kernel

theorem lucas_24460309 : Nat.Prime 24460309 := by
  apply lucas_certificate 7 25 [(2, 2), (3, 2), (197, 1), (3449, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_197, lucas_3449⟩
  · decide +kernel

theorem lucas_2596670055420827 : Nat.Prime 2596670055420827 := by
  apply lucas_certificate 5 52 [(2, 1), (7, 1), (11, 1), (689341, 1), (24460309, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_7, lucas_11, lucas_689341, lucas_24460309⟩
  · decide +kernel

theorem lucas_1152921504606847189 : Nat.Prime 1152921504606847189 := by
  apply lucas_certificate 2 61 [(2, 2), (3, 1), (37, 1), (2596670055420827, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_37, lucas_2596670055420827⟩
  · decide +kernel

theorem lucas_41 : Nat.Prime 41 := by
  apply lucas_certificate 6 6 [(2, 3), (5, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_5⟩
  · decide +kernel

theorem lucas_83 : Nat.Prime 83 := by
  apply lucas_certificate 2 7 [(2, 1), (41, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_41⟩
  · decide +kernel

theorem lucas_26893 : Nat.Prime 26893 := by
  apply lucas_certificate 5 15 [(2, 2), (3, 4), (83, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_83⟩
  · decide +kernel

theorem lucas_7906543 : Nat.Prime 7906543 := by
  apply lucas_certificate 3 23 [(2, 1), (3, 1), (7, 2), (26893, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_7, lucas_26893⟩
  · decide +kernel

theorem lucas_163 : Nat.Prime 163 := by
  apply lucas_certificate 2 8 [(2, 1), (3, 4)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3⟩
  · decide +kernel

theorem lucas_1917859 : Nat.Prime 1917859 := by
  apply lucas_certificate 3 21 [(2, 1), (3, 1), (37, 1), (53, 1), (163, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_37, lucas_53, lucas_163⟩
  · decide +kernel

theorem lucas_34521463 : Nat.Prime 34521463 := by
  apply lucas_certificate 3 26 [(2, 1), (3, 2), (1917859, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_1917859⟩
  · decide +kernel

theorem lucas_828515113 : Nat.Prime 828515113 := by
  apply lucas_certificate 5 30 [(2, 3), (3, 1), (34521463, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_34521463⟩
  · decide +kernel

theorem lucas_26202761468337437 : Nat.Prime 26202761468337437 := by
  apply lucas_certificate 2 55 [(2, 2), (7906543, 1), (828515113, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_7906543, lucas_828515113⟩
  · decide +kernel

theorem lucas_1152921504606847229 : Nat.Prime 1152921504606847229 := by
  apply lucas_certificate 2 61 [(2, 2), (11, 1), (26202761468337437, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_11, lucas_26202761468337437⟩
  · decide +kernel

theorem lucas_31 : Nat.Prime 31 := by
  apply lucas_certificate 3 5 [(2, 1), (3, 1), (5, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_5⟩
  · decide +kernel

theorem lucas_1117 : Nat.Prime 1117 := by
  apply lucas_certificate 2 11 [(2, 2), (3, 2), (31, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_31⟩
  · decide +kernel

theorem lucas_6703 : Nat.Prime 6703 := by
  apply lucas_certificate 5 13 [(2, 1), (3, 1), (1117, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_1117⟩
  · decide +kernel

theorem lucas_26813 : Nat.Prime 26813 := by
  apply lucas_certificate 2 15 [(2, 2), (6703, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_6703⟩
  · decide +kernel

theorem lucas_1409 : Nat.Prime 1409 := by
  apply lucas_certificate 3 11 [(2, 7), (11, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_11⟩
  · decide +kernel

theorem lucas_2819 : Nat.Prime 2819 := by
  apply lucas_certificate 2 12 [(2, 1), (1409, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_1409⟩
  · decide +kernel

theorem lucas_33829 : Nat.Prime 33829 := by
  apply lucas_certificate 2 16 [(2, 2), (3, 1), (2819, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_2819⟩
  · decide +kernel

theorem lucas_233 : Nat.Prime 233 := by
  apply lucas_certificate 3 8 [(2, 3), (29, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_29⟩
  · decide +kernel

theorem lucas_1399 : Nat.Prime 1399 := by
  apply lucas_certificate 13 11 [(2, 1), (3, 1), (233, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_233⟩
  · decide +kernel

theorem lucas_290993 : Nat.Prime 290993 := by
  apply lucas_certificate 3 19 [(2, 4), (13, 1), (1399, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_13, lucas_1399⟩
  · decide +kernel

theorem lucas_288230376151711813 : Nat.Prime 288230376151711813 := by
  apply lucas_certificate 5 59 [(2, 2), (3, 1), (7, 1), (13, 1), (26813, 1), (33829, 1), (290993, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_7, lucas_13, lucas_26813, lucas_33829, lucas_290993⟩
  · decide +kernel

theorem lucas_1152921504606847253 : Nat.Prime 1152921504606847253 := by
  apply lucas_certificate 2 61 [(2, 2), (288230376151711813, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_288230376151711813⟩
  · decide +kernel

theorem lucas_17 : Nat.Prime 17 := by
  apply lucas_certificate 3 5 [(2, 4)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact Nat.prime_two
  · decide +kernel

theorem lucas_1429 : Nat.Prime 1429 := by
  apply lucas_certificate 6 11 [(2, 2), (3, 1), (7, 1), (17, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_7, lucas_17⟩
  · decide +kernel

theorem lucas_5717 : Nat.Prime 5717 := by
  apply lucas_certificate 2 13 [(2, 2), (1429, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_1429⟩
  · decide +kernel

theorem lucas_23 : Nat.Prime 23 := by
  apply lucas_certificate 5 5 [(2, 1), (11, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_11⟩
  · decide +kernel

theorem lucas_101 : Nat.Prime 101 := by
  apply lucas_certificate 2 7 [(2, 2), (5, 2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_5⟩
  · decide +kernel

theorem lucas_607 : Nat.Prime 607 := by
  apply lucas_certificate 3 10 [(2, 1), (3, 1), (101, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_101⟩
  · decide +kernel

theorem lucas_6031153 : Nat.Prime 6031153 := by
  apply lucas_certificate 5 23 [(2, 4), (3, 3), (23, 1), (607, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_23, lucas_607⟩
  · decide +kernel

theorem lucas_1152921504606847301 : Nat.Prime 1152921504606847301 := by
  apply lucas_certificate 2 61 [(2, 2), (5, 2), (13, 1), (17, 2), (89, 1), (5717, 1), (6031153, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_5, lucas_13, lucas_17, lucas_89, lucas_5717, lucas_6031153⟩
  · decide +kernel

theorem lucas_59 : Nat.Prime 59 := by
  apply lucas_certificate 2 6 [(2, 1), (29, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_29⟩
  · decide +kernel

theorem lucas_251 : Nat.Prime 251 := by
  apply lucas_certificate 6 8 [(2, 1), (5, 3)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_5⟩
  · decide +kernel

theorem lucas_73 : Nat.Prime 73 := by
  apply lucas_certificate 5 7 [(2, 3), (3, 2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3⟩
  · decide +kernel

theorem lucas_1085657 : Nat.Prime 1085657 := by
  apply lucas_certificate 5 21 [(2, 3), (11, 1), (13, 2), (73, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_11, lucas_13, lucas_73⟩
  · decide +kernel

theorem lucas_1039859645113 : Nat.Prime 1039859645113 := by
  apply lucas_certificate 5 40 [(2, 3), (3, 2), (53, 1), (251, 1), (1085657, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_53, lucas_251, lucas_1085657⟩
  · decide +kernel

theorem lucas_1104330943110007 : Nat.Prime 1104330943110007 := by
  apply lucas_certificate 3 50 [(2, 1), (3, 2), (59, 1), (1039859645113, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_59, lucas_1039859645113⟩
  · decide +kernel

theorem lucas_1152921504606847309 : Nat.Prime 1152921504606847309 := by
  apply lucas_certificate 6 61 [(2, 2), (3, 2), (29, 1), (1104330943110007, 1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨Nat.prime_two, lucas_3, lucas_29, lucas_1104330943110007⟩
  · decide +kernel

end Certificates
end TranscendentalK3AndEtaleBrauerObstructions
