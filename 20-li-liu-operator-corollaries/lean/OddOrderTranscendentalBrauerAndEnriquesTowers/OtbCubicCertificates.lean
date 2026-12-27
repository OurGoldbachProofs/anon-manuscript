import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCubicCertificatesLucas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic

theorem lucas_37 : Nat.Prime 37 := by
  apply lucas_certificate 2 6 [(2,2), (3,2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_47 : Nat.Prime 47 := by
  apply lucas_certificate 5 6 [(2,1), (23,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_26863 : Nat.Prime 26863 := by
  apply lucas_certificate 5 15 [(2,1), (3,1), (11,2), (37,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_37⟩
  · decide +kernel

theorem lucas_127 : Nat.Prime 127 := by
  apply lucas_certificate 3 7 [(2,1), (3,2), (7,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_193 : Nat.Prime 193 := by
  apply lucas_certificate 5 8 [(2,6), (3,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_953 : Nat.Prime 953 := by
  apply lucas_certificate 3 10 [(2,3), (7,1), (17,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_1907 : Nat.Prime 1907 := by
  apply lucas_certificate 2 11 [(2,1), (953,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_953⟩
  · decide +kernel

theorem lucas_2056668989 : Nat.Prime 2056668989 := by
  apply lucas_certificate 2 31 [(2,2), (11,1), (127,1), (193,1), (1907,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_127, lucas_193, lucas_1907⟩
  · decide +kernel

theorem lucas_1152921504606848077 : Nat.Prime 1152921504606848077 := by
  apply lucas_certificate 6 61 [(2,2), (3,1), (37,1), (47,1), (26863,1), (2056668989,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_37, lucas_47, lucas_26863, lucas_2056668989⟩
  · decide +kernel

theorem lucas_79 : Nat.Prime 79 := by
  apply lucas_certificate 3 7 [(2,1), (3,1), (13,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_41 : Nat.Prime 41 := by
  apply lucas_certificate 6 6 [(2,3), (5,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_547 : Nat.Prime 547 := by
  apply lucas_certificate 2 10 [(2,1), (3,1), (7,1), (13,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_2870657 : Nat.Prime 2870657 := by
  apply lucas_certificate 3 22 [(2,7), (41,1), (547,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_41, lucas_547⟩
  · decide +kernel

theorem lucas_337 : Nat.Prime 337 := by
  apply lucas_certificate 10 9 [(2,4), (3,1), (7,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_73 : Nat.Prime 73 := by
  apply lucas_certificate 5 7 [(2,3), (3,2)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_17959 : Nat.Prime 17959 := by
  apply lucas_certificate 6 15 [(2,1), (3,1), (41,1), (73,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_41, lucas_73⟩
  · decide +kernel

theorem lucas_60521831 : Nat.Prime 60521831 := by
  apply lucas_certificate 13 26 [(2,1), (5,1), (337,1), (17959,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_337, lucas_17959⟩
  · decide +kernel

theorem lucas_1152921504606849013 : Nat.Prime 1152921504606849013 := by
  apply lucas_certificate 15 61 [(2,2), (3,1), (7,1), (79,1), (2870657,1), (60521831,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_79, lucas_2870657, lucas_60521831⟩
  · decide +kernel

theorem lucas_43 : Nat.Prime 43 := by
  apply lucas_certificate 3 6 [(2,1), (3,1), (7,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_89 : Nat.Prime 89 := by
  apply lucas_certificate 3 7 [(2,3), (11,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_179 : Nat.Prime 179 := by
  apply lucas_certificate 2 8 [(2,1), (89,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_89⟩
  · decide +kernel

theorem lucas_463 : Nat.Prime 463 := by
  apply lucas_certificate 3 9 [(2,1), (3,1), (7,1), (11,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_229 : Nat.Prime 229 := by
  apply lucas_certificate 6 8 [(2,2), (3,1), (19,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_223 : Nat.Prime 223 := by
  apply lucas_certificate 3 8 [(2,1), (3,1), (37,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_37⟩
  · decide +kernel

theorem lucas_20963 : Nat.Prime 20963 := by
  apply lucas_certificate 2 15 [(2,1), (47,1), (223,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_47, lucas_223⟩
  · decide +kernel

theorem lucas_1036913833 : Nat.Prime 1036913833 := by
  apply lucas_certificate 11 30 [(2,3), (3,3), (229,1), (20963,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_229, lucas_20963⟩
  · decide +kernel

theorem lucas_1152921504606850057 : Nat.Prime 1152921504606850057 := by
  apply lucas_certificate 5 61 [(2,3), (3,1), (13,1), (43,1), (179,1), (463,1), (1036913833,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_43, lucas_179, lucas_463, lucas_1036913833⟩
  · decide +kernel

theorem lucas_4621 : Nat.Prime 4621 := by
  apply lucas_certificate 2 13 [(2,2), (3,1), (5,1), (7,1), (11,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_199 : Nat.Prime 199 := by
  apply lucas_certificate 3 8 [(2,1), (3,2), (11,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_53731 : Nat.Prime 53731 := by
  apply lucas_certificate 12 16 [(2,1), (3,3), (5,1), (199,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_199⟩
  · decide +kernel

theorem lucas_3613 : Nat.Prime 3613 := by
  apply lucas_certificate 2 12 [(2,2), (3,1), (7,1), (43,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_43⟩
  · decide +kernel

theorem lucas_2579683 : Nat.Prime 2579683 := by
  apply lucas_certificate 7 22 [(2,1), (3,1), (7,1), (17,1), (3613,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, lucas_3613⟩
  · decide +kernel

theorem lucas_386952451 : Nat.Prime 386952451 := by
  apply lucas_certificate 2 29 [(2,1), (3,1), (5,2), (2579683,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_2579683⟩
  · decide +kernel

theorem lucas_1152921504606850813 : Nat.Prime 1152921504606850813 := by
  apply lucas_certificate 5 61 [(2,2), (3,1), (4621,1), (53731,1), (386952451,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_4621, lucas_53731, lucas_386952451⟩
  · decide +kernel

theorem lucas_53 : Nat.Prime 53 := by
  apply lucas_certificate 2 6 [(2,2), (13,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide⟩
  · decide +kernel

theorem lucas_107 : Nat.Prime 107 := by
  apply lucas_certificate 2 7 [(2,1), (53,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_53⟩
  · decide +kernel

theorem lucas_1499 : Nat.Prime 1499 := by
  apply lucas_certificate 2 11 [(2,1), (7,1), (107,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_107⟩
  · decide +kernel

theorem lucas_293 : Nat.Prime 293 := by
  apply lucas_certificate 2 9 [(2,2), (73,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_73⟩
  · decide +kernel

theorem lucas_33403 : Nat.Prime 33403 := by
  apply lucas_certificate 3 16 [(2,1), (3,1), (19,1), (293,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_293⟩
  · decide +kernel

theorem lucas_59281 : Nat.Prime 59281 := by
  apply lucas_certificate 7 16 [(2,4), (3,1), (5,1), (13,1), (19,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_479701853 : Nat.Prime 479701853 := by
  apply lucas_certificate 5 29 [(2,2), (7,1), (17,2), (59281,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide, lucas_59281⟩
  · decide +kernel

theorem lucas_1152921504606851569 : Nat.Prime 1152921504606851569 := by
  apply lucas_certificate 11 61 [(2,4), (3,1), (1499,1), (33403,1), (479701853,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_1499, lucas_33403, lucas_479701853⟩
  · decide +kernel

theorem lucas_31 : Nat.Prime 31 := by
  apply lucas_certificate 3 5 [(2,1), (3,1), (5,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_157 : Nat.Prime 157 := by
  apply lucas_certificate 5 8 [(2,2), (3,1), (13,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, by decide⟩
  · decide +kernel

theorem lucas_283 : Nat.Prime 283 := by
  apply lucas_certificate 3 9 [(2,1), (3,1), (47,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_47⟩
  · decide +kernel

theorem lucas_83 : Nat.Prime 83 := by
  apply lucas_certificate 2 7 [(2,1), (41,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, lucas_41⟩
  · decide +kernel

theorem lucas_499 : Nat.Prime 499 := by
  apply lucas_certificate 7 9 [(2,1), (3,1), (83,1)] (by decide)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    exact ⟨by decide, by decide, lucas_83⟩
  · decide +kernel

def smallPrimes : List ℕ :=
  [31,
    157,
    229,
    283,
    499]

theorem small_places : Places smallPrimes := by
  simp only [Places, smallPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true]
  exact ⟨⟨lucas_31, by decide, 4, by decide⟩,
    ⟨lucas_157, by decide, 116, by decide⟩,
    ⟨lucas_229, by decide, 52, by decide⟩,
    ⟨lucas_283, by decide, 120, by decide⟩,
    ⟨lucas_499, by decide, 97, by decide⟩⟩

theorem small_certificates {k : ℕ} (hk : k ≤ 5) :
    Places (smallPrimes.take k) ∧ (smallPrimes.take k).Nodup ∧
    (smallPrimes.take k).length = k ∧
    ∀ q ∈ smallPrimes.take k, 0 < q ∧ q ≤ 0 + 500 := by
  apply prefix_places hk small_places (by decide)
  simp only [smallPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  decide

def largePrimes : List ℕ :=
  [1152921504606848077,
    1152921504606849013,
    1152921504606850057,
    1152921504606850813,
    1152921504606851569]

theorem large_places : Places largePrimes := by
  simp only [Places, largePrimes, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true]
  exact ⟨⟨lucas_1152921504606848077, by decide, 1084639084978600810, by decide⟩,
    ⟨lucas_1152921504606849013, by decide, 75632110107438839, by decide⟩,
    ⟨lucas_1152921504606850057, by decide, 705685975673091956, by decide⟩,
    ⟨lucas_1152921504606850813, by decide, 1127329070741639341, by decide⟩,
    ⟨lucas_1152921504606851569, by decide, 632797378794220627, by decide⟩⟩

theorem large_certificates {k : ℕ} (hk : k ≤ 5) :
    Places (largePrimes.take k) ∧ (largePrimes.take k).Nodup ∧
    (largePrimes.take k).length = k ∧
    ∀ q ∈ largePrimes.take k, 2^60 < q ∧ q ≤ 2^60 + 5000 := by
  apply prefix_places hk large_places (by decide)
  simp only [largePrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true]
  decide

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
