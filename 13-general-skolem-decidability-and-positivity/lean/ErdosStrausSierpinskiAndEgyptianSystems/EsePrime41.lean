module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 41. -/

@[expose] public section

namespace Ese

def filter4_41 : List ℕ := [0, 26, 27, 30, 34, 35, 38]

theorem filter4_41_sound : FilterSound 4 24 41 filter4_41 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 41 := by decide
  simp only [filter4_41, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t
  · exact byResidue hn (m:=41) (r:=0) (zeroRow ⟨12,72,2952,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 313 (by decide) (by decide)
      (rowF 1 41 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowD 1 41 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowF 1 41 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 649 (by decide) (by decide)
      (rowB 1 41 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 937 (by decide) (by decide)
      (rowD 1 41 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 817 (by decide) (by decide)
      (rowB 1 41 3 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_41_count : filter4_41.length = 7 ∧ filter4_41.Nodup ∧
    filter4_41.all (fun i => i < 41) = true := by decide

def filter5_41 : List ℕ := [0, 9, 12, 22, 23, 24, 25, 26, 27, 28, 30, 32, 38]

theorem filter5_41_sound : FilterSound 5 60 41 filter5_41 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 41 := by decide
  simp only [filter5_41, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=41) (r:=0) (zeroRow ⟨9,93,11439,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 1321 (by decide) (by decide)
      (rowF 41 1 934 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1201 (by decide) (by decide)
      (rowF 41 6 29 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1621 (by decide) (by decide)
      (rowF 82 2 19 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2401 (by decide) (by decide)
      (rowF 82 6 59 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowF 41 6 1739 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1501 (by decide) (by decide)
      (rowF 82 6 3419 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2281 (by decide) (by decide)
      (rowA 1 11 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowA 1 3 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1381 (by decide) (by decide)
      (rowF 82 2 3539 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowA 11 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2041 (by decide) (by decide)
      (rowF 41 1 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1801 (by decide) (by decide)
      (rowA 3 1 11 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_41_count : filter5_41.length = 13 ∧ filter5_41.Nodup ∧
    filter5_41.all (fun i => i < 41) = true := by decide

end Ese
