module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 47. -/

@[expose] public section

namespace Ese

def filter4_47 : List ℕ := [0, 11, 15, 20, 22, 23, 30, 31, 35, 39, 40, 41, 43, 44, 45, 46]

theorem filter4_47_sound : FilterSound 4 24 47 filter4_47 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 47 := by decide
  simp only [filter4_47, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=47) (r:=0) (zeroRow ⟨14,84,564,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowA 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 673 (by decide) (by decide)
      (rowA 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 913 (by decide) (by decide)
      (rowF 1 47 27 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1009 (by decide) (by decide)
      (rowA 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1057 (by decide) (by decide)
      (rowA 1 2 6 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 265 (by decide) (by decide)
      (rowA 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 313 (by decide) (by decide)
      (rowA 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 505 (by decide) (by decide)
      (rowA 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 697 (by decide) (by decide)
      (rowA 1 6 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 745 (by decide) (by decide)
      (rowF 1 47 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 793 (by decide) (by decide)
      (rowA 6 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 889 (by decide) (by decide)
      (rowA 1 12 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 937 (by decide) (by decide)
      (rowA 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 985 (by decide) (by decide)
      (rowA 2 1 6 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1033 (by decide) (by decide)
      (rowA 1 1 12 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_47_count : filter4_47.length = 16 ∧ filter4_47.Nodup ∧
    filter4_47.all (fun i => i < 47) = true := by decide

def filter5_47 : List ℕ := [0, 10, 18, 23, 26, 28, 29, 33, 35, 38, 42, 43, 45, 46]

theorem filter5_47_sound : FilterSound 5 60 47 filter5_47 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 47 := by decide
  simp only [filter5_47, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=47) (r:=0) (zeroRow ⟨11,66,3102,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 1561 (by decide) (by decide)
      (rowF 47 1 789 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1381 (by decide) (by decide)
      (rowG 1 1 94 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1621 (by decide) (by decide)
      (rowB 1 47 24 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1201 (by decide) (by decide)
      (rowF 94 1 4909 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1861 (by decide) (by decide)
      (rowA 19 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 781 (by decide) (by decide)
      (rowG 1 1 94 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2101 (by decide) (by decide)
      (rowF 47 1 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2761 (by decide) (by decide)
      (rowD 1 47 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2341 (by decide) (by decide)
      (rowF 94 1 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 841 (by decide) (by decide)
      (rowA 1 19 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2581 (by decide) (by decide)
      (rowB 1 47 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 421 (by decide) (by decide)
      (rowD 1 47 24 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2161 (by decide) (by decide)
      (rowA 1 1 19 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_47_count : filter5_47.length = 14 ∧ filter5_47.Nodup ∧
    filter5_47.all (fun i => i < 47) = true := by decide

end Ese
