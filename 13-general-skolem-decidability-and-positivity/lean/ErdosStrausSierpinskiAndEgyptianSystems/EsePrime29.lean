module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 29. -/

@[expose] public section

namespace Ese

def filter4_29 : List ℕ := [0, 14, 18, 19, 21, 26, 27]

theorem filter4_29_sound : FilterSound 4 24 29 filter4_29 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 29 := by decide
  simp only [filter4_29, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t
  · exact byResidue hn (m:=29) (r:=0) (zeroRow ⟨8,78,9048,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 217 (by decide) (by decide)
      (rowA 1 2 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 337 (by decide) (by decide)
      (rowA 11 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 193 (by decide) (by decide)
      (rowD 1 29 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowA 1 11 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 577 (by decide) (by decide)
      (rowB 1 29 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 433 (by decide) (by decide)
      (rowA 2 1 11 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_29_count : filter4_29.length = 7 ∧ filter4_29.Nodup ∧
    filter4_29.all (fun i => i < 29) = true := by decide

def filter5_29 : List ℕ := [0, 3, 7, 9, 10, 12, 13, 14, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28]

theorem filter5_29_sound : FilterSound 5 60 29 filter5_29 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 29 := by decide
  simp only [filter5_29, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=29) (r:=0) (zeroRow ⟨7,34,6902,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 61 (by decide) (by decide)
      (rowG 2 1 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 181 (by decide) (by decide)
      (rowF 87 1 254 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowA 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1141 (by decide) (by decide)
      (rowG 3 1 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1201 (by decide) (by decide)
      (rowG 1 6 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 361 (by decide) (by decide)
      (rowA 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1261 (by decide) (by decide)
      (rowA 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1321 (by decide) (by decide)
      (rowG 1 1 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowG 1 6 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 541 (by decide) (by decide)
      (rowA 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1441 (by decide) (by decide)
      (rowA 5 7 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 661 (by decide) (by decide)
      (rowA 6 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1561 (by decide) (by decide)
      (rowA 1 6 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowF 87 1 149 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1621 (by decide) (by decide)
      (rowA 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 781 (by decide) (by decide)
      (rowA 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1681 (by decide) (by decide)
      (rowA 1 1 6 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_29_count : filter5_29.length = 18 ∧ filter5_29.Nodup ∧
    filter5_29.all (fun i => i < 29) = true := by decide

end Ese
