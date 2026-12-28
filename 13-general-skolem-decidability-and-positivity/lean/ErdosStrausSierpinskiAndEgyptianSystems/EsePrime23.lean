module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 23. -/

@[expose] public section

namespace Ese

def filter4_23 : List ℕ := [0, 7, 10, 11, 15, 17, 19, 20, 21, 22]

theorem filter4_23_sound : FilterSound 4 24 23 filter4_23 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 23 := by decide
  simp only [filter4_23, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=23) (r:=0) (zeroRow ⟨7,42,138,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 145 (by decide) (by decide)
      (rowA 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 217 (by decide) (by decide)
      (rowA 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowA 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 337 (by decide) (by decide)
      (rowA 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 385 (by decide) (by decide)
      (rowA 6 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 433 (by decide) (by decide)
      (rowA 1 6 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 457 (by decide) (by decide)
      (rowA 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowA 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 505 (by decide) (by decide)
      (rowA 1 1 6 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_23_count : filter4_23.length = 10 ∧ filter4_23.Nodup ∧
    filter4_23.all (fun i => i < 23) = true := by decide

def filter5_23 : List ℕ := [0, 3, 5, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22]

theorem filter5_23_sound : FilterSound 5 60 23 filter5_23 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 23 := by decide
  simp only [filter5_23, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=23) (r:=0) (zeroRow ⟨5,58,6670,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowA 2 7 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1201 (by decide) (by decide)
      (rowF 23 1 294 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 421 (by decide) (by decide)
      (rowF 23 6 269 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowA 7 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1021 (by decide) (by decide)
      (rowA 14 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1321 (by decide) (by decide)
      (rowF 23 6 59 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowA 1 2 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1141 (by decide) (by decide)
      (rowF 23 1 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 61 (by decide) (by decide)
      (rowF 23 1 54 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 361 (by decide) (by decide)
      (rowG 2 1 69 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 661 (by decide) (by decide)
      (rowD 1 23 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 961 (by decide) (by decide)
      (rowA 1 14 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1261 (by decide) (by decide)
      (rowB 1 23 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 181 (by decide) (by decide)
      (rowF 23 1 49 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowA 2 1 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 781 (by decide) (by decide)
      (rowB 1 23 24 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_23_count : filter5_23.length = 17 ∧ filter5_23.Nodup ∧
    filter5_23.all (fun i => i < 23) = true := by decide

end Ese
