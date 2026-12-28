module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 13. -/

@[expose] public section

namespace Ese

def filter4_13 : List ℕ := [0, 5, 6, 8, 11]

theorem filter4_13_sound : FilterSound 4 24 13 filter4_13 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 13 := by decide
  simp only [filter4_13, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t
  · exact byResidue hn (m:=13) (r:=0) (zeroRow ⟨4,18,468,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 265 (by decide) (by decide)
      (rowA 1 5 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 97 (by decide) (by decide)
      (rowA 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 73 (by decide) (by decide)
      (rowA 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 193 (by decide) (by decide)
      (rowA 2 1 5 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_13_count : filter4_13.length = 5 ∧ filter4_13.Nodup ∧
    filter4_13.all (fun i => i < 13) = true := by decide

def filter5_13 : List ℕ := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

theorem filter5_13_sound : FilterSound 5 60 13 filter5_13 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 13 := by decide
  simp only [filter5_13, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=13) (r:=0) (zeroRow ⟨3,20,780,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 301 (by decide) (by decide)
      (rowF 13 2 89 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowF 26 1 49 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 121 (by decide) (by decide)
      (rowF 13 1 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 421 (by decide) (by decide)
      (rowA 8 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowA 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowF 13 2 19 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 541 (by decide) (by decide)
      (rowA 1 8 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 61 (by decide) (by decide)
      (rowF 26 1 69 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 361 (by decide) (by decide)
      (rowF 13 1 94 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 661 (by decide) (by decide)
      (rowA 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 181 (by decide) (by decide)
      (rowB 1 13 14 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_13_count : filter5_13.length = 12 ∧ filter5_13.Nodup ∧
    filter5_13.all (fun i => i < 13) = true := by decide

end Ese
