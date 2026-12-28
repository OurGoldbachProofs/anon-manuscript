module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 31. -/

@[expose] public section

namespace Ese

def filter4_31 : List ℕ := [0, 15, 22, 23, 24, 27, 29, 30]

theorem filter4_31_sound : FilterSound 4 24 31 filter4_31 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 31 := by decide
  simp only [filter4_31, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=31) (r:=0) (zeroRow ⟨9,56,15624,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 697 (by decide) (by decide)
      (rowA 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 673 (by decide) (by decide)
      (rowD 1 62 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 457 (by decide) (by decide)
      (rowA 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowB 1 62 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 337 (by decide) (by decide)
      (rowA 1 8 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 649 (by decide) (by decide)
      (rowA 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 433 (by decide) (by decide)
      (rowA 1 1 8 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_31_count : filter4_31.length = 8 ∧ filter4_31.Nodup ∧
    filter4_31.all (fun i => i < 31) = true := by decide

def filter5_31 : List ℕ := [0, 4, 6, 8, 11, 17, 22, 23, 24, 26, 27]

theorem filter5_31_sound : FilterSound 5 60 31 filter5_31 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 31 := by decide
  simp only [filter5_31, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=31) (r:=0) (zeroRow ⟨7,56,1736,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 841 (by decide) (by decide)
      (rowF 31 1 89 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 781 (by decide) (by decide)
      (rowF 62 1 149 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowF 31 1 54 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1561 (by decide) (by decide)
      (rowF 93 1 3089 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1381 (by decide) (by decide)
      (rowF 93 1 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 301 (by decide) (by decide)
      (rowF 31 1 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1201 (by decide) (by decide)
      (rowD 1 31 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowF 31 1 534 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 181 (by decide) (by decide)
      (rowF 62 1 129 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1081 (by decide) (by decide)
      (rowB 1 31 4 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_31_count : filter5_31.length = 11 ∧ filter5_31.Nodup ∧
    filter5_31.all (fun i => i < 31) = true := by decide

end Ese
