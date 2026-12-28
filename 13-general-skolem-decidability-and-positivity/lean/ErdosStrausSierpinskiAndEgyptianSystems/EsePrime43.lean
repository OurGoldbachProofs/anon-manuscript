module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 43. -/

@[expose] public section

namespace Ese

def filter4_43 : List ℕ := [0, 20, 28, 32, 39, 42]

theorem filter4_43_sound : FilterSound 4 24 43 filter4_43 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 43 := by decide
  simp only [filter4_43, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t
  · exact byResidue hn (m:=43) (r:=0) (zeroRow ⟨12,104,13416,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 1009 (by decide) (by decide)
      (rowF 1 86 23 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 673 (by decide) (by decide)
      (rowF 1 86 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 505 (by decide) (by decide)
      (rowA 11 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 985 (by decide) (by decide)
      (rowA 1 11 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowA 1 1 11 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_43_count : filter4_43.length = 6 ∧ filter4_43.Nodup ∧
    filter4_43.all (fun i => i < 43) = true := by decide

def filter5_43 : List ℕ := [0, 9, 14, 15, 17, 18, 19, 21, 23, 25, 32, 34, 38, 39, 40, 41, 42]

theorem filter5_43_sound : FilterSound 5 60 43 filter5_43 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 43 := by decide
  simp only [filter5_43, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=43) (r:=0) (zeroRow ⟨10,62,6665,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 181 (by decide) (by decide)
      (rowG 1 1 129 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1261 (by decide) (by decide)
      (rowB 1 86 29 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 961 (by decide) (by decide)
      (rowA 13 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 361 (by decide) (by decide)
      (rowA 26 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 61 (by decide) (by decide)
      (rowG 2 1 129 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2341 (by decide) (by decide)
      (rowF 1 43 24 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1741 (by decide) (by decide)
      (rowA 1 2 13 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1141 (by decide) (by decide)
      (rowA 2 13 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 541 (by decide) (by decide)
      (rowG 2 1 129 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1021 (by decide) (by decide)
      (rowD 1 43 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 421 (by decide) (by decide)
      (rowF 1 43 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1801 (by decide) (by decide)
      (rowA 1 26 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1501 (by decide) (by decide)
      (rowB 1 43 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1201 (by decide) (by decide)
      (rowD 1 86 29 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 901 (by decide) (by decide)
      (rowA 2 1 13 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowB 1 43 44 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_43_count : filter5_43.length = 17 ∧ filter5_43.Nodup ∧
    filter5_43.all (fun i => i < 43) = true := by decide

end Ese
