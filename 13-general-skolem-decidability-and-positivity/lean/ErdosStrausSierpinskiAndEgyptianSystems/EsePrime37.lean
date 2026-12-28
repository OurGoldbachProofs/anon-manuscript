module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 37. -/

@[expose] public section

namespace Ese

def filter4_37 : List ℕ := [0, 5, 15, 18, 22, 23, 29, 32, 35]

theorem filter4_37_sound : FilterSound 4 24 37 filter4_37 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 37 := by decide
  simp only [filter4_37, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=37) (r:=0) (zeroRow ⟨12,42,1036,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 745 (by decide) (by decide)
      (rowA 2 7 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 385 (by decide) (by decide)
      (rowA 7 2 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowA 1 2 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 577 (by decide) (by decide)
      (rowB 1 74 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 97 (by decide) (by decide)
      (rowA 14 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 769 (by decide) (by decide)
      (rowA 1 14 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 217 (by decide) (by decide)
      (rowD 1 74 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 553 (by decide) (by decide)
      (rowA 2 1 14 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_37_count : filter4_37.length = 9 ∧ filter4_37.Nodup ∧
    filter4_37.all (fun i => i < 37) = true := by decide

def filter5_37 : List ℕ := [0, 4, 12, 18, 22, 23, 28, 29, 32, 34, 35, 36]

theorem filter5_37_sound : FilterSound 5 60 37 filter5_37 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 37 := by decide
  simp only [filter5_37, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=37) (r:=0) (zeroRow ⟨8,99,29304,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 781 (by decide) (by decide)
      (rowF 222 1 329 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1381 (by decide) (by decide)
      (rowA 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowB 1 37 19 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1021 (by decide) (by decide)
      (rowA 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 541 (by decide) (by decide)
      (rowA 5 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 361 (by decide) (by decide)
      (rowF 222 1 749 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 2101 (by decide) (by decide)
      (rowA 3 5 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 661 (by decide) (by decide)
      (rowA 1 15 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1921 (by decide) (by decide)
      (rowA 3 1 5 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1441 (by decide) (by decide)
      (rowD 1 37 19 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 961 (by decide) (by decide)
      (rowA 1 1 15 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_37_count : filter5_37.length = 12 ∧ filter5_37.Nodup ∧
    filter5_37.all (fun i => i < 37) = true := by decide

end Ese
