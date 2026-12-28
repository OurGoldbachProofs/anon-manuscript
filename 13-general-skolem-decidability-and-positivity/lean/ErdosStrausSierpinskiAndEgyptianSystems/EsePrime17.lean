module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 17. -/

@[expose] public section

namespace Ese

def filter4_17 : List ℕ := [0, 10, 11, 12, 14]

theorem filter4_17_sound : FilterSound 4 24 17 filter4_17 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 17 := by decide
  simp only [filter4_17, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t
  · exact byResidue hn (m:=17) (r:=0) (zeroRow ⟨5,30,510,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 265 (by decide) (by decide)
      (rowB 1 34 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 385 (by decide) (by decide)
      (rowD 1 17 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 97 (by decide) (by decide)
      (rowD 1 34 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 337 (by decide) (by decide)
      (rowB 1 17 3 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_17_count : filter4_17.length = 5 ∧ filter4_17.Nodup ∧
    filter4_17.all (fun i => i < 17) = true := by decide

def filter5_17 : List ℕ := [0, 2, 3, 5, 6, 7, 8, 9, 10, 12, 15, 16]

theorem filter5_17_sound : FilterSound 5 60 17 filter5_17 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 17 := by decide
  simp only [filter5_17, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=17) (r:=0) (zeroRow ⟨4,23,1564,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 121 (by decide) (by decide)
      (rowF 17 2 49 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowF 51 1 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowF 17 6 29 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowF 51 1 929 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowF 17 6 299 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 841 (by decide) (by decide)
      (rowB 1 17 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 961 (by decide) (by decide)
      (rowF 17 2 59 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 61 (by decide) (by decide)
      (rowA 7 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 301 (by decide) (by decide)
      (rowA 1 7 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 661 (by decide) (by decide)
      (rowD 1 17 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 781 (by decide) (by decide)
      (rowA 1 1 7 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_17_count : filter5_17.length = 12 ∧ filter5_17.Nodup ∧
    filter5_17.all (fun i => i < 17) = true := by decide

end Ese
