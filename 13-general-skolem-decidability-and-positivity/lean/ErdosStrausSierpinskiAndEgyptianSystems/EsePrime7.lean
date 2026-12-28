module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 7. -/

@[expose] public section

namespace Ese

def filter4_7 : List ℕ := [0, 3, 5, 6]

theorem filter4_7_sound : FilterSound 4 24 7 filter4_7 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 7 := by decide
  simp only [filter4_7, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t
  · exact byResidue hn (m:=7) (r:=0) (zeroRow ⟨2,15,210,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 73 (by decide) (by decide)
      (rowA 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 145 (by decide) (by decide)
      (rowA 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 97 (by decide) (by decide)
      (rowA 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_7_count : filter4_7.length = 4 ∧ filter4_7.Nodup ∧
    filter4_7.all (fun i => i < 7) = true := by decide

def filter5_7 : List ℕ := [0, 2, 3, 4, 5, 6]

theorem filter5_7_sound : FilterSound 5 60 7 filter5_7 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 7 := by decide
  simp only [filter5_7, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t
  · exact byResidue hn (m:=7) (r:=0) (zeroRow ⟨2,5,70,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 121 (by decide) (by decide)
      (rowA 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowB 1 7 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 361 (by decide) (by decide)
      (rowA 3 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 61 (by decide) (by decide)
      (rowD 1 7 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 181 (by decide) (by decide)
      (rowA 1 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_7_count : filter5_7.length = 6 ∧ filter5_7.Nodup ∧
    filter5_7.all (fun i => i < 7) = true := by decide

end Ese
