module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 11. -/

@[expose] public section

namespace Ese

def filter4_11 : List ℕ := [0, 7, 8, 10]

theorem filter4_11_sound : FilterSound 4 24 11 filter4_11 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 11 := by decide
  simp only [filter4_11, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t
  · exact byResidue hn (m:=11) (r:=0) (zeroRow ⟨4,9,396,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 73 (by decide) (by decide)
      (rowA 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 217 (by decide) (by decide)
      (rowA 3 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowA 1 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_11_count : filter4_11.length = 4 ∧ filter4_11.Nodup ∧
    filter4_11.all (fun i => i < 11) = true := by decide

def filter5_11 : List ℕ := [0, 2, 6, 7, 8]

theorem filter5_11_sound : FilterSound 5 60 11 filter5_11 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 11 := by decide
  simp only [filter5_11, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t
  · exact byResidue hn (m:=11) (r:=0) (zeroRow ⟨3,9,99,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 541 (by decide) (by decide)
      (rowF 22 1 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 61 (by decide) (by decide)
      (rowF 22 1 269 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 601 (by decide) (by decide)
      (rowA 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowA 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_11_count : filter5_11.length = 5 ∧ filter5_11.Nodup ∧
    filter5_11.all (fun i => i < 11) = true := by decide

end Ese
