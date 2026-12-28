module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 19. -/

@[expose] public section

namespace Ese

def filter4_19 : List ℕ := [0, 8, 12, 14, 15, 18]

theorem filter4_19_sound : FilterSound 4 24 19 filter4_19 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 19 := by decide
  simp only [filter4_19, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t
  · exact byResidue hn (m:=19) (r:=0) (zeroRow ⟨6,23,2622,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 217 (by decide) (by decide)
      (rowF 1 19 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 145 (by decide) (by decide)
      (rowF 1 19 7 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 337 (by decide) (by decide)
      (rowA 5 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 433 (by decide) (by decide)
      (rowA 1 5 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 265 (by decide) (by decide)
      (rowA 1 1 5 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_19_count : filter4_19.length = 6 ∧ filter4_19.Nodup ∧
    filter4_19.all (fun i => i < 19) = true := by decide

def filter5_19 : List ℕ := [0, 3, 4, 5, 6, 9, 13, 14, 15, 16, 17, 18]

theorem filter5_19_sound : FilterSound 5 60 19 filter5_19 := by
  intro n hn nh nq
  have co : Nat.Coprime 60 19 := by decide
  simp only [filter5_19, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t | t | t | t | t | t | t | t | t | t
  · exact byResidue hn (m:=19) (r:=0) (zeroRow ⟨5,16,1520,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 421 (by decide) (by decide)
      (rowG 1 2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 61 (by decide) (by decide)
      (rowF 19 1 129 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 841 (by decide) (by decide)
      (rowF 19 1 14 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 481 (by decide) (by decide)
      (rowG 2 2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 541 (by decide) (by decide)
      (rowA 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 241 (by decide) (by decide)
      (rowG 2 2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1021 (by decide) (by decide)
      (rowA 1 4 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 661 (by decide) (by decide)
      (rowA 4 1 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 301 (by decide) (by decide)
      (rowG 1 2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 1081 (by decide) (by decide)
      (rowA 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 721 (by decide) (by decide)
      (rowA 1 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter5_19_count : filter5_19.length = 12 ∧ filter5_19.Nodup ∧
    filter5_19.all (fun i => i < 19) = true := by decide

end Ese
