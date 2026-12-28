module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseSalez

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Progression certificates at the prime 5. -/

@[expose] public section

namespace Ese

def filter4_5 : List ℕ := [0, 2, 3]

theorem filter4_5_sound : FilterSound 4 24 5 filter4_5 := by
  intro n hn nh nq
  have co : Nat.Coprime 24 5 := by decide
  simp only [filter4_5, List.mem_cons, List.not_mem_nil, or_false] at nq
  rcases nq with t | t | t
  · exact byResidue hn (m:=5) (r:=0) (zeroRow ⟨2,4,20,by unfold Triple; decide⟩) t
  · exact filterStep hn co nh t 97 (by decide) (by decide)
      (rowA 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact filterStep hn co nh t 73 (by decide) (by decide)
      (rowA 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem filter4_5_count : filter4_5.length = 3 ∧ filter4_5.Nodup ∧
    filter4_5.all (fun i => i < 5) = true := by decide

end Ese
