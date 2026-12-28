module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseDistinct
public import ErdosStrausSierpinskiAndEgyptianSystems.EseMordellClasses
public import ErdosStrausSierpinskiAndEgyptianSystems.EseDensityFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

theorem strictFour :
    (∀ n, 3 ≤ n → Strict 4 n) ↔ ∀ p, Nat.Prime p → p % 840 ∈ leftFour → Sol 4 p :=
  strictReduction.trans fourPrime

theorem fourBase {n : ℕ} (h : n % 840 ∈ leftFour) : n % 24 = 1 := by
  rw [← Nat.mod_mod_of_dvd n (show 24 ∣ 840 by decide)]
  simp only [leftFour,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h <;> rw [h]

theorem fourFiltered :
    (∀ n, 2 ≤ n → Sol 4 n) ↔ ∀ p, Nat.Prime p → pass4_13 p → Sol 4 p := by
  rw [fourPrime]
  constructor
  · intro h p hp _
    exact (reduceFour hp.pos).elim id (h p hp)
  intro h p hp a
  by_contra t
  exact t (h p hp (counted4_13.2.1 p hp.pos (fourBase a) t))

end Ese
