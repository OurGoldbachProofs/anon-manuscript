module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWheelFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

set_option maxHeartbeats 4000000 in
theorem squareTable : ∀ i : Fin 840, Nat.Coprime i.val 840 →
    i.val^2 % 840 ∈ leftFour := by decide +kernel

theorem squareClasses (n : ℕ) : n % 840 ∈ leftFour ↔
    ∃ u : ℕ, u < 840 ∧ u.Coprime 840 ∧ n % 840 = u^2 % 840 := by
  constructor
  · simp only [leftFour,List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e|e)
    · exact ⟨1,by decide,by decide,e.trans (by decide)⟩
    · exact ⟨11,by decide,by decide,e.trans (by decide)⟩
    · exact ⟨13,by decide,by decide,e.trans (by decide)⟩
    · exact ⟨17,by decide,by decide,e.trans (by decide)⟩
    · exact ⟨19,by decide,by decide,e.trans (by decide)⟩
    · exact ⟨23,by decide,by decide,e.trans (by decide)⟩
  rintro ⟨u,hu,co,r⟩
  rw [r]
  exact squareTable ⟨u,hu⟩ co

theorem fourPrime :
    (∀ n, 2 ≤ n → Sol 4 n) ↔ ∀ p, Nat.Prime p → p % 840 ∈ leftFour → Sol 4 p := by
  rw [primeReduction]
  exact ⟨fun h p hp _ => h p hp,
    fun h p hp => (reduceFour hp.pos).elim id (h p hp)⟩

end Ese
