import SerreConjectureIITrialityAndExceptional.SctRootCone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

def member (j : Fin 8) (x : Vec) : Bool := coefficients x j % marks j == 0

def subsystem (j : Fin 8) := roots.filter (member j)

theorem generatedLattice (x : Vec) (hx : IsRoot x) (j : Fin 8) :
    x ∈ subsystem j ↔ ∃ v : Vec, v j = 0 ∧ ∃ k : ℤ, x = reconstruct (v - k • marks) := by
  have h := (simpleCone x hx).1
  simp only [subsystem,List.mem_filter,(membership x).mpr hx,true_and,member,beq_iff_eq,
    ← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨coefficients x - k • marks,?_, -k, ?_⟩
    · simp [hk,mul_comm]
    · rw [neg_smul,sub_neg_eq_add,sub_add_cancel,h]
  · rintro ⟨v,hv,k,rfl⟩
    refine ⟨-k,?_⟩
    simp [coordinates,hv,mul_comm]

def sizes : Fin 8 → ℕ := ![112,72,58,38,40,52,78,128]

theorem eightSizes : ∀ i, (subsystem i).length = sizes i := by decide +kernel

end SerreConjectureIITrialityAndExceptional.E8
