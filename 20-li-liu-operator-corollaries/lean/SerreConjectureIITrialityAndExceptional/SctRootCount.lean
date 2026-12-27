import SerreConjectureIITrialityAndExceptional.SctRootMembership

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

theorem counts : (enum false 8 8 0).length = 112 ∧ (enum true 8 8 0).length = 128 := by
  decide +kernel

theorem exactCard : roots.toFinset.card = 240 := by
  have h : roots.Nodup := by
    rw [roots, List.nodup_append]
    refine ⟨unique _ _ _ _, unique _ _ _ _, ?_⟩
    rintro x hx y hy rfl
    have a := ((mem_enum _ _ _ _ (by decide) x).mp hx).1 0
    have b := ((mem_enum _ _ _ _ (by decide) x).mp hy).1 0
    simp at a b
    omega
  rw [List.toFinset_card_of_nodup h, roots, List.length_append, counts.1, counts.2]

end SerreConjectureIITrialityAndExceptional.E8
