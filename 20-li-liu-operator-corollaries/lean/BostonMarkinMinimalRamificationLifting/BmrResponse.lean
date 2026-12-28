import BostonMarkinMinimalRamificationLifting.BmrCorrection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {G V : Type} [Group G] [AddCommGroup V]

def gradedAction (t : G) (d : V → G) : Prop :=
  (∀ u, ⁅d u,t⁆ ∈ Subgroup.center G) ∧
  ∀ u v, ∃ z ∈ Subgroup.center G, d (u+v) = d u * d v * z

theorem action_add {d : V → G} {t : G} (h : gradedAction t d) (u v : V) :
    ⁅d (u+v),t⁆ = ⁅d u,t⁆ * ⁅d v,t⁆ := by
  obtain ⟨z,hz,he⟩ := h.2 u v
  have hzt := Subgroup.mem_center_iff.mp hz t
  have hvt := Subgroup.mem_center_iff.mp (h.1 v) (d u)
  rw [he]
  calc
    _ = d u * ⁅d v,t⁆ * (d u)⁻¹ * ⁅d u,t⁆ := by
      simp only [commutatorElement_def,mul_inv_rev]
      rw [mul_assoc _ z t, ← hzt]
      group
    _ = _ := by
      rw [hvt,mul_inv_cancel_right]
      exact (Subgroup.mem_center_iff.mp (h.1 v) _).symm

theorem action_zero {d : V → G} {t : G} (h : gradedAction t d) : ⁅d 0,t⁆ = 1 := by
  have he := action_add h 0 0
  rw [add_zero] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

theorem action_nsmul {d : V → G} {t : G} (h : gradedAction t d) (u : V) (n : ℕ) :
    ⁅d (n • u),t⁆ = ⁅d u,t⁆^n := by
  induction n with
  | zero => rw [zero_smul,action_zero h,pow_zero]
  | succ n ih => rw [succ_nsmul,action_add h,ih,pow_succ]

end BostonMarkinMinimalRamificationLifting

end
