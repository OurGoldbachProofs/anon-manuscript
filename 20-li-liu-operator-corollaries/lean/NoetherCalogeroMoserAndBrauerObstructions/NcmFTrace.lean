import NoetherCalogeroMoserAndBrauerObstructions.NcmFFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

theorem altAction_eq_of_sign_eq (x : ratField k n) (hx : x ∈ altField k n)
    (σ τ : Equiv.Perm (Fin n)) (h : sign σ = sign τ) :
    permAction k n σ x = permAction k n τ x := by
  have hfix := (mem_altField k n x).mp hx (τ⁻¹ * σ) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  rw [map_mul, AlgEquiv.mul_apply, map_inv] at hfix
  exact (AlgEquiv.symm_apply_eq (permAction k n τ)).mp hfix

theorem odd_action_twice (x : ratField k n) (hx : x ∈ altField k n)
    (σ τ : Equiv.Perm (Fin n)) (hσ : sign σ = -1) (hτ : sign τ = -1) :
    permAction k n σ (permAction k n τ x) = x := by
  rw [← AlgEquiv.mul_apply, ← map_mul]
  exact (mem_altField k n x).mp hx _ (by simp [hσ, hτ])

theorem quadratic_trace_mem (x : ratField k n) (hx : x ∈ altField k n)
    (τ : Equiv.Perm (Fin n)) (hτ : sign τ = -1) :
    x + permAction k n τ x ∈ symField k n := by
  apply (mem_symField k n _).mpr
  intro σ
  rw [map_add]
  rcases Int.units_eq_one_or (sign σ) with hσ | hσ
  · rw [(mem_altField k n _).mp hx σ hσ, ← AlgEquiv.mul_apply, ← map_mul]
    rw [altAction_eq_of_sign_eq k n x hx (σ * τ) τ (by simp [hσ])]
  · rw [odd_action_twice k n x hx σ τ hσ hτ,
      altAction_eq_of_sign_eq k n x hx σ τ (hσ.trans hτ.symm), add_comm]

theorem quadratic_norm_mem (x : ratField k n) (hx : x ∈ altField k n)
    (τ : Equiv.Perm (Fin n)) (hτ : sign τ = -1) :
    x * permAction k n τ x ∈ symField k n := by
  apply (mem_symField k n _).mpr
  intro σ
  rw [map_mul]
  rcases Int.units_eq_one_or (sign σ) with hσ | hσ
  · rw [(mem_altField k n _).mp hx σ hσ, ← AlgEquiv.mul_apply, ← map_mul]
    rw [altAction_eq_of_sign_eq k n x hx (σ * τ) τ (by simp [hσ])]
  · rw [odd_action_twice k n x hx σ τ hσ hτ,
      altAction_eq_of_sign_eq k n x hx σ τ (hσ.trans hτ.symm), mul_comm]

end

end NoetherCalogeroMoserAndBrauerObstructions
