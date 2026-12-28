module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdt

variable {K : Type} [Field K] [Fintype K]

def phase (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

theorem phase_toggle (a : ZMod 2) : phase (1 + a) = -phase a := by
  revert a
  decide

theorem orthogonal [DecidableEq K] (tr : K →+ ZMod 2) (nt : ∃ a, tr a = 1) (z : K) :
    (∑ t, phase (tr (t*z))) = if z = 0 then (Fintype.card K : ℤ) else 0 := by
  classical
  by_cases h : z = 0
  · simp [h,phase]
  rw [ite_eq_right h]
  obtain ⟨a,ha⟩ := nt
  have e := Equiv.sum_comp (Equiv.addLeft (a/z)) (fun t => phase (tr (t*z)))
  simp only [Equiv.coe_addLeft,add_mul,div_mul_cancel₀ _ h,map_add,ha,
    phase_toggle,Finset.sum_neg_distrib] at e
  omega

variable {I J : Type} [Fintype J] [Fintype I] [DecidableEq I]

noncomputable def mass (tr : K →+ ZMod 2) (q : (I → K) → J → K) : ℤ :=
  ∑ x, ∏ j, ∑ t, phase (tr (t * q x j))

theorem mass_iff (tr : K →+ ZMod 2) (nt : ∃ a, tr a = 1)
    (q : (I → K) → J → K) :
    0 < mass tr q ↔ ∃ x, ∀ j, q x j = 0 := by
  classical
  unfold mass
  simp only [orthogonal tr nt]
  have hc : 0 < (Fintype.card K : ℤ) := by exact_mod_cast Fintype.card_pos
  constructor
  · intro h
    by_contra! no
    have hz : (∑ x, ∏ j, if q x j = 0 then (Fintype.card K : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      obtain ⟨j,hj⟩ := no x
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    omega
  · rintro ⟨x,hx⟩
    apply Finset.sum_pos'
    · intro y _
      apply Finset.prod_nonneg
      intro i _
      split <;> omega
    · refine ⟨x,Finset.mem_univ _,Finset.prod_pos fun i _ => ?_⟩
      rw [ite_eq_left (hx i)]
      exact hc

end Qdt
