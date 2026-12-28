import BostonMarkinMinimalRamificationLifting.BmrPrincipalUnits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

variable {R ι : Type} [CommRing R] {c m n : ℕ}

theorem bracket_formula (u v : (Magnus R ι c)ˣ) :
    (⁅u,v⁆).val - 1 = ((u.val-1)*(v.val-1) - (v.val-1)*(u.val-1)) * ((v*u)⁻¹).val := by
  rw [show (u.val-1)*(v.val-1) - (v.val-1)*(u.val-1) =
    (u*v).val - (v*u).val by simp only [Units.val_mul]; noncomm_ring]
  rw [sub_mul, Units.mul_inv, ← Units.val_mul, commutatorElement_def, mul_inv_rev, mul_assoc]

theorem z_bracket (m n : ℕ) :
    ⁅zassenhaus R ι c m,zassenhaus R ι c n⁆ ≤ zassenhaus R ι c (m+n) := by
  apply Subgroup.commutator_le.mpr
  intro u hu v hv
  rw [z_mem] at hu hv ⊢
  rw [bracket_formula]
  apply filtered_right
  apply filtered_sub (filtered_mul hu hv)
  rw [add_comm]
  exact filtered_mul hv hu

theorem z_lower (k : ℕ) :
    (zassenhaus R ι c 1).lowerCentralSeries k ≤ zassenhaus R ι c (k+1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    exact (Subgroup.commutator_mono ih le_rfl).trans (z_bracket _ _)

theorem z_nil : (zassenhaus R ι c 1).lowerCentralSeries c = ⊥ :=
  eq_bot_iff.mpr ((z_lower c).trans_eq (z_end (by omega)))

end BostonMarkinMinimalRamificationLifting

end
