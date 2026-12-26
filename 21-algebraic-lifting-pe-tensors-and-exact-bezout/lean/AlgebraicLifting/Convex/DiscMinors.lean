import AlgebraicLifting.Convex.DiscPolarization
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! # Expansion of the mixed discriminant along a diagonal argument

Group row assignments by the row receiving the diagonal matrix. The
resulting determinants expand into principal minors of one smaller size.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix Equiv Finset

variable {n : ℕ} {F : Type*} [Field F]
local notation "Mat" => Matrix (Fin (n + 2)) (Fin (n + 2)) F

/-- The principal submatrix obtained by deleting row and column `i`. -/
def omitIndex (i : Fin (n + 2)) (A : Mat) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  A.submatrix i.succAbove i.succAbove

theorem omitIndex_one (i : Fin (n + 2)) :
    omitIndex i (1 : Mat) = 1 :=
  submatrix_one _ Fin.succAbove_right_injective

theorem omitIndex_diagonal (i : Fin (n + 2)) (x : Fin (n + 2) → F) :
    omitIndex i (diagonal x) = diagonal (x ∘ i.succAbove) :=
  submatrix_diagonal _ _ Fin.succAbove_right_injective

theorem det_assigned_diagonal (A : Fin (n + 1) → Mat) (x : Fin (n + 2) → F)
    (i : Fin (n + 2)) (σ : Perm (Fin (n + 1))) :
    det (Matrix.of fun j k =>
      vecCons (diagonal x) A ((Perm.decomposeFin'Symm i σ⁻¹)⁻¹ j) j k) =
      x i * det (Matrix.of fun j k => omitIndex i (A (σ j)) j k) := by
  rw [det_succ_row _ i, sum_eq_single i]
  · have he (j : Fin (n + 1)) :
        (Perm.decomposeFin'Symm i σ⁻¹)⁻¹ (i.succAbove j) = (σ j).succ := by
      simpa using Perm.decomposeFin'Symm_symm_succAbove i σ⁻¹ (σ j)
    have h0 : (Perm.decomposeFin'Symm i σ⁻¹)⁻¹ i = 0 :=
      Perm.decomposeFin'Symm_symm_eq_zero _ _
    simp only [of_apply, h0, cons_val_zero, diagonal_apply_eq, pow_add, ← mul_pow,
      neg_mul_neg, one_mul, one_pow]
    congr 2
    ext j k
    simp only [submatrix_apply, of_apply, he, cons_val_succ]
    rfl
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem mixedDisc_diagonal [CharZero F] (A : Fin (n + 1) → Mat) (x : Fin (n + 2) → F) :
    (n + 2 : F) * mixedDisc (vecCons (diagonal x) A) =
    ∑ i, x i * mixedDisc (fun k => omitIndex i (A k)) := by
  rw [mixedDisc_eq]
  conv_lhs =>
    arg 2; arg 2
    rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin (n + 2)))),
      ← Equiv.sum_comp Perm.decomposeFin'.symm, Fintype.sum_prod_type]
  rw [Nat.factorial_succ, Nat.cast_mul, show (↑(n + 1 + 1 : ℕ) : F) = n + 2 by push_cast; ring,
    _root_.mul_inv_rev,
    mul_assoc _ ((n : F) + 2)⁻¹, mul_left_comm, mul_inv_cancel_left₀
      (by exact_mod_cast (show n + 2 ≠ 0 from Nat.succ_ne_zero _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mixedDisc_eq, mul_left_comm (x i), Finset.mul_sum _ _ (x i)]
  congr 1
  conv_lhs => rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin (n + 1))))]
  exact Finset.sum_congr rfl fun σ _ => det_assigned_diagonal A x i σ

theorem mixedDisc_one [CharZero F] (A : Fin (n + 1) → Mat) :
    (n + 2 : F) * mixedDisc (vecCons 1 A) =
    ∑ i, mixedDisc (fun k => omitIndex i (A k)) := by
  simpa only [diagonal_one, one_mul] using mixedDisc_diagonal A (fun _ => 1)

end AlgebraicLifting.Convex
