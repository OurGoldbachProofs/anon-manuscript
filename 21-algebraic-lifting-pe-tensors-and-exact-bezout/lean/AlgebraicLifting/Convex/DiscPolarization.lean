import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Perm

/-! # Polarization of the determinant

The normalization makes the diagonal equal to the determinant. Each summand
draws row `i` from argument `σ i`. We bundle the polarization as a multilinear
map, so arbitrary sets of slots can later be varied together.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix

variable {n : ℕ} {F : Type*} [Field F] 

/-- One row chosen from each matrix in order. -/
def rowDet (n : ℕ) (F : Type*) [Field F] :
    MultilinearMap (RingHom.id F) (fun _ : Fin n => Matrix (Fin n) (Fin n) F) F :=
  detRowAlternating.toMultilinearMap.compLinearMap fun i =>
    (LinearMap.proj i).comp (Matrix.rowLinearEquiv (Fin n) (Fin n) F F).toLinearMap

/-- The normalized symmetric polarization as a multilinear form. -/
def mixedDiscForm (n : ℕ) (F : Type*) [Field F] :
    MultilinearMap (RingHom.id F) (fun _ : Fin n => Matrix (Fin n) (Fin n) F) F :=
  (n.factorial : F)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
    MultilinearMap.domDomCongr σ (rowDet n F)

/-- The mixed discriminant of an ordered family of square matrices. -/
def mixedDisc (A : Fin n → Matrix (Fin n) (Fin n) F) : F :=
  mixedDiscForm n F A

theorem mixedDisc_eq (A : Fin n → Matrix (Fin n) (Fin n) F) :
    mixedDisc A = (n.factorial : F)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      det (Matrix.of fun i j => A (σ i) i j) := by
  rw [mixedDisc, mixedDiscForm, smul_apply, sum_apply]
  rfl

theorem mixedDisc_const [CharZero F] (B : Matrix (Fin n) (Fin n) F) :
    mixedDisc (fun _ => B) = B.det := by
  rw [mixedDisc_eq]
  change (n.factorial : F)⁻¹ * (∑ _ : Equiv.Perm (Fin n), B.det) = B.det
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast n.factorial_ne_zero) _

theorem mixedDisc_perm (A : Fin n → Matrix (Fin n) (Fin n) F)
    (e : Equiv.Perm (Fin n)) : mixedDisc (A ∘ e) = mixedDisc A := by
  rw [mixedDisc_eq, mixedDisc_eq]
  exact congrArg ((n.factorial : F)⁻¹ * ·) <|
    Equiv.sum_comp (Equiv.mulLeft e) fun σ : Equiv.Perm (Fin n) =>
      det (Matrix.of fun i j => A (σ i) i j)

theorem mixedDisc_add (A : Fin n → Matrix (Fin n) (Fin n) F)
    (i : Fin n) (B C : Matrix (Fin n) (Fin n) F) :
    mixedDisc (Function.update A i (B + C)) =
    mixedDisc (Function.update A i B) + mixedDisc (Function.update A i C) :=
  (mixedDiscForm n F).map_update_add A i B C

theorem mixedDisc_smul (A : Fin n → Matrix (Fin n) (Fin n) F)
    (i : Fin n) (t : F) (B : Matrix (Fin n) (Fin n) F) :
    mixedDisc (Function.update A i (t • B)) =
    t * mixedDisc (Function.update A i B) :=
  (mixedDiscForm n F).map_update_smul A i t B

theorem continuous_mixedDisc :
    Continuous (mixedDisc : (Fin n → Matrix (Fin n) (Fin n) ℝ) → ℝ) := by
  simp_rw [funext mixedDisc_eq]
  refine continuous_const.mul (continuous_finsetSum _ fun σ _ =>
    Continuous.matrix_det (continuous_matrix fun i j => ?_))
  change Continuous (fun A : Fin n → Matrix (Fin n) (Fin n) ℝ => A (σ i) i j)
  exact (continuous_apply (σ i)).matrix_elem i j

end AlgebraicLifting.Convex
