import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {ι K : Type*} [Field K]

/-- Zero momenta. The convention for inversion in a field supplies the diagonal zeros. -/
noncomputable def lax (x : ι → K) : Matrix ι ι K :=
  Matrix.of fun i j => (x i - x j)⁻¹

theorem lax_diag (x : ι → K) (i : ι) : lax x i i = 0 := by
  simp [lax]

theorem lax_skew (x : ι → K) : (lax x)ᵀ = -lax x := by
  ext i j
  simp only [lax, transpose_apply, of_apply, Matrix.neg_apply]
  rw [← neg_sub, inv_neg]

variable [DecidableEq ι] [Fintype ι]

noncomputable def spectral (x : ι → K) := lax x * diagonal x

theorem spectral_entry (x : ι → K) (i j : ι) :
    spectral x i j = x j / (x i - x j) := by
  rw [spectral, mul_diagonal, div_eq_inv_mul]
  rfl

theorem lax_commutator (x : ι → K) (h : Function.Injective x) :
    diagonal x * lax x - lax x * diagonal x =
    vecMulVec (fun _ => 1) (fun _ => 1) - 1 := by
  ext i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [lax_diag]
  · simp only [hij, ↓reduceIte, one_mul, sub_zero, lax, of_apply]
    rw [mul_comm _ (x j), ← sub_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (h.ne hij))]

end NoetherCalogeroMoserAndBrauerObstructions
