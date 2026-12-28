import NoetherCalogeroMoserAndBrauerObstructions.NcmCSkewSquare
import NoetherCalogeroMoserAndBrauerObstructions.NcmFCovariant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Matrix

variable {n : ℕ} {E : Type*} [Field E]

/-- Under congruence by V a constant symmetric part pulls back
to a rank-one symmetric part on the column sums of V. -/
theorem congruence_pair (V A : Matrix (Fin n) (Fin n) E) (r : E)
    (hA : ∀ i j, A i j + A j i = 2 * r * r) (i j : Fin n) :
    (Vᵀ * A * V) i j + (Vᵀ * A * V) j i =
      2 * (r * ∑ a, V a i) * (r * ∑ b, V b j) := by
  have ht : (Vᵀ * A * V) j i = (Vᵀ * Aᵀ * V) i j := by
    rw [← transpose_apply (Vᵀ * A * V) i j, transpose_mul, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  rw [ht, ← Matrix.add_apply, ← Matrix.add_mul, ← Matrix.mul_add]
  simp only [Matrix.mul_apply, Matrix.add_apply, transpose_apply, hA,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem congruence_det (V A : Matrix (Fin n) (Fin n) E) :
    (Vᵀ * A * V).det = V.det ^ 2 * A.det := by
  rw [det_mul, det_mul, det_transpose]
  ring

end

end NoetherCalogeroMoserAndBrauerObstructions
