import AffineShiftedStrip.LineFrame

/-! Lift a tensor product of projected lines to ordinary labels. Bound
a matrix there by two distinct weighted Schur sums, then compress. -/
namespace AffineShiftedStrip.LineFrame
open Finset Matrix
noncomputable section
set_option maxHeartbeats 1200000

section Tensor
variable {ι : Type*} {L : ι → Type*} [Fintype ι]

def tensor (P : ∀ i, Matrix (L i) (L i) ℂ) : Matrix (∀ i, L i) (∀ i, L i) ℂ :=
  Matrix.of fun a b => ∏ i, P i (a i) (b i)

theorem tensor_adjoint {P : ∀ i, Matrix (L i) (L i) ℂ} (ha : ∀ i, (P i)ᴴ = P i) :
    (tensor P)ᴴ = tensor P := by
  ext a b
  simp only [tensor,conjTranspose_apply,Matrix.of_apply,Complex.star_def,map_prod]
  exact prod_congr rfl fun i _ => congrArg (fun M : Matrix (L i) (L i) ℂ => M (a i) (b i)) (ha i)

variable [DecidableEq ι] [∀ i, Fintype (L i)]

theorem tensor_mul (P Q : ∀ i, Matrix (L i) (L i) ℂ) :
    tensor P * tensor Q = tensor (fun i => P i * Q i) := by
  ext a b
  simp only [Matrix.mul_apply,tensor,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := L) (fun i c => P i (a i) c * Q i c (b i))).symm

theorem tensor_perp [∀ i, DecidableEq (L i)]
    {o : ∀ i, L i → ℂ} (ho : ∀ i, star (o i) ⬝ᵥ o i = 1) :
    let P := tensor (fun i => perp (o i))
    Pᴴ = P ∧ P*P = P := by
  refine ⟨tensor_adjoint fun i => selfAdjoint _, ?_⟩
  rw [tensor_mul]
  simp only [fun i => projector (ho i)]

end Tensor

variable {I J : Type*} [Fintype I] [Fintype J]

theorem weighted_row (f x : J → ℂ) (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ‖∑ j, f j * x j‖^2 ≤
      (∑ j, ‖f j‖ * r j) * ∑ j, ‖f j‖ / r j * ‖x j‖^2 := by
  let a : J → ℝ := fun j => Real.sqrt ‖f j‖ * Real.sqrt (r j)
  let b : J → ℝ := fun j => Real.sqrt ‖f j‖ / Real.sqrt (r j) * ‖x j‖
  have h₁ (j : J) : a j * b j = ‖f j * x j‖ := by
    have hp := Real.sqrt_pos.mpr (hr j)
    unfold a b
    rw [norm_mul]
    field_simp
    rw [Real.sq_sqrt (norm_nonneg _),mul_comm]
  have h₂ (j : J) : a j^2 = ‖f j‖ * r j := by
    simp only [a,mul_pow,Real.sq_sqrt (hr j).le,Real.sq_sqrt (norm_nonneg _)]
  have h₃ (j : J) : b j^2 = ‖f j‖ / r j * ‖x j‖^2 := by
    simp only [b,mul_pow,div_pow,Real.sq_sqrt (hr j).le,Real.sq_sqrt (norm_nonneg _)]
  have h := sum_mul_sq_le_sq_mul_sq univ a b
  simp only [h₁,h₂,h₃] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h

/-- R controls the rows, C controls the columns. In the analytic estimate
the equality and comparison kernels can have different pairs of constants. -/
theorem weighted_schur (A : Matrix I J ℂ) {u : I → ℝ} {v : J → ℝ} {R C : ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hr : 0 ≤ R)
    (row : ∀ i, ∑ j, ‖A i j‖ * (v j / u i) ≤ R)
    (col : ∀ j, ∑ i, ‖A i j‖ * (u i / v j) ≤ C)
    (x : J → ℂ) :
    energy (A *ᵥ x) ≤ R*C*energy x := by
  have h (i : I) :
      ‖(A *ᵥ x) i‖^2 ≤ R * ∑ j, ‖A i j‖ * (u i / v j) * ‖x j‖^2 := by
    have hw := weighted_row (A i) x (fun j => v j / u i) (fun j => div_pos (hv j) (hu i))
    simp only [div_div_eq_mul_div,mul_div_assoc] at hw
    apply hw.trans
    refine mul_le_mul_of_nonneg_right (row i) (sum_nonneg fun j _ => ?_)
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_pos (hu i) (hv j)).le) (sq_nonneg _)
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [← mul_sum,sum_comm,mul_assoc R]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [energy,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

/-- Applying the signed Gram projections outside the lifted kernel does
not enlarge the Schur bound. -/
theorem compressed_schur (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (hp : Pᴴ = P ∧ P*P = P) (hq : Qᴴ = Q ∧ Q*Q = Q)
    (A : Matrix I J ℂ) {u : I → ℝ} {v : J → ℝ} {R C : ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (row : ∀ i, ∑ j, ‖A i j‖ * (v j / u i) ≤ R)
    (col : ∀ j, ∑ i, ‖A i j‖ * (u i / v j) ≤ C)
    (x : J → ℂ) :
    energy ((P*A*Q) *ᵥ x) ≤ R*C*energy x := by
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact (contract P hp.1 hp.2 _).trans
    ((weighted_schur A hu hv hr row col _).trans
      (mul_le_mul_of_nonneg_left (contract Q hq.1 hq.2 x) (mul_nonneg hr hc)))

end
end AffineShiftedStrip.LineFrame
