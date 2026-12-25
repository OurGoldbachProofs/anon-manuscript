import CondensedAnalytic.OperatorIdeals.C3Buckets

/-! Rescaling and concatenating exact finite presentations. -/
noncomputable section
open Finset
namespace CondensedAnalytic.OperatorIdeals.C3
variable {ι : Type} [Fintype ι]

theorem HalfCost.scale {M : ι → ι → ℝ} {a : ℝ} (h : HalfCost M a) (c : ℝ) :
    HalfCost (fun i j => c * M i j) (|c| * a) := by
  obtain ⟨τ,ft,x,y,he,hb⟩ := h
  refine ⟨τ,ft,fun t => c • x t,y,?_,?_⟩
  · intro i j
    dsimp only
    rw [he,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  simp_rw [norm_smul, Real.norm_eq_abs c,mul_assoc,Real.sqrt_mul (abs_nonneg c)]
  rw [← mul_sum,mul_pow,Real.sq_sqrt (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem HalfCost.sum {κ : Type} [Fintype κ] {M : κ → ι → ι → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ k, HalfCost (M k) a) :
    HalfCost (fun i j => ∑ k, M k i j) ((Fintype.card κ:ℝ)^2*a) := by
  unfold HalfCost at h
  choose τ ft x y he hb using h
  let _ : ∀ k, Fintype (τ k) := ft
  refine ⟨Σ k, τ k,inferInstance,fun z => x z.1 z.2,fun z => y z.1 z.2,?_,?_⟩
  · intro i j
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun k _ => he k i j
  rw [Fintype.sum_sigma]
  have hh (k : κ) : (∑ t, Real.sqrt (‖x k t‖ * ∑ i, |y k t i|)) ≤ Real.sqrt a :=
    le_of_sq_le_sq ((hb k).trans_eq (Real.sq_sqrt ha).symm) (Real.sqrt_nonneg _)
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (sum_le_sum (s := univ) (fun k _ => hh k)) 2).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,mul_pow,Real.sq_sqrt ha]

end CondensedAnalytic.OperatorIdeals.C3
