module
public import SparseProgressionsJ4.Defs
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
noncomputable section
variable {α : Type} (s : Finset α)

theorem markov (x : α → ℝ) {ε : ℝ} (he : 0 < ε) :
    ((s.filter fun i => ε ≤ |x i|).card : ℝ) * ε^2 ≤ ∑ i ∈ s, x i ^ 2 := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun i => ε ≤ |x i|) s) (f := fun i => x i ^ 2)
    (by intros; positivity)).trans'
  apply Finset.sum_le_sum
  intro i hi
  simpa using pow_le_pow_left₀ he.le (Finset.mem_filter.mp hi).2 2

theorem cauchy (x : α → ℝ) :
    (∑ i ∈ s, x i)^2 ≤ s.card * ∑ i ∈ s, x i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) x

-- In units XT, sigma denotes the relative singular series and R the normalized count.
theorem survivors (R σ : α → ℝ) {c D : ℝ} (hc : 0 < c) (hd : 0 < D)
    (mass : 2*c*s.card ≤ ∑ i ∈ s, R i)
    (cap : ∀ i ∈ s, |R i| ≤ σ i)
    (moment : ∑ i ∈ s, σ i ^ 2 ≤ s.card * D^2) :
    (c/D)^2 * s.card ≤ ((s.filter fun i => c/D * σ i ≤ R i).card : ℝ) := by
  let a := s.filter fun i => c/D * σ i ≤ R i
  have hs := (cauchy s σ).trans (mul_le_mul_of_nonneg_left moment (by positivity))
  have hsum : ∑ i ∈ s, σ i ≤ s.card * D := by
    nlinarith [show 0 ≤ (s.card:ℝ)*D by positivity]
  have survivorMass : c * s.card ≤ ∑ i ∈ a, R i := by
    have h : ∑ i ∈ s, R i ≤ ∑ i ∈ s, ((if c/D * σ i ≤ R i then R i else 0) + c/D * σ i) := by
      apply Finset.sum_le_sum
      intro i hi
      have := (abs_nonneg _).trans (cap i hi)
      split <;> first | exact le_add_of_nonneg_right (by positivity) | linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at h
    have hb := mul_le_mul_of_nonneg_left hsum (show 0 ≤ c/D by positivity)
    rw [show c/D*(s.card*D) = c*s.card by field_simp] at hb
    unfold a
    linarith
  have hsq : ∑ i ∈ a, R i ^ 2 ≤ s.card * D^2 := by
    apply le_trans _ moment
    apply (Finset.sum_le_sum_of_subset_of_nonneg (show a ⊆ s from Finset.filter_subset _ _)
      (f := fun i => σ i ^ 2) (by intros; positivity)).trans'
    apply Finset.sum_le_sum
    intro i hi
    simpa using pow_le_pow_left₀ (abs_nonneg _) (cap i (Finset.mem_filter.mp hi).1) 2
  have h := (pow_le_pow_left₀ (by positivity) survivorMass 2).trans
    ((cauchy a R).trans (mul_le_mul_of_nonneg_left hsq (by positivity)))
  by_cases e : s.card = 0
  · simp [e]
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  change _ ≤ (a.card:ℝ) * D^2 * s.card
  linarith

end
end SparseProgressionsJ4
