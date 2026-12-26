import AffineShiftedStrip.CartierDeletion.Results

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace AffineShiftedStrip.CartierDeletion.HallBarrier
open Finset
noncomputable section

theorem perturb_power (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show a^n*a-b^n*b=(a^n-b^n)*a+b^n*(a-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,ha,hb,one_pow,Nat.cast_succ]
    linarith

theorem peak {m : ℕ} (N : ℕ) (z y : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hy : ∀ i, ‖y i‖ = 1)
    (roots : ∀ i, z i ^ N = 1)
    (budget : 2*N*∑ i, ‖z i-y i‖ ≤ (m:ℝ)) :
    (m:ℝ) ≤ 2*‖∑ i, y i^N‖ := by
  have h : ‖∑ i, (z i ^ N - y i ^ N)‖ ≤ (N:ℝ)*∑ i, ‖z i-y i‖ := by
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      perturb_power _ _ (hz i) (hy i) _)
  rw [sum_sub_distrib] at h
  have d := norm_sub_norm_le (∑ i, z i ^ N) (∑ i, y i ^ N)
  have e : ‖∑ i, z i ^ N‖ = (m:ℝ) := by simp [roots]
  linarith only [d,e,h,budget]

/-- A family is tested in each weight, including all cross terms.
The test type may itself encode each fixed factor budget. -/
def Hall {ι : Type*} (I : Finset ι) (w : ι → ℝ) (d : ℕ) (C : ℝ)
    (T : ℕ → Type*) (ev : ∀ k, T k → ι → ℂ) (H : ∀ k, T k → ℝ) : Prop :=
  ∀ k (A : T k), ∑ i ∈ I, w i * ‖ev k A i‖^2 ≤ C*3^(k-2*d)*H k A

def Fixed {ι P : Type*} (K : ℕ) (deg : P → ℕ) (χ ω : ι → P → ℂ) : Prop :=
  ∀ i p, deg p ≤ K → ω i p = χ i p

/-- Restricting to a positive-mass good set preserves the entire family
of Hall tests. The lower bound is derived from the spectral motion budget. -/
theorem retained {ι P : Type*} {m : ℕ} (K N d : ℕ) (deg : P → ℕ)
    (χ ω : ι → P → ℂ) (I J : Finset ι) (sub : J ⊆ I) (w : ι → ℝ)
    (z y : ι → Fin m → ℂ) (Z : ι → ℂ)
    (C : ℝ) (T : ℕ → Type*) (ev : ∀ k, T k → ι → ℂ) (H : ∀ k, T k → ℝ)
    (fixed : Fixed K deg χ ω) (hall : Hall I w d C T ev H)
    (pos : ∀ i ∈ I, 0 ≤ w i)
    (hz : ∀ i ∈ J, ∀ j, ‖z i j‖ = 1) (hy : ∀ i ∈ J, ∀ j, ‖y i j‖ = 1)
    (roots : ∀ i ∈ J, ∀ j, z i j ^ N = 1)
    (motion : ∀ i ∈ J, 2*N*∑ j, ‖z i j-y i j‖ ≤ (m:ℝ))
    (spectrum : ∀ i ∈ J, Z i = -(∑ j, y i j ^ N)) :
    Fixed K deg χ ω ∧ Hall J w d C T ev H ∧
    (∑ i ∈ J, w i)*(m:ℝ)^4 ≤ 16*∑ i ∈ J, w i*‖Z i‖^4 := by
  refine ⟨fixed, fun k A => ?_, ?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ =>
      mul_nonneg (pos i hi) (sq_nonneg _))).trans (hall k A)
  · rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [spectrum i hi,norm_neg,← mul_assoc]
    exact EulerWindow.retained _ _ _ (by positivity) (pos i (sub hi))
      (peak N (z i) (y i) (hz i hi) (hy i hi) (roots i hi) (motion i hi))

theorem no_saving (mass fourth saving : ℝ) (m : ℕ)
    (positive : 0 < mass) (hm : 0 < m) (hs : saving < 1/16)
    (lower : mass*(m:ℝ)^4 ≤ 16*fourth) :
    ¬ fourth ≤ saving*(mass*(m:ℝ)^4) := by
  intro h
  linarith only [lower,h,mul_lt_mul_of_pos_right hs (by positivity : 0 < mass*(m:ℝ)^4)]

end
end AffineShiftedStrip.CartierDeletion.HallBarrier
