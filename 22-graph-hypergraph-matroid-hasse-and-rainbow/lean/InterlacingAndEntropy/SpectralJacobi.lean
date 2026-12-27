module

public import InterlacingAndEntropy.MixedDirections
public import InterlacingAndEntropy.EntropyMixedRank

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem second_moved (σ : Equiv.Perm V) (hs : σ ≠ 1) (i : V) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hs
  ext j
  by_cases hj : j = i
  · subst j
    change σ i = i
    by_contra hi
    exact hi (σ.injective (h _ hi))
  exact h _ hj

/-- Only the identity permutation contributes to the linear term. -/
theorem scalar_slope (A : Matrix V V ℂ) (t : ℂ) :
    slope (t • (1 : Matrix V V ℂ)) A = t ^ (Fintype.card V - 1) * A.trace := by
  unfold slope
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [Matrix.trace, ← mul_sum]
  · intro σ _ hσ
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i _
    apply mul_eq_zero_of_left
    obtain ⟨j, hj, hm⟩ := second_moved σ hσ i
    exact prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩)
      (by simp [Matrix.one_apply_ne hm])

theorem scalar_step (A : Matrix V V ℂ) {t : ℝ} (ht : 0 < t) (ha : A.trace.re < t) :
    0 < (step A Matrix.det ((t : ℂ) • (1 : Matrix V V ℂ))).re := by
  rw [step, (det_derivative _ A).deriv, scalar_slope, det_smul, det_one, mul_one]
  cases isEmpty_or_nonempty V with
  | inl h => simp [Matrix.trace]
  | inr h =>
    have hpow : (t : ℂ)^Fintype.card V = (t : ℂ)^(Fintype.card V - 1) * (t : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos (α := V))]
    rw [hpow, ← mul_sub, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.ofReal_re]
    exact mul_pos (pow_pos ht _) (sub_pos.mpr ha)

end InterlacingAndEntropy.Mixed
