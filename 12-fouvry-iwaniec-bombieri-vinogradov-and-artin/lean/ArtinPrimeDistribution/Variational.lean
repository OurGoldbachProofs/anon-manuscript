import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.Variational

/-- Integer Hankel forms obtained by clearing the common simplex denominator. -/
def hankel (s : Finset ℕ) (v m : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ s, ∑ j ∈ s, v i * v j * m (i+j+r)

/-- A symmetric operator lets all powers act on the right input. -/
theorem shift {V : Type} (T : V → V) (B : V → V → ℤ)
    (h : ∀ a b, B (T a) b = B a (T b)) (a b : V) (i j : ℕ) :
    B (T^[i] a) (T^[j] b) = B a (T^[i+j] b) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', h, ← Function.iterate_succ_apply' T j b, ih]
    rw [Nat.succ_add, Nat.add_succ]

theorem krylov {V : Type} (T : V → V) (B : V → V → ℤ)
    (h : ∀ a b, B (T a) b = B a (T b)) (e : V) (s : Finset ℕ)
    (v : ℕ → ℤ) (r : ℕ) :
    (∑ i ∈ s, ∑ j ∈ s, v i * v j * B (T^[i] e) (T^[j+r] e)) =
      hankel s v (fun d => B e (T^[d] e)) r := by
  simp only [shift T B h, hankel, Nat.add_assoc]

/-- Back substitution, expressed as a scalar Schur complement. -/
theorem complete_square (a b c x y : ℤ) :
    a * (a*x^2 + 2*b*x*y + c*y^2) =
      (a*x + b*y)^2 + (a*c-b^2)*y^2 := by ring

theorem negative_direction {a b c : ℤ} (ha : 0 < a) (hn : a*c < b^2) :
    a*(-b)^2 + 2*b*(-b)*a + c*a^2 < 0 := by
  have h := mul_neg_of_pos_of_neg ha (sub_neg.mpr hn)
  linarith only [h]

theorem weighted_threshold {I J k total M : ℚ}
    (hi : 0 < I) (hm : M * I < J) (ht : 0 < total)
    (hw : 4*k < M * total) : 4*k*I < J*total := by
  calc
    _ < M*total*I := mul_lt_mul_of_pos_right hw hi
    _ = M*I*total := by ring
    _ < _ := mul_lt_mul_of_pos_right hm ht

/-- Nonnegative weights on integers with at most m successes cannot beat the mean. -/
theorem many {ι : Type} (s : Finset ι) (w n : ι → ℚ) (m : ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : m * ∑ i ∈ s, w i < ∑ i ∈ s, n i * w i) :
    ∃ i ∈ s, m < n i := by
  by_contra! hf
  rw [Finset.mul_sum] at h
  exact h.not_ge (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hf i hi) (hw i hi))

/-- The constant polynomial already gives this exact first moment. -/
theorem first_moment (k : ℕ) :
    (2 : ℚ) * k / (k+1) < 2 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith

end ArtinPrimeDistribution.Variational
