import Mathlib
import ArtinPrimeDistribution.TailTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.BinaryBudget

/-- A two-factor bound at every frequency gives a square budget for the difference. -/
theorem two_squares (x y b : ℝ) (h : |x-y| ≤ b) :
    (x^2-y^2)^2 ≤ 2*b^2*(x^2+y^2) := by
  have hb : (x-y)^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x-y)) h 2
  rw [sq_sub_sq, mul_pow]
  calc
    _ ≤ (2*(x^2+y^2))*b^2 :=
      mul_le_mul (by nlinarith [sq_nonneg (x-y)] : (x+y)^2 ≤ 2*(x^2+y^2))
        hb (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Major-arc energy controls the cross term when replacing a truncated density. -/
theorem squared_difference {ι : Type} (s : Finset ι) (x y : ι → ℝ)
    (A B : ℝ) (ha : ∑ i ∈ s, (x i-y i)^2 ≤ A)
    (hb : ∑ i ∈ s, (x i+y i)^2 ≤ B) :
    (∑ i ∈ s, (x i ^ 2 - y i ^ 2)) ^ 2 ≤ A*B := by
  simp_rw [sq_sub_sq]
  rw [mul_comm A]
  exact TailTransfer.block s (fun i => x i + y i) (fun i => x i - y i) A B hb ha

/-- At most two one-sided losses per unordered test on a sum. -/
theorem deleted {G : Type} [AddCommGroup G] [Fintype G] (p f : G → ℚ)
    (hle : ∀ x, f x ≤ p x) (n : G) :
    ∑ x : G, (p x*p (n-x)-f x*f (n-x)) ≤
      2 * ∑ x : G, (p x-f x)*p (n-x) := by
  let u (x : G) := (p x-f x)*p (n-x)
  have hs : ∑ x, u (n-x) = ∑ x, u x := Equiv.sum_comp (Equiv.subLeft n) u
  calc
    _ ≤ ∑ x, (u x + u (n-x)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [u, sub_sub_cancel]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hle i)) (sub_nonneg.mpr (hle (n-i)))]
    _ = _ := by rw [Finset.sum_add_distrib, hs, two_mul]

/-- The choice of a denominator cut balances the hybrid and minor-arc exponents. -/
theorem hybrid (d w : ℚ) (h : d+w ≤ 1/2) :
    (1+d+w)/2 ≤ 3/4 := by linarith

theorem fourth_budget (b η : ℚ) (he : 0 < η) (hb : b ≤ η/10) :
    2*(3/4+b) + 1 - 2 < 1/2 + η := by linarith

/-- The two linear forms in the critical window have coinciding roots exactly
when their sum is zero in the residue field. -/
theorem same_root {K : Type} [Field K] (l n : K) (hl : l ≠ 0) :
    (∃ k : K, 1+k*l = 0 ∧ n-1-k*l = 0) ↔ n = 0 := by
  constructor
  · rintro ⟨k, hk, hn⟩
    linear_combination hk + hn
  · rintro rfl
    exact ⟨-1/l, by rw [div_mul_cancel₀ _ hl]; ring, by rw [div_mul_cancel₀ _ hl]; ring⟩

end ArtinPrimeDistribution.BinaryBudget
