import ExactOddAsymptotic.Threshold.OverHalfBetti
import ExactOddAsymptotic.Threshold.OverHalfEntropy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Threshold.OverHalf
noncomputable section

/-- Coefficient of w^j before dividing by (1-w), with the global sign omitted.
    The formula is used for j ≤ d ≤ k. R and A are the coefficients of
    the rough cycle series and its reciprocal. -/
def roughTerm (R A : ℕ → ℝ) (d k j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), A (d-i) * R i * A (j-i) * R (k-(j-i))

def roughLeg (R A : ℕ → ℝ) (d k j : ℕ) : ℝ :=
  (-1:ℝ)^(d+j) * ∑ t ∈ Finset.range (j+1), roughTerm R A d k t

theorem adjacent (R A : ℕ → ℝ) (d k : ℕ) (hd : 0 < d) :
    roughLeg R A d k d + roughLeg R A d k (d-1) =
      ∑ i ∈ Finset.range (d+1), A (d-i)^2 * R i * R (k-(d-i)) := by
  have h : (-1:ℝ)^(d+d) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have h' : (-1:ℝ)^(d+(d-1)) = -1 := by
    rw [show d+d = d+(d-1)+1 by omega, pow_succ] at h
    linarith
  unfold roughLeg
  rw [h, h', Nat.sub_add_cancel hd, Finset.sum_range_succ, one_mul, neg_one_mul,
    add_comm _ (roughTerm _ _ _ _ _), add_assoc, add_neg_cancel, add_zero]
  unfold roughTerm
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rough_floor (R A : ℕ → ℝ) (d k : ℕ) (hd : 0 < d)
    (hR : ∀ i, 0 ≤ R i) (hA : A 0 = 1) :
    R d * R k ≤ |roughLeg R A d k d| + |roughLeg R A d k (d-1)| := by
  apply le_trans _ (add_le_add (le_abs_self _) (le_abs_self _))
  rw [adjacent R A d k hd, Finset.sum_range_succ, Nat.sub_self, hA, Nat.sub_zero,
    one_pow, one_mul]
  apply le_add_of_nonneg_left
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (hR i)) (hR _)

theorem absolute_cost (R A : ℕ → ℝ) (d k : ℕ) (hd : 0 < d)
    (hR : ∀ i, 0 ≤ R i) (hA : A 0 = 1) (cost₁ cost₂ : ℝ)
    (h₁ : 0 ≤ cost₁) (h₂ : 0 ≤ cost₂) :
    R d * R k * min cost₁ cost₂ ≤
      |roughLeg R A d k d| * cost₁ + |roughLeg R A d k (d-1)| * cost₂ := by
  apply le_trans (mul_le_mul_of_nonneg_right (rough_floor R A d k hd hR hA) (le_min h₁ h₂))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))

/-- Summing the two Pieri legs with alternating signs leaves the endpoint. -/
theorem alternating_pieri (a : ℕ → ℝ) (d : ℕ) :
    a 0 + (∑ i ∈ Finset.range d, (-1:ℝ)^(i+1) * (a i + a (i+1))) = (-1:ℝ)^d * a d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

theorem cOne_floor (n m d : ℕ) (hm : 2 ≤ m) :
    (m-1).choose d * (n+m-2).choose (2*m-2) ≤ cOne n m d := by
  unfold cOne
  have h := Finset.single_le_sum (f := fun j : ℕ => if j ≤ d then
    (m-1-j).choose (d-j) * (n+m-2-j).choose (2*m-2-j) else 0)
    (fun i _ => Nat.zero_le _) (show 0 ∈ Finset.range (m-1) from Finset.mem_range.mpr (by omega))
  simpa using h

end
end ExactOddAsymptotic.Threshold.OverHalf
