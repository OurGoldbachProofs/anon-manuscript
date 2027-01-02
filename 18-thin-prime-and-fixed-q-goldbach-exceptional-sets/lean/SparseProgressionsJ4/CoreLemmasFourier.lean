module
public import SparseProgressionsJ4.CoreLemmasEnergy
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
noncomputable section

theorem parseval {α β : Type} (s : Finset α) (b : Finset β) (F : α → β → ℝ)
    (a : β → ℝ) [DecidableEq β]
    (orth : ∀ j ∈ b, ∀ k ∈ b, ∑ i ∈ s, F i j * F i k = if j = k then (s.card:ℝ) else 0) :
    ∑ i ∈ s, (∑ j ∈ b, a j * F i j)^2 = s.card * ∑ j ∈ b, a j^2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  have e (k : β) (hk : k ∈ b) :
      ∑ i ∈ s, a k * F i k * (a j * F i j) =
        if j = k then (s.card:ℝ)*(a j * a j) else 0 := by
    simp_rw [show ∀ i, a k * F i k * (a j * F i j) =
      a j * a k * (F i j * F i k) from fun i => by ring]
    rw [← Finset.mul_sum, orth j hj k hk]
    split <;> first | subst k; ring | ring
  rw [Finset.sum_congr rfl e]
  simp [hj]

theorem convolutionBudget {β : Type} (b : Finset β) (a x y u w : β → ℝ)
    {K : ℝ} (hx : ∑ j ∈ b, x j^2 ≤ K) (hy : ∑ j ∈ b, y j^2 ≤ K)
    (hu : ∑ j ∈ b, u j ≤ K) (hw : ∑ j ∈ b, w j ≤ K)
    (h : ∀ j ∈ b, a j^2 ≤ x j*y j + u j + w j) : ∑ j ∈ b, a j^2 ≤ 3*K := by
  have hxy : ∑ j ∈ b, x j*y j ≤ ∑ j ∈ b, (x j^2+y j^2)/2 :=
    Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (x j-y j)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib] at hxy
  norm_num at hxy
  have g := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at g
  linarith

theorem rateLower {v : ℝ} (hv : 0 < v) (h : v ≤ 1) : v ≤ 2 * rate v := by
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ 3/v by rw [le_div_iff₀ hv]; linarith)
  have hl : (1:ℝ)/2 ≤ Real.log (3/v) := by linarith [Real.log_two_gt_d9]
  have hb : (1:ℝ)/2 ≤ Real.log (3/v)^(4/5:ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow (by norm_num) hl (by norm_num : (0:ℝ) ≤ 4/5))
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) (show (4/5:ℝ) ≤ 1 by norm_num)
  have ha := Real.rpow_le_rpow_of_exponent_ge hv h (show (1/5:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at ha
  unfold rate
  linarith [mul_le_mul ha hb (by norm_num) (by positivity)]

end
end SparseProgressionsJ4
