module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Real

theorem two_boundary_cost {hK hK' base contact contact' jac derivative err disc C C' a b : ℝ}
    (small : hK ≤ disc + contact + err + C)
    (large : hK' ≤ disc + contact' + err + C')
    (unit : contact = 0)
    (covers : contact' ≤ jac)
    (vanishes : jac ≤ hK + base + a)
    (sections : derivative ≤ hK' + base + b) :
    derivative ≤ 2 * err + 2 * base + (2*disc + C + C' + a + b) := by
  linarith

lemma active_weights {I K : Type*} [Field K] (a w : I → K) (ha : ∀ i, a i ≠ 0)
    {i j : I} (h : w i ≠ w j) (y : K) :
    ∃ k, (w k - y) * a k ≠ 0 := by
  by_cases e : w i = y
  · exact ⟨j, mul_ne_zero (sub_ne_zero.mpr (by grind)) (ha j)⟩
  · exact ⟨i, mul_ne_zero (sub_ne_zero.mpr e) (ha i)⟩

lemma derivative_relation {I K : Type*} [Fintype I] [Field K] (a w : I → K)
    (hn : ∑ i, a i ≠ 0) :
    ∑ i, (w i - (∑ j, w j * a j) / (∑ j, a j)) * a i = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, div_mul_cancel₀ _ hn, sub_self]

lemma moving_unit_cost {n δ A S B m L R H T : ℝ}
    (ha : 0 ≤ A)
    (ratio : n * δ ≤ H + 2 * (R + L))
    (unit : H ≤ A * (S + T) + B)
    (support : T ≤ 2 * m * (R + L)) :
    n * δ ≤ (2 * A * m + 2) * (R + L) + A * S + B := by
  linarith only [ratio,unit,mul_le_mul_of_nonneg_left support ha]

lemma log_index {n : ℝ} (hn : 1 ≤ n) : log (n+2) ≤ 4 * √n := by
  have hp : 0 < n + 2 := by positivity
  have hl := log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hp)
  rw [log_sqrt hp.le] at hl
  have hs : √(n+2) ≤ 2 * √n := by
    nlinarith only [sqrt_nonneg n, sq_sqrt (show 0 ≤ n by linarith), sq_sqrt hp.le, hn]
  linarith only [hl,hs]

theorem index_square {n δ L C : ℝ} (hn : 1 ≤ n) (hd : 0 < δ)
    (hl : 0 ≤ L) (hc : 0 ≤ C) (h : n * δ ≤ L * log (n+2) + C) :
    n ≤ ((4 * L + C) / δ)^2 := by
  have hs : 1 ≤ √n := by simpa using Real.sqrt_le_sqrt hn
  have hp : 0 < √n := by linarith
  have bound : √n ≤ (4 * L + C) / δ := by
    apply (le_div_iff₀ hd).mpr
    apply le_of_mul_le_mul_left _ hp
    have hsq := sq_sqrt (show 0 ≤ n by linarith)
    linarith only [h, mul_le_mul_of_nonneg_left (log_index hn) hl,
      mul_le_mul_of_nonneg_left hs hc, congrArg (fun t => t * δ) hsq]
  exact (sq_sqrt (by linarith : 0 ≤ n)).symm.le.trans (pow_le_pow_left₀ hp.le bound 2)

theorem quotient_ceiling {n δ U D B C η L R : ℝ} (hn : 1 ≤ n) (hd : 0 < δ)
    (hu : 0 ≤ U) (hD : 0 ≤ D) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (budget : 4 * U * η * L ≤ δ)
    (weights : n * δ ≤ U * (R + D * log (n+2)) + B)
    (height : R ≤ 2 * (η * (L*n)) + 2 * log (n+2) + C) :
    n ≤ ((4 * (U*(2+D)) + (B+U*C)) / (δ/2))^2 := by
  apply index_square hn (by positivity) (by positivity) (by positivity)
  linarith only [weights,mul_le_mul_of_nonneg_left height hu,
    mul_le_mul_of_nonneg_right budget (by linarith : 0 ≤ n)]

#print axioms two_boundary_cost
#print axioms active_weights
#print axioms derivative_relation
#print axioms moving_unit_cost
#print axioms log_index
#print axioms index_square
#print axioms quotient_ceiling

end EffectiveRothLehmerAndPisot
