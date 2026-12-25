import CondensedDeep.IdentityElimination

noncomputable section
namespace CondensedDeep.Grass
open CondensedDeep.Newton Finset

lemma flag_positive {q : ℝ} {k l d : ℕ} (hq : 2 ≤ q) (hkl : k ≤ l) (hld : l ≤ d) :
    0 < flag q d k l := by
  rw [flag_formula hq]
  apply prod_pos
  intro i hi
  have hi' := (mem_range.mp hi).trans_le hkl
  have hq' : 1 < q := by linarith
  exact div_pos (sub_pos.mpr (pow_lt_pow_right₀ hq' hi'))
    (sub_pos.mpr (pow_lt_pow_right₀ hq' (hi'.trans_le hld)))

theorem flag_ratio_bound {q : ℝ} {r k l z : ℕ} (hq : 2 ≤ q)
    (h₁ : z ≤ k) (h₂ : k ≤ l) (h₃ : l ≤ r) :
    |flag q (2*r) (k+(k-z)) l / flag q (2*r) k l| ≤ node q k z ^ k := by
  have hq' : 1 < q := by linarith
  have hp : 0 < q := by linarith
  by_cases h : l < k+(k-z)
  · rw [flag, base_zero q _ h, zero_div, zero_div, abs_zero]
    exact (pow_pos (node_pos hq _ _) _).le
  have hk := flag_positive hq h₂ (show l ≤ 2*r by omega)
  have hs := flag_positive hq (le_of_not_gt h) (show l ≤ 2*r by omega)
  rw [abs_of_pos (div_pos hs hk),flag_formula hq,prod_range_add,← flag_formula hq,
    mul_div_cancel_left₀ _ hk.ne']
  have he : node q k z ^ k = (1 / q^k)^(k-z) := by
    unfold node
    conv_lhs => arg 1; rhs; rw [show k = z+(k-z) by omega, pow_add]
    rw [div_mul_eq_div_div, div_self (by positivity), div_pow, one_pow, div_pow,
      one_pow, ← pow_mul, ← pow_mul, mul_comm (k-z)]
  rw [he]
  refine le_trans (b := ∏ _i ∈ range (k-z), (1 / q^k)) ?_ (by rw [prod_const,card_range])
  refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
  · have hi' : k+i < l := by have := mem_range.mp hi; omega
    exact (div_pos (sub_pos.mpr (pow_lt_pow_right₀ hq' hi'))
      (sub_pos.mpr (pow_lt_pow_right₀ hq' (show k+i < 2*r by omega)))).le
  · have hi' : k+i < 2*r := by have := mem_range.mp hi; omega
    rw [div_le_div_iff₀ (sub_pos.mpr (pow_lt_pow_right₀ hq' hi')) (by positivity),
      one_mul, sub_mul, ← pow_add, ← pow_add]
    exact sub_le_sub (pow_le_pow_right₀ hq'.le (by omega)) (pow_le_pow_right₀ hq'.le (by omega))

end CondensedDeep.Grass
