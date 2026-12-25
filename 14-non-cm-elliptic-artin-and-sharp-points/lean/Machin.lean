import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Machin
open Real Finset Filter Topology
noncomputable def term (x : ℝ) (n : ℕ) : ℝ := x ^ (2*n+1) / ↑(2*n+1)

theorem series (x : ℝ) (h : 0 ≤ x) (u : x < 1) :
    Tendsto (fun n ↦ ∑ i ∈ range n, (-1 : ℝ)^i * term x i) atTop (𝓝 (arctan x)) ∧
      Antitone (term x) := by
  constructor
  · have hsum := Real.hasSum_arctan (x := x) (by rwa [Real.norm_of_nonneg h])
    simpa only [term, ← mul_div_assoc] using hsum.tendsto_sum_nat
  · intro i j hij
    unfold term
    apply div_le_div₀
    · positivity
    · exact pow_le_pow_of_le_one h u.le (by omega)
    · positivity
    · exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)

theorem pi_bounds : (314159265358 : ℝ) / 100000000000 < π ∧
    π < (314159265360 : ℝ) / 100000000000 := by
  obtain ⟨p,a⟩ := series 5⁻¹ (by norm_num) (by norm_num)
  obtain ⟨q,b⟩ := series 239⁻¹ (by norm_num) (by norm_num)
  have l := a.alternating_series_le_tendsto p 5
  have u := a.tendsto_le_alternating_series p 5
  have m := b.alternating_series_le_tendsto q 2
  have n := b.tendsto_le_alternating_series q 2
  norm_num [term, sum_range_succ] at l u m n
  constructor <;> linarith only [l,u,m,n,Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

end Machin

#print axioms Machin.series
#print axioms Machin.pi_bounds
