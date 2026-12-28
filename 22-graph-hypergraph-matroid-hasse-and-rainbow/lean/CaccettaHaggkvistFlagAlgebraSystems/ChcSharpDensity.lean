import CaccettaHaggkvistFlagAlgebraSystems.ChcSharpAllOrders
import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Uniform finite rounding error and the limiting obstruction.
The density is the degree divided by the total number of vertices. -/

namespace Sharp

variable {n r : ℕ}

noncomputable def density (r n : ℕ) : ℝ := (target n r : ℝ) / n

theorem density_lt (hn : 0 < n) (hr : 0 < r) : density r n < 1 / (r : ℝ) := by
  rw [density, div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hr),
    one_mul, mul_comm]
  exact_mod_cast target_lower hn r

theorem density_error (hn : 0 < n) (hr : 0 < r) :
    1 / (r : ℝ) - density r n ≤ 1 / (n : ℝ) := by
  rw [sub_le_iff_le_add, density, ← add_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hn),
    one_mul, add_comm, mul_comm _ (r : ℝ)]
  exact_mod_cast target_upper n hr

theorem density_close {ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (hn : 1 / ε < (n : ℝ)) : 1 / (r : ℝ) - density r n < ε := by
  have hp := lt_trans (one_div_pos.mpr he) hn
  apply lt_of_le_of_lt (density_error (Nat.cast_pos.mp hp) hr)
  rw [div_lt_iff₀ hp, mul_comm]
  exact (div_lt_iff₀ he).mp hn

theorem density_limit (hr : 0 < r) :
    Filter.Tendsto (density r) Filter.atTop (nhds (1 / (r : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hp := Nat.cast_pos.mp (lt_trans (one_div_pos.mpr he) hn')
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (density_lt hp hr)), neg_sub]
  exact density_close hr he hn'

/-- Every smaller real coefficient fails on all sufficiently large orders. -/
theorem every_smaller_coefficient_fails (hr : 2 ≤ r) {c : ℝ} (hc : c < 1 / (r : ℝ)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ A : Fin n → Fin n → Prop,
      Oriented A ∧ VertexTransitive A ∧ ¬ Short A r ∧
      ∀ x, c * n < ((out A x).card : ℝ) := by
  have he := sub_pos.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 / (r : ℝ) - c))
  refine ⟨N, fun n hn => ?_⟩
  have h := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hp := lt_trans (one_div_pos.mpr he) h
  have hp' := Nat.cast_pos.mp hp
  have hd := density_close (show 0 < r by omega) he h
  refine ⟨exampleGraph n r, example_oriented hp' hr, circ_transitive _ _,
    example_no_short hp' r, fun x => ?_⟩
  rw [example_regular hp' r x, ← lt_div_iff₀ hp]
  change c < density r n
  exact (sub_lt_sub_iff_left _).mp hd

end Sharp

end Chc
