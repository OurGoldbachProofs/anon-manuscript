module

public import SingmasterPascalAndErdosMoserSystems.SpmEmExponential

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

theorem powers_shift {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ k) = powers m k + (m : ℝ) ^ k := by
  have he := Finset.sum_range_succ' (fun i : ℕ => (i : ℝ) ^ k) m
  rw [Nat.cast_zero, zero_pow hk.ne', add_zero, Finset.sum_range_succ, ← powers_cast] at he
  simpa only [Nat.cast_succ] using he.symm

theorem weighted_sum {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (∑ i ∈ Finset.range m, ((i : ℝ) * (i : ℝ) ^ k +
      ((m : ℝ) - i) * ((i : ℝ) + 1) ^ k)) =
    ((m : ℝ) + 1) * (powers m k : ℝ) + (m : ℝ) ^ k := by
  have htel := Finset.sum_range_sub (fun i : ℕ => (i : ℝ) * (i : ℝ) ^ k) m
  simp only [Nat.cast_succ, Nat.cast_zero, zero_mul, sub_zero] at htel
  calc
    _ = ∑ i ∈ Finset.range m, (((m : ℝ) + 1) * ((i : ℝ) + 1) ^ k -
        (((i : ℝ) + 1) * ((i : ℝ) + 1) ^ k - (i : ℝ) * (i : ℝ) ^ k)) := by
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, htel, ← Finset.mul_sum, powers_shift hk]
      ring

theorem exp_geometric {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (powers m k : ℝ) < Real.exp (-(k : ℝ) / m) * ((powers m k : ℝ) + (m : ℝ) ^ k) := by
  rw [← powers_shift hk, Finset.mul_sum, powers_cast]
  apply Finset.sum_lt_sum
  · intro i hi
    have hc : ((i : ℝ) + 1) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi : i + 1 ≤ m)
    simpa using step_upper (by simp : (1 : ℝ) ≤ i + 1) hc k
  refine ⟨0, Finset.mem_range.mpr hm, ?_⟩
  simp [zero_pow hk.ne', Real.exp_pos]

theorem exp_weighted {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (m : ℝ) * Real.exp (-(k : ℝ) / m) * ((powers m k : ℝ) + (m : ℝ) ^ k) ≤
      ((m : ℝ) + 1) * (powers m k : ℝ) + (m : ℝ) ^ k := by
  rw [← weighted_sum hk, ← powers_shift hk, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => weighted_step (by positivity) (by positivity) ?_ _
  exact_mod_cast (Finset.mem_range.mp hi).le

end Spm.Em
