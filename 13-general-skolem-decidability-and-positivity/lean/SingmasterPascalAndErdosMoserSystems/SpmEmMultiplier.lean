module

public import SingmasterPascalAndErdosMoserSystems.SpmEmEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

def oddSum (t k : ℕ) : ℕ := ∑ i ∈ Finset.range t, (2 * i + 1) ^ k

theorem even_odd (t k : ℕ) :
    powers (2 * t + 1) k = 2 ^ k * powers (t + 1) k + oddSum t k := by
  induction t with
  | zero => simp [powers, oddSum]; rw [← mul_pow, mul_zero]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by omega, powers_succ, powers_succ,
      ih, powers_succ (t + 1), oddSum, oddSum, Finset.sum_range_succ (fun i => (2 * i + 1) ^ k),
      show 2 * t + 1 + 1 = 2 * (t + 1) by omega, mul_pow]
    ring

theorem double_split (t k : ℕ) :
    2 ^ k * powers (2 * t + 1) k =
      2 ^ k * powers (t + 1) k + ∑ i ∈ Finset.range t, (2 * t + 1 + (2 * i + 1)) ^ k := by
  rw [show 2 * t + 1 = t + 1 + t by omega, powers, Finset.sum_range_add, mul_add,
    Finset.mul_sum (s := Finset.range t)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_pow, show 2 * (t + 1 + i) = t + 1 + t + (2 * i + 1) by omega]

end Spm.Em
