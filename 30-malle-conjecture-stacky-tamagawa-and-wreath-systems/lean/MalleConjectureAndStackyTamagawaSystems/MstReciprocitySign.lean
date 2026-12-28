import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

def wangSign (a : ℕ) : ℚ := if 2 ∣ a then 1 else -1

theorem wangProjector (a : ℕ) :
    (1 + wangSign a) / 2 = if 2 ∣ a then 1 else 0 := by
  unfold wangSign
  split <;> norm_num

theorem wangForbidden (a : ℕ) (h : ¬2 ∣ a) : (1 + wangSign a) / 2 = 0 := by
  rw [wangProjector, ite_eq_right h]

theorem wangWeighted {I : Type*} (s : Finset I) (a : I → ℕ) (w : I → ℚ) :
    ((∑ i ∈ s, w i) + ∑ i ∈ s, wangSign (a i) * w i) / 2 =
      ∑ i ∈ s with 2 ∣ a i, w i := by
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← one_add_mul, mul_div_right_comm, wangProjector, ite_mul,one_mul,zero_mul]

end MalleConjectureAndStackyTamagawaSystems
