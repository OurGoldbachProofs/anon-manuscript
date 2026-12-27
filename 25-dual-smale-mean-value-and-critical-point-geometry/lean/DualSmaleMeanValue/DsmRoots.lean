module
public import DualSmaleMeanValue.DsmInterior

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

def center (x y : ℕ) : ℂ := ⟨x / 100000000, y / 100000000⟩

def Located (d x y : ℕ) : Prop :=
  ∃ w : ℂ, ‖w-center x y‖ < 1/100000 ∧ ‖w‖ < 1 ∧ w ≠ 0 ∧ diag (d-2) w = 0

lemma center_test {d x y : ℕ} (hd : 10 ≤ d) (hu : d ≤ 12)
    (hc : normSq (center x y) ≤ (9/10)^2)
    (ha : (11/10)^2 ≤ normSq (1-center x y))
    (he : normSq (numerator d (center x y)) < (1/1000000)^2) : Located d x y := by
  rw [normSq_eq_norm_sq] at hc ha he
  exact localize hd hu _ (by nlinarith)
    (by nlinarith [norm_nonneg (1-center x y)]) (by nlinarith)

set_option maxHeartbeats 800000 in
theorem zero_ten : Located 10 12326819 88137213 := by
  apply center_test <;> norm_num [center,normSq_apply,numerator,pow_succ]

set_option maxHeartbeats 800000 in
theorem zero_eleven : Located 11 7826185 79636382 := by
  apply center_test <;> norm_num [center,normSq_apply,numerator,pow_succ]

set_option maxHeartbeats 800000 in
theorem zero_twelve : Located 12 4675374 72511052 := by
  apply center_test <;> norm_num [center,normSq_apply,numerator,pow_succ]

#print axioms center_test
#print axioms zero_ten
#print axioms zero_eleven
#print axioms zero_twelve

end DualSmaleMeanValue
