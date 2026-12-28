import LabuteMildnessAndTameGaloisSystems.LmtShiftCount
import LabuteMildnessAndTameGaloisSystems.LmtRecurrence
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J : Type} {w : A → ℕ} {W : J → List A}

def denominator [Fintype A] [Fintype J] (w : A → ℕ) (W : J → List A) : PowerSeries ℤ :=
  1 - (∑ a, PowerSeries.X ^ w a) + ∑ i, PowerSeries.X ^ weight w (W i)

theorem anick_series [Fintype A] [Fintype J] (h : Separated W) (hw : ∀ a, 0 < w a) :
    denominator w W * series w W = 1 := by
  unfold denominator
  rw [add_mul,sub_mul,one_mul,Finset.sum_mul,Finset.sum_mul]
  apply PowerSeries.ext
  intro n
  rw [map_add,map_sub,map_sum,map_sum]
  have e := congrArg (Nat.cast : ℕ → ℤ) (boundary_count h hw n)
  simp only [Nat.cast_add,Nat.cast_sum,shift_count,unit_count] at e
  have t : PowerSeries.coeff n (series w W) = (Nat.card (Slice w W n) : ℤ) :=
    PowerSeries.coeff_mk _ _
  rw [t]
  linear_combination e

theorem unique_series [Fintype A] [Fintype J] (h : Separated W) (hw : ∀ a, 0 < w a)
    (f : PowerSeries ℤ) (e : denominator w W * f = 1) : f = series w W := by
  calc
    _ = denominator w W * series w W * f := by rw [anick_series h hw,one_mul]
    _ = _ := by rw [mul_right_comm,e,one_mul]

end LabuteMildnessAndTameGaloisSystems

end
