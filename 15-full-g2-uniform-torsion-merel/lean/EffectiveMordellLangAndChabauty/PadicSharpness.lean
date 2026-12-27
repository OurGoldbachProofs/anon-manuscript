module

public import EffectiveMordellLangAndChabauty.PadicDisk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open scoped Classical

/-- The differential (t − 1) dt. -/
def dyadicForm : PowerSeries ℤ_[2] :=
  PowerSeries.mk (fun i ↦ if i = 0 then -1 else if i = 1 then 1 else 0)

/-- The differential (9 − 8t + t²) dt. -/
def triadicForm : PowerSeries ℤ_[3] :=
  PowerSeries.mk (fun i ↦ if i = 0 then 9 else if i = 1 then -8 else if i = 2 then 1 else 0)

theorem dyadicOrder : DiskOrder dyadicForm 0 := by
  simp [DiskOrder, dyadicForm]

theorem triadicOrder : DiskOrder triadicForm 1 := by
  constructor
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [triadicForm, PowerSeries.coeff_mk, ↓reduceIte]
    exact (PadicInt.norm_natCast_lt_one_iff (p := 3) (n := 9)).mpr (by decide)
  · simp only [triadicForm, PowerSeries.coeff_mk, one_ne_zero, ↓reduceIte, norm_neg]
    exact (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 8)).mpr (by decide)

theorem dyadicPrimitive {x : ℚ_[2]} (hx : ‖x‖ ≤ 1) :
    diskIntegral dyadicForm 0 x = 2 * x * (x - 1) := by
  rw [diskIntegral_series _ _ hx, tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, dyadicForm]
    ring
  · intro i hi
    have h : 2 ≤ i := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
    simp [dyadicForm, show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem triadicPrimitive {x : ℚ_[3]} (hx : ‖x‖ ≤ 1) :
    diskIntegral triadicForm 0 x = 9 * x * (x - 1) * (x - 3) := by
  rw [diskIntegral_series _ _ hx, tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, triadicForm]
    rw [show ((9 : ℤ_[3]) : ℚ_[3]) = 9 by rfl, show ((8 : ℤ_[3]) : ℚ_[3]) = 8 by rfl]
    ring
  · intro i hi
    have h : 3 ≤ i := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
    simp [triadicForm, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

def dyadicRoots : Finset ℚ_[2] := {0, 1}
def triadicRoots : Finset ℚ_[3] := {0, 1, 3}

theorem dyadicRootSet (x : ℚ_[2]) :
    x ∈ dyadicRoots ↔ ‖x‖ ≤ 1 ∧ diskIntegral dyadicForm 0 x = 0 := by
  constructor
  · intro hx
    have hn : ‖x‖ ≤ 1 := by
      simp only [dyadicRoots, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    exact ⟨hn, by rw [dyadicPrimitive hn]; simpa [dyadicRoots, sub_eq_zero] using hx⟩
  · rintro ⟨hn, hx⟩
    rw [dyadicPrimitive hn] at hx
    simpa [dyadicRoots, sub_eq_zero] using hx

theorem triadicRootSet (x : ℚ_[3]) :
    x ∈ triadicRoots ↔ ‖x‖ ≤ 1 ∧ diskIntegral triadicForm 0 x = 0 := by
  constructor
  · intro hx
    have hn : ‖x‖ ≤ 1 := by
      simp only [triadicRoots, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · simp
      · exact Padic.norm_int_le_one (p := 3) 3
    exact ⟨hn, by rw [triadicPrimitive hn]; simpa [triadicRoots, sub_eq_zero, or_assoc] using hx⟩
  · rintro ⟨hn, hx⟩
    rw [triadicPrimitive hn] at hx
    simpa [triadicRoots, sub_eq_zero, or_assoc] using hx

theorem dyadicCount : dyadicRoots.card = 2 := by
  simp [dyadicRoots]

theorem triadicCount : triadicRoots.card = 3 := by
  norm_num [triadicRoots, Finset.card_insert_of_notMem]

theorem dyadicSharp :
    dyadicRoots.card = 1 + 0 + diskDelta 2 0 ∧ 1 + 0 < dyadicRoots.card := by
  rw [dyadicCount]
  decide +kernel

theorem triadicSharp :
    triadicRoots.card = 1 + 1 + diskDelta 3 1 ∧ 1 + 1 < triadicRoots.card := by
  rw [triadicCount]
  decide +kernel

/-- One order-zero disk for genus one, and two independent order-one
disks for genus two. The budgets alone cannot remove the correction. -/
theorem smallPrimeBudgets :
    0 = 2 * 1 - 2 ∧ 1 + (2 * 1 - 2) < dyadicRoots.card ∧
    1 + 1 = 2 * 2 - 2 ∧ 2 + (2 * 2 - 2) < 2 * triadicRoots.card ∧
    2 * triadicRoots.card = 2 + 2 + 2 / (3 - 2) := by
  rw [dyadicCount, triadicCount]
  decide +kernel

#print axioms dyadicOrder
#print axioms triadicOrder
#print axioms dyadicPrimitive
#print axioms triadicPrimitive
#print axioms dyadicRootSet
#print axioms triadicRootSet
#print axioms dyadicCount
#print axioms triadicCount
#print axioms dyadicSharp
#print axioms triadicSharp
#print axioms smallPrimeBudgets

end
end EffectiveMordellLangAndChabauty
