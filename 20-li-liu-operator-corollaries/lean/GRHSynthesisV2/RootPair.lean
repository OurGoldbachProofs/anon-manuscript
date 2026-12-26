module

/- The weight and energy notation is from GRHCanon.PrimitiveWeights and
   GRHCanon.PrimitiveSieve (Apache-2.0). -/
public import GRHCanon.PrimitiveSieve

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.RootSieve
noncomputable section
open Real Finset GRHCanon.RootSieve
open scoped Classical

variable {S : Finset ℕ} {z : ℝ}

theorem first_lower (hs : ∀ i ∈ S, Nat.Prime i) (hz : 0 ≤ z) :
    z ≤ first S z := by
  have h := single_le_sum (fun T ht => mul_nonneg (cap_nonneg z T) (var_pos hs ht).le)
      (mem_powerset.mpr (empty_subset S))
  simpa only [first,cap,cost,sum_empty,variance,prod_empty,sub_zero,max_eq_left hz,mul_one] using h

/-- The coordinate removed from the polynomial has two contributions.
Pair them before doing any estimation. -/
theorem pair (hs : ∀ i ∈ S, Nat.Prime i) {i : ℕ} (hi : i ∈ S) (z : ℝ) :
    (∑ T ∈ S.powerset, (if i ∈ T then log i else 0) * cap z T * variance T) +
      (∑ T ∈ (S.erase i).powerset, diff z i T ^ 2 * variance T) * (1 / i : ℝ) ≤
      log i / i * first S z := by
  let U := S.erase i
  have hu : i ∉ U := notMem_erase i S
  have he : insert i U = S := insert_erase hi
  have hp : (1:ℝ) < i := by exact_mod_cast (hs i hi).one_lt
  have hp0 : (0:ℝ) < i := by linarith
  have hp1 : 0 < (i:ℝ)-1 := by linarith
  have h₁ : (∑ T ∈ U.powerset, (if i ∈ T then log i else 0) * cap z T * variance T) = 0 := by
    refine sum_eq_zero fun T ht => ?_
    have hh : i ∉ T := fun h => hu (mem_powerset.mp ht h)
    simp [hh]
  change _ + (∑ T ∈ U.powerset, _) * _ ≤ _
  rw [first, ← he, sum_powerset_insert hu, sum_powerset_insert hu, h₁, zero_add,
    sum_mul, mul_add, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun T ht => ?_
  have h : i ∉ T := fun h => hu (mem_powerset.mp ht h)
  obtain ⟨hd,_,hl⟩ := diff_bounds hu z ht
  have hv := (var_pos hs (powerset_mono.mpr (erase_subset i S) ht)).le
  have hx := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hl)) hv
  simp only [mem_insert_self,ite_eq_left,variance,prod_insert h]
  unfold diff variance at hx
  unfold diff
  field_simp
  linarith only [mul_nonneg hx hp1.le]

/-- The mean of log i with denominator i absorbs both losses exactly. -/
theorem paired_drop (hs : ∀ i ∈ S, Nat.Prime i) (z : ℝ) :
    (z - meanCost S) * first S z + dropCost S z ≤ second S z := by
  have he (T : Finset ℕ) (ht : T ∈ S.powerset) :
      z * (cap z T * variance T) - cap z T ^ 2 * variance T =
      ∑ i ∈ S, (if i ∈ T then log i else 0) * cap z T * variance T := by
    rw [← sum_mul, ← sum_mul, ← sum_filter,
      show S.filter (· ∈ T) = T by
        ext i
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_powerset.mp ht h,h⟩⟩]
    change _ = cost T * _ * _
    unfold cap
    rcases le_total 0 (z-cost T) with h|h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  have h := sum_le_sum fun i hi => pair hs hi z
  rw [sum_add_distrib, sum_comm, ← sum_congr (s₁ := S.powerset) rfl he, sum_sub_distrib,
    ← mul_sum, ← sum_mul] at h
  unfold meanCost first dropCost second
  unfold first at h
  linarith only [h]

end
end GRHSynthesisV2.RootSieve
