module

public import GRHCanon.PrimitiveMertens

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.RootSieve
noncomputable section
open Finset Real

variable {i : ℕ} {S T : Finset ℕ} {x z : ℝ}

/-- Piecewise linear upper bound for the square of the loss at a prime,
divided by its logarithm. The breakpoints are x and 3x/2. -/
theorem loss_piecewise (hx : 0 ≤ x) {t : ℝ} :
    min x t ^ 2 ≤ t * (2/3*x + 2/3*max (3/2*x - t) 0 - 5/3*max (x-t) 0) := by
  rcases le_total t x with h|h
  · rw [min_eq_right h, max_eq_left (by linarith : 0 ≤ 3/2*x-t),
      max_eq_left (sub_nonneg.mpr h)]
    exact le_of_eq (by ring)
  rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  rcases le_total t (3/2*x) with hk|hk
  · rw [max_eq_left (sub_nonneg.mpr hk)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hk)]
  · rw [max_eq_right (sub_nonpos.mpr hk)]
    nlinarith

theorem local_loss (hi : i.Prime) (hx : 0 ≤ x) :
    min x (log i) ^ 2 / i ≤ density i * (2/3*x) +
      2/3 * (density i * max (3/2*x-log i) 0) - 5/3 * (density i * max (x-log i) 0) := by
  have h : (1:ℝ) < i := by exact_mod_cast hi.one_lt
  have hp : (0:ℝ) < i-1 := by linarith
  refine (div_le_div_of_nonneg_left (sq_nonneg _) hp (by linarith)).trans ?_
  exact (div_le_div_of_nonneg_right (loss_piecewise hx (t := log i)) hp.le).trans_eq
    (by unfold density; ring)

theorem aggregate_loss (hs : ∀ i ∈ S, Nat.Prime i) (hx : 0 ≤ x)
    (hxz : x ≤ z) (hz : 1 ≤ z) (hc : 1000 * (S.card:ℝ) ≤ exp z) :
    (∑ i ∈ S, min x (log i) ^ 2 / i) ≤ (67/100*z+13)*x - x^2/12 := by
  let U := S ∪ primes z
  have hu : ∀ i ∈ U, Nat.Prime i := fun i hi =>
    (mem_union.mp hi).elim (hs i) fun h => (mem_primes.mp h).1
  have h := sum_le_sum (s := U) (fun i hi => local_loss (hu i hi) hx)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum] at h
  refine (sum_le_sum_of_subset_of_nonneg (show S ⊆ U from subset_union_left)
    (fun i _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg i))).trans (h.trans ?_)
  have h₁ := hinge_upper hu (by positivity : 0 ≤ 3/2*x)
  have h₂ := hinge_lower hu hx ((primes_mono hxz).trans subset_union_right)
  have h₃ : (∑ i ∈ U, density i) * (2/3*x) ≤ (z+4+z/500) * (2/3*x) :=
    mul_le_mul_of_nonneg_right (density_total hs hz hc) (by positivity)
  unfold hinge at h₁ h₂
  linarith only [h₁,h₂,h₃,hx,mul_nonneg (show 0 ≤ z by linarith) hx]

theorem cap_insertion (hi : i ∉ T) (z : ℝ) :
    cap z (insert i T) = max (cap z T - log i) 0 := by
  have he : cost (insert i T) = log i + cost T := sum_insert hi
  unfold cap
  rw [he]
  rcases le_total 0 (z-cost T) with h|h
  · rw [max_eq_left h, sub_add_eq_sub_sub_swap]
  · have ht := log_natCast_nonneg i
    rw [max_eq_right h, max_eq_right (by linarith : z-(log i+cost T) ≤ 0),
      max_eq_right (by linarith : 0-log i ≤ 0)]

theorem coordinate_cost (hs : ∀ i ∈ S, Nat.Prime i) (hi : i ∈ S) (z : ℝ) :
    (∑ T ∈ S.powerset, (if i ∈ T then log i else 0) * cap z T * variance T) ≤
    ∑ T ∈ S.powerset, density i * max (cap z T-log i) 0 * variance T := by
  let U := S.erase i
  have hu : i ∉ U := notMem_erase i S
  have he : insert i U = S := insert_erase hi
  have h₁ : (∑ T ∈ U.powerset, (if i ∈ T then log i else 0) * cap z T * variance T) = 0 := by
    refine sum_eq_zero fun T ht => ?_
    have hh : i ∉ T := fun h => hu (mem_powerset.mp ht h)
    simp [hh]
  have h₂ : U.powerset ⊆ S.powerset := powerset_mono.mpr (erase_subset i S)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₂ fun T ht _ =>
    mul_nonneg (mul_nonneg (density_nonneg (hs i hi)) (le_max_right _ _)) (var_pos hs ht).le)
  rw [← he, sum_powerset_insert hu, h₁, zero_add]
  refine sum_le_sum fun T ht => le_of_eq ?_
  have hh : i ∉ T := fun h => hu (mem_powerset.mp ht h)
  simp only [mem_insert_self,ite_eq_left,cap_insertion hh,variance,prod_insert hh,density]
  ring

theorem weighted_cost (hs : ∀ i ∈ S, Nat.Prime i) (z : ℝ) :
    z * first S z - second S z ≤ second S z / 2 + 5 * first S z := by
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
  rw [first,second,mul_sum,← sum_sub_distrib,sum_congr rfl he,sum_comm]
  refine (sum_le_sum fun i hi => coordinate_cost hs hi z).trans ?_
  rw [sum_comm, sum_div, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T ht => ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hinge_upper hs (cap_nonneg z T)) (var_pos hs ht).le).trans_eq
    (by ring)

theorem cap_le (hz : 0 ≤ z) (T : Finset ℕ) : cap z T ≤ z :=
  max_le (sub_le_self _ (sum_nonneg fun i _ => log_natCast_nonneg i)) hz

def dropCost (S : Finset ℕ) (z : ℝ) :=
  ∑ i ∈ S, (∑ T ∈ (S.erase i).powerset, diff z i T ^ 2 * variance T) * (1 / i : ℝ)

theorem aggregate_drop (hs : ∀ i ∈ S, Nat.Prime i) (hz : 1 ≤ z) (hc : 1000 * (S.card:ℝ) ≤ exp z) :
    dropCost S z ≤ (67/100*z+13)*first S z - second S z/12 := by
  have hh (i : ℕ) (hi : i ∈ S) :
      (∑ T ∈ (S.erase i).powerset, diff z i T ^ 2 * variance T) * (1 / i : ℝ) ≤
      ∑ T ∈ S.powerset, min (cap z T) (log i) ^ 2 / i * variance T := by
    have hu : (S.erase i).powerset ⊆ S.powerset := powerset_mono.mpr (erase_subset i S)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu fun T ht _ =>
      mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (var_pos hs ht).le)
    rw [sum_mul]
    refine sum_le_sum fun T ht => ?_
    obtain ⟨hd,h₁,h₂⟩ := diff_bounds (notMem_erase i S) z ht
    rw [mul_right_comm, ← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hd (le_min h₁ h₂) _) (Nat.cast_nonneg _)) (var_pos hs (hu ht)).le
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm, first, second, mul_sum, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun T ht => ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (aggregate_loss hs (cap_nonneg _ _) (cap_le (by linarith) T) hz hc)
    (var_pos hs ht).le).trans_eq (by ring)

theorem drop_margin (hs : ∀ i ∈ S, Nat.Prime i) (hz : 320 ≤ z) (hc : 1000 * (S.card:ℝ) ≤ exp z) :
    dropCost S z + 1 ≤ second S z := by
  have hf : z ≤ first S z := by
    have h := single_le_sum (fun T ht => mul_nonneg (cap_nonneg z T) (var_pos hs ht).le)
      (mem_powerset.mpr (empty_subset S))
    simpa only [first,cap,cost,sum_empty,variance,prod_empty,sub_zero,max_eq_left
      (show 0 ≤ z by linarith),mul_one] using h
  have hh := mul_le_mul_of_nonneg_right hz (by linarith : 0 ≤ first S z)
  linarith only [hh,hf,hz,weighted_cost hs z,aggregate_drop hs (by linarith) hc]

end
end GRHCanon.RootSieve
