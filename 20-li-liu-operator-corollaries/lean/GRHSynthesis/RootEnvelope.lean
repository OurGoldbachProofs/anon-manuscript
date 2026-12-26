module

/- Adapts GRHCanon.PrimitiveEnvelope and PrimitiveSieve (Apache-2.0). -/
public import GRHCanon.PrimitiveRoot

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.RootSieve
noncomputable section
open Finset Real GRHCanon.RootSieve
open scoped Classical
variable {S : Finset ℕ} {x z : ℝ}

/-- The auxiliary prime set stops 36 logarithmic units below the cap.
Above that cutoff extend the lower bound by its linear part. -/
theorem short_hinge (hs : ∀ i ∈ S, Nat.Prime i) (hx : 0 ≤ x)
    (hxz : x ≤ z) (hz : 90 ≤ z) (hu : primes (z-36) ⊆ S) :
    x^2/2 - 51/5*x ≤ hinge S x := by
  let y := z-36
  have hy : 0 ≤ y := by unfold y; linarith
  rcases le_total x y with h|h
  · exact le_trans (by linarith only [hx]) (hinge_lower hs hx ((primes_mono h).trans hu))
  have he : hinge (primes y) x = hinge (primes y) y +
      (∑ i ∈ primes y, density i) * (x-y) := by
    rw [hinge,hinge,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_primes.mp hi).2
    rw [max_eq_left (sub_nonneg.mpr (hi'.trans h)),max_eq_left (sub_nonneg.mpr hi')]
    ring
  refine le_trans ?_ (hinge_mono hs hu x)
  change _ ≤ hinge (primes y) x
  rw [he]
  have h1 : x-y ≤ 36 := by unfold y; linarith
  have h2 : x-y ≤ 2/5*x := by unfold y; linarith
  have h3 := mul_le_mul h1 h2 (sub_nonneg.mpr h) (by norm_num)
  linarith only [(hinge_bounds hy).1,
    mul_le_mul_of_nonneg_right (density_bounds hy).1 (sub_nonneg.mpr h),h3,h]

theorem aggregate_loss (hs : ∀ i ∈ S, Nat.Prime i) (hx : 0 ≤ x)
    (hxz : x ≤ z) (hz : 90 ≤ z) (hc : 1000 * (S.card:ℝ) ≤ exp (z-36)) :
    (∑ i ∈ S, min x (log i) ^ 2 / i) ≤ (167/250*z+2/3)*x - x^2/12 := by
  let U := S ∪ primes (z-36)
  have hu : ∀ i ∈ U, Nat.Prime i := fun i hi =>
    (mem_union.mp hi).elim (hs i) fun h => (mem_primes.mp h).1
  have h := sum_le_sum (s := U) (fun i hi => local_loss (hu i hi) hx)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum] at h
  refine (sum_le_sum_of_subset_of_nonneg (show S ⊆ U from subset_union_left)
    (fun i _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg i))).trans (h.trans ?_)
  have h₁ := hinge_upper hu (by positivity : 0 ≤ 3/2*x)
  have h₂ := short_hinge hu hx hxz hz subset_union_right
  have h₃ : (∑ i ∈ U, density i) * (2/3*x) ≤ (z-36+4+(z-36)/500) * (2/3*x) :=
    mul_le_mul_of_nonneg_right (density_total hs (by linarith) hc) (by positivity)
  unfold hinge at h₁ h₂
  linarith only [h₁,h₂,h₃,hx,mul_nonneg (show 0 ≤ z by linarith) hx]

theorem aggregate_drop (hs : ∀ i ∈ S, Nat.Prime i) (hz : 90 ≤ z) (hc : 1000 * (S.card:ℝ) ≤ exp (z-36)) :
    dropCost S z ≤ (167/250*z+2/3)*first S z - second S z/12 := by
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

theorem drop_margin (hs : ∀ i ∈ S, Nat.Prime i) (hz : 90 ≤ z) (hc : 1000 * (S.card:ℝ) ≤ exp (z-36)) :
    dropCost S z + 1 ≤ second S z := by
  have hf : z ≤ first S z := by
    have h := single_le_sum (fun T ht => mul_nonneg (cap_nonneg z T) (var_pos hs ht).le)
      (mem_powerset.mpr (empty_subset S))
    simpa only [first,cap,cost,sum_empty,variance,prod_empty,sub_zero,max_eq_left
      (show 0 ≤ z by linarith),mul_one] using h
  have hh := mul_le_mul_of_nonneg_right hz (by linarith : 0 ≤ first S z)
  linarith only [hh,hf,hz,weighted_cost hs z,aggregate_drop hs (by linarith) hc]


variable {p : ℕ} {A : Finset ℕ} {w : ℕ → ℝ} {M E : ℝ}
  {θ : ℕ → DirichletCharacter ℂ p}

theorem avoid (hθ : Orders θ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A S w M E)
    (hw' : ∀ n ∈ A, 0 ≤ w n) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hz : 90 ≤ z) (hc : 1000 * (S.card:ℝ) ≤ exp (z-36))
    (herr : (S.card + 1:ℝ) * exp z ^ 2 * E < M) :
    ∃ n ∈ A, ∀ a ∈ S, θ a n ≠ 1 := by
  by_contra! h
  have hs : ∀ i ∈ S, Nat.Prime i := fun i hi => (hθ i hi).1
  have h₀ : (∑ n ∈ A, w n * poly θ S (cap z) n ^ 2) ≤
      ∑ a ∈ S, ∑ n ∈ A, w n * bad θ a n * poly θ S (cap z) n ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨a,ha,he⟩ := h n hn
    have hn' (i : ℕ) (_hi : i ∈ S) :
        0 ≤ w n * bad θ i n * poly θ S (cap z) n ^ 2 := by
      have hpos : 0 ≤ bad θ i n := by unfold bad; split <;> norm_num
      exact mul_nonneg (mul_nonneg (hw' n hn) hpos) (sq_nonneg _)
    simpa only [bad,ite_eq_left he,mul_one] using single_le_sum hn' ha
  have h₁ := h₀.trans (sum_le_sum fun a ha => bad_energy hθ ha hA hw hE z)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at h₁
  have h₂ := abs_le.mp (energy hθ hA hw (cap z) (fun T _ => cap_nonneg _ _)) |>.1
  have h₃ : (∑ T ∈ S.powerset, cap z T)^2 * E ≤ exp z ^ 2 * E := by
    have hnn : 0 ≤ ∑ T ∈ S.powerset, cap z T := sum_nonneg fun T _ => cap_nonneg _ _
    have := cap_sum hs z
    gcongr
  have h₄ := mul_le_mul_of_nonneg_right (drop_margin hs hz hc) hM
  unfold second dropCost at h₄
  linarith only [h₁,h₂,h₃,h₄,herr]


end
end GRHSynthesis.RootSieve
