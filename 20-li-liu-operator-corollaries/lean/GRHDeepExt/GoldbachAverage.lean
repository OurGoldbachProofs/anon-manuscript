module

public import GRHDeepExt.GoldbachSingular

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt.Goldbach
noncomputable section
open Finset GRHApplications.Singular

private theorem multiples (M d : ℕ) (hd : 0 < d) :
    (((Icc 1 M).filter (fun m => d ∣ m)).card : ℝ) ≤ M / (d:ℝ) := by
  have hs : (Icc 1 M).filter (fun m => d ∣ m) ⊆ (Icc 1 (M / d)).image (d * ·) := by
    intro m hm
    obtain ⟨h,hdiv⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    refine mem_image.mpr ⟨m / d, mem_Icc.mpr ⟨?_,Nat.div_le_div_right h2⟩, Nat.mul_div_cancel' hdiv⟩
    exact Nat.div_pos (Nat.le_of_dvd h1 hdiv) hd
  have hc := (card_le_card hs).trans card_image_le
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)

private theorem subset_product {M : ℕ} {T : Finset ℕ} (hT : T ⊆ primesTo M) :
    ∑ m ∈ Icc 1 M, (if (∏ p ∈ T, p) ∣ m then ∏ p ∈ T, 8 / Real.sqrt p else 0) ≤
      M * ∏ p ∈ T, ((8 / Real.sqrt p) / (p:ℝ)) := by
  have hd : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (mem_filter.mp (hT hp)).2.pos
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  conv_rhs => rw [prod_div_distrib, ← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_right (multiples M _ hd)
    (show 0 ≤ ∏ p ∈ T, 8 / Real.sqrt p from prod_nonneg fun _ _ => by positivity)).trans_eq (by ring)

private theorem expand {m M : ℕ} (hm : 0 < m) (hu : m ≤ M) :
    majorant m ^ 2 ≤ (21:ℝ)^2 *
      ∑ T ∈ (primesTo M).powerset, if (∏ p ∈ T, p) ∣ m then ∏ p ∈ T, 8 / Real.sqrt p else 0 := by
  have hs : m.primeFactors ⊆ primesTo M := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hm
      (Nat.dvd_of_mem_primeFactors hp)).trans hu)), Nat.prime_of_mem_primeFactors hp⟩
  rw [majorant, mul_pow, ← prod_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (1 + 8 / Real.sqrt p) := by
      refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => ?_
      have h1 := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ p by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have h0 : 0 < Real.sqrt p := by linarith
      field_simp
      linarith
    _ = ∑ T ∈ m.primeFactors.powerset, if (∏ p ∈ T, p) ∣ m then
        ∏ p ∈ T, 8 / Real.sqrt p else 0 := by
      rw [prod_one_add]
      refine sum_congr rfl fun T hT => ?_
      have hd : (∏ p ∈ T, p) ∣ m := dvd_trans
        (prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hT)) (Nat.prod_primeFactors_dvd m)
      rw [ite_eq_left hd]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs) (fun T _ _ => by
      split
      · exact prod_nonneg fun _ _ => by positivity
      exact le_rfl)

private theorem good_product (M : ℕ) :
    ∏ p ∈ primesTo M, (1 + (8 / Real.sqrt p) / (p:ℝ)) ≤ (21:ℝ)^11 := by
  let F (p : ℕ) := (8 / Real.sqrt p) / (p:ℝ)
  have hF (p : ℕ) : 0 ≤ F p := by unfold F; positivity
  refine (Real.prod_one_add_le_exp_sum _ hF).trans ?_
  let T := (primesTo M).erase 2
  have hT (p : ℕ) (hp : p ∈ T) : 3 ≤ p := by
    obtain ⟨hne,h⟩ := mem_erase.mp hp
    have := (mem_filter.mp h).2.two_le
    omega
  have h2 : F 2 ≤ 8 := by
    have hs := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ 2 by norm_num)
    unfold F
    push_cast
    field_simp
    linarith
  have hsum : ∑ p ∈ T, F p ≤ 8 * 3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sqrt_div_le T hT) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast hT p hp
    have hp0 : (0:ℝ) < p := by linarith
    have h1 : 0 < (p:ℝ)-1 := by linarith
    unfold F
    field_simp
    rw [Real.sq_sqrt hp0.le]
    linarith
  have hsmall : ∑ p ∈ primesTo M, F p ≤ 3*11 := by
    by_cases h : 2 ∈ primesTo M
    · rw [← add_sum_erase _ _ h]
      linarith only [h2, hsum]
    · unfold T at hsum
      rw [erase_eq_of_notMem h] at hsum
      linarith
  refine (Real.exp_le_exp.mpr hsmall).trans ?_
  rw [mul_comm, show (11:ℝ) = ↑(11:ℕ) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_three_lt.le _

/-- Averaging the squared Rankin majorant costs only an absolute constant. -/
theorem majorant_mean_square (M : ℕ) :
    ∑ m ∈ Icc 1 M, majorant m ^ 2 ≤ 10^18 * (M:ℝ) := by
  refine le_trans (sum_le_sum fun m hm => expand (mem_Icc.mp hm).1 (mem_Icc.mp hm).2) ?_
  rw [← mul_sum, sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun T hT => subset_product (mem_powerset.mp hT)) (sq_nonneg _)) ?_
  rw [← mul_sum, ← prod_one_add]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (good_product M) (Nat.cast_nonneg _)) (sq_nonneg _)) ?_
  linarith only [Nat.cast_nonneg (α := ℝ) M]

end
end GRHDeepExt.Goldbach
