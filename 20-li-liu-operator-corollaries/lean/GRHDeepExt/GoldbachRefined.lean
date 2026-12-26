module

/- Weighted coefficients use GRHDeep.BinaryMass and GRHApplications.Representation
   (Apache-2.0), now at every frequency. -/
public import GRHDeep.BinaryGaps
public import GRHDeepExt.GoldbachAverage

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open Finset GRHPillars GRHApplications
open scoped Classical

/-- Even targets on the closed dyadic block. -/
def evenBlock (N : ℕ) : Finset ℕ := (Icc (4*N) (8*N)).filter Even

/-- Ordered prime pairs with both logarithms and both quadratic tapers. -/
def weightedPairs (N m : ℕ) : ℝ :=
  ∑ i ∈ block N, ∑ j ∈ block N, if i + j = m ∧ i.Prime ∧ j.Prime then
    GRHDeep.Weighted.weight N i * Real.log i * (GRHDeep.Weighted.weight N j * Real.log j) else 0

namespace Goldbach
open GRHDeep

theorem coefficient_error (N m : ℕ) :
    ‖coeff (Weighted.discrepancy N) m‖ =
      |weightedPairs N m - singularCut m N.sqrt * Weighted.pairMass N m| := by
  have hz : coeff (Weighted.discrepancy N) m =
      coeff (Weighted.modelSquare N) m - coeff (fun x => Weighted.primeSum N x ^ 2) m := by
    simp only [Weighted.discrepancy, coeff, sub_mul]
    have hc := Complex.continuous_conj.comp (freq_cont m)
    exact intervalIntegral.integral_sub (((Weighted.modelSquare_cont N).mul hc).intervalIntegrable _ _)
      ((((Weighted.prime_cont N).pow 2).mul hc).intervalIntegrable _ _)
  have hp : coeff (fun x => Weighted.primeSum N x ^ 2) m = (weightedPairs N m : ℂ) := by
    change coeff (fun x => poly (block N) (Weighted.tapered N primeWeight) x ^ 2) m = _
    rw [coeff_square, weightedPairs, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold Weighted.tapered primeWeight
    by_cases h : i+j = m <;> by_cases hi : i.Prime <;> by_cases hj : j.Prime <;> simp [h,hi,hj]
  rw [hz, hp, Weighted.coeff_modelSquare]
  unfold residues singularCut
  rw [Singular.centre_sum, Singular.singular_sum_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, mul_comm]

theorem pair_upper {N : ℕ} (hN : 16 ≤ N) (m : ℕ) :
    Weighted.pairMass N m ≤ 6 * N := by
  refine le_trans (b := ∑ _i ∈ block N, (1:ℝ)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hs : (block N).filter (fun j => i + j = m) ⊆ {m-i} := by
      intro j hj
      have h := (mem_filter.mp hj).2
      rw [mem_singleton]
      omega
    rw [← sum_filter]
    refine le_trans (b := ∑ _j ∈ (block N).filter (fun j => i + j = m), (1:ℝ)) ?_ ?_
    · refine sum_le_sum fun j hj => ?_
      obtain ⟨hj0,hj1⟩ := Weighted.weight_mem hN (mem_filter.mp hj).1
      exact (mul_le_of_le_one_left hj0 (Weighted.weight_mem hN hi).2).trans hj1
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (card_le_card hs).trans (card_singleton _).le
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact block_card (by omega)

theorem block_data {N m : ℕ} (hN : 16 ≤ N) (hm : m ∈ evenBlock N) :
    0 < m ∧ Even m ∧ (N:ℝ)/1000 ≤ Weighted.pairMass N m := by
  obtain ⟨h,he⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  exact ⟨by omega,he,Weighted.pairMass_lower hN hl hu⟩

end Goldbach
open Goldbach GRHDeep

/-- Bessel at all the even frequencies, including those with nonzero prime count. -/
theorem goldbach_variance_cut (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) :
    ∑ m ∈ evenBlock N,
      (weightedPairs N m - singularCut m N.sqrt * Weighted.pairMass N m)^2 ≤
      5 * 10^54 * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^3 := by
  have h := (coeff_bessel (evenBlock N) _ (Weighted.discrepancy_cont N)).trans
    (Weighted.discrepancy_mean_square hg N hN)
  simp_rw [coefficient_error, sq_abs] at h
  exact h.trans_eq (by ring)

/-- An averaged bound saves the full factor 1/Q at Q = floor(√N). -/
theorem singular_tail_mean_square (N : ℕ) (hN : 16 ≤ N) :
    ∑ m ∈ evenBlock N, (singularSeries m - singularCut m N.sqrt)^2 ≤
      16 * 10^18 * Real.sqrt N := by
  have h1 : 1 ≤ N := by omega
  have hq : 0 < N.sqrt := Nat.sqrt_pos.mpr h1
  have hs : evenBlock N ⊆ Icc 1 (8*N) := fun _ h =>
    mem_Icc.mpr ⟨(block_data hN h).1, (mem_Icc.mp (mem_filter.mp h).1).2⟩
  have hb : Real.sqrt N ≤ 2 * (N.sqrt:ℝ) := by
    rw [Real.sqrt_le_iff, mul_pow]
    exact ⟨by positivity, by norm_num; exact Arc.scale h1⟩
  calc
    _ ≤ ∑ m ∈ evenBlock N, majorant m ^ 2 / (N.sqrt:ℝ) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hp,he,_⟩ := block_data hN hm
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (singular_error hp he hq) 2).trans_eq ?_
      rw [div_pow, Real.sq_sqrt (by positivity)]
    _ ≤ 10^18 * ↑(8*N:ℕ) / (N.sqrt:ℝ) := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
          (majorant_mean_square _)) (by positivity)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg N), Real.sq_sqrt
        (Nat.cast_nonneg (α := ℝ) N)]

/-- Mean square with the full singular series. -/
theorem goldbach_variance (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) :
    ∑ m ∈ evenBlock N,
      (weightedPairs N m - singularSeries m * Weighted.pairMass N m)^2 ≤
      11 * 10^54 * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^3 := by
  let L := Real.log (3 * (N:ℝ))
  have hL : 1 ≤ L := log_scale (by omega)
  have he (m : ℕ) (hm : m ∈ evenBlock N) :
      (weightedPairs N m - singularSeries m * Weighted.pairMass N m)^2 ≤
        2 * (weightedPairs N m - singularCut m N.sqrt * Weighted.pairMass N m)^2 +
        (2 * (6 * (N:ℝ))^2) * (singularSeries m - singularCut m N.sqrt)^2 := by
    have h0 : 0 ≤ Weighted.pairMass N m := (show (0:ℝ) ≤ N/1000 by positivity).trans
      (block_data hN hm).2.2
    have hp := pow_le_pow_left₀ h0 (pair_upper hN m) 2
    linarith only [sq_nonneg ((weightedPairs N m - singularCut m N.sqrt * Weighted.pairMass N m) +
      (singularSeries m - singularCut m N.sqrt) * Weighted.pairMass N m),
      mul_le_mul_of_nonneg_right hp (sq_nonneg (singularSeries m - singularCut m N.sqrt))]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (goldbach_variance_cut hg N hN) (by norm_num))
    (mul_le_mul_of_nonneg_left (singular_tail_mean_square N hN) (by positivity))).trans ?_
  have hs : 0 ≤ Real.sqrt N * (N:ℝ)^2 := by positivity
  unfold L at hL
  linarith only [hs, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hL) hs]

end
end GRHDeepExt
