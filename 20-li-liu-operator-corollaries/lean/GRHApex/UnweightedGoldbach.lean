module

/- The coefficient step and Rankin majorant use GRHDeepExt.GoldbachRefined
   and GoldbachAverage (Apache-2.0). -/
public import GRHApex.PrefixFarey
public import GRHDeepExt.GoldbachRefined

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open Finset GRHPillars GRHDeepExt GRHDeepExt.Goldbach
open GRHApplications (coeff poly primeWeight coeff_square coeff_bessel freq_cont residues log_scale)
open scoped Classical

/-- Each first prime p represents exactly the ordered pair (p, m-p). -/
def firstPrimes (m : ℕ) := (Icc 1 (m-1)).filter fun p => p.Prime ∧ (m-p).Prime

def r₂ (m : ℕ) : ℕ := (firstPrimes m).card

/-- No taper, no prime powers, no restriction on either prime beyond p + r = m. -/
def ψ₂ (m : ℕ) : ℝ := ∑ p ∈ firstPrimes m, Real.log p * Real.log (↑(m-p : ℕ) : ℝ)

def evenPrefix (N : ℕ) : Finset ℕ := (Icc 1 N).filter Even

namespace Full

theorem first_mem {m p : ℕ} :
    p ∈ firstPrimes m ↔ p.Prime ∧ (m-p).Prime := by
  rw [firstPrimes, mem_filter, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hp,hr⟩
  have := hp.pos
  have := hr.pos
  omega

theorem collapse {R : Type*} [AddCommMonoid R] (w : ℕ → ℕ → R)
    {N m : ℕ} (hu : m ≤ N) :
    (∑ i ∈ block N, ∑ j ∈ block N, if i+j = m then w i j else 0) =
      ∑ i ∈ Icc 1 (m-1), w i (m-i) := by
  have hs : Icc 1 (m-1) ⊆ block N := Icc_subset_Icc le_rfl (by omega)
  refine (sum_subset hs ?_).symm.trans ?_
  · intro i hi h
    apply sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    simp only [mem_Icc,block] at hi h hj
    omega
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  rw [sum_eq_single_of_mem (m-i) (show m-i ∈ block N from mem_Icc.mpr (by omega))
    (fun j _ hj => ite_eq_right (by omega)), ite_eq_left (by omega)]

theorem mass {N m : ℕ} (hp : 1 ≤ m) (hu : m ≤ N) :
    pairMass N m = (m:ℝ)-1 := by
  rw [pairMass, collapse (fun _ _ => (1:ℝ)) hu, sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub hp, Nat.cast_one]

theorem prime_coeff {N m : ℕ} (hu : m ≤ N) :
    coeff (fun x => primeSum N x ^ 2) m = (ψ₂ m : ℂ) := by
  change coeff (fun x => poly (block N) primeWeight x ^ 2) m = _
  rw [coeff_square,collapse (fun i j => primeWeight i * primeWeight j) hu,ψ₂,firstPrimes,
    sum_filter, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.Prime <;> by_cases h' : (m-p).Prime <;> simp [primeWeight,h,h']

theorem coefficient_error {N m : ℕ} (hp : 1 ≤ m) (hu : m ≤ N) :
    ‖coeff (discrepancy N) m‖ =
      |ψ₂ m - singularCut m N.sqrt * ((m:ℝ)-1)| := by
  have hz : coeff (discrepancy N) m =
      coeff (modelSquare N) m - coeff (fun x => primeSum N x ^ 2) m := by
    simp only [discrepancy, coeff, sub_mul]
    have hc := Complex.continuous_conj.comp (freq_cont m)
    exact intervalIntegral.integral_sub (((modelSquare_cont N).mul hc).intervalIntegrable _ _)
      ((((prime_cont N).pow 2).mul hc).intervalIntegrable _ _)
  rw [hz, prime_coeff hu, coeff_modelSquare, mass hp hu]
  unfold residues singularCut
  rw [GRHApplications.Singular.centre_sum, GRHApplications.Singular.singular_sum_eq,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, mul_comm]

/-- Account for both the missing endpoint and the omitted moduli. -/
theorem endpoint_tail {N m : ℕ} (hN : 16 ≤ N) (hm : m ∈ evenPrefix N) :
    (singularSeries m * m - singularCut m N.sqrt * ((m:ℝ)-1))^2 ≤
      4 * (N:ℝ)^2 / N.sqrt * majorant m ^ 2 := by
  obtain ⟨hp,he⟩ := mem_filter.mp hm
  obtain ⟨h1,hu⟩ := mem_Icc.mp hp
  have hq : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt N.sqrt := by positivity
  have hb : |singularCut m N.sqrt| ≤ majorant m :=
    (abs_sum_le_sum_abs _ _).trans (abs_cut h1 he _)
  have hs : Real.sqrt N.sqrt ≤ N := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (Nat.sqrt_le_self N).trans (Nat.le_self_pow (by decide) N)
  have hd : 1 ≤ (N:ℝ) / Real.sqrt N.sqrt := (one_le_div hsq).mpr hs
  rw [← sq_abs, show singularSeries m * m - singularCut m N.sqrt * ((m:ℝ)-1) =
    (singularSeries m - singularCut m N.sqrt) * m + singularCut m N.sqrt by ring]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2).trans ?_
  rw [abs_mul, Nat.abs_cast]
  refine (pow_le_pow_left₀ (by positivity) (add_le_add
    (mul_le_mul (singular_error h1 he hq) (Nat.cast_le.mpr hu) (by positivity)
      (div_nonneg (majorant_nonneg m) hsq.le))
    (hb.trans (le_mul_of_one_le_left (majorant_nonneg m) hd))) 2).trans_eq ?_
  rw [show majorant m / Real.sqrt N.sqrt * N + N / Real.sqrt N.sqrt * majorant m =
    2 * N * majorant m / Real.sqrt N.sqrt by ring, div_pow, Real.sq_sqrt (by positivity)]
  ring

end Full

/-- Transfer an integral estimate to the full singular series, absorbing
the endpoint correction and the tail in a single mean square. -/
theorem Full.lift_variance {C : ℝ} {k N : ℕ} (hN : 16 ≤ N) (hC : 10^44 ≤ C)
    (D : ℝ → ℂ) (hd : Continuous D)
    (he : ∀ {m : ℕ}, 1 ≤ m → m ≤ N → ‖coeff D m‖ =
      |ψ₂ m - singularCut m N.sqrt * ((m:ℝ)-1)|)
    (hi : (∫ x in (0:ℝ)..1, ‖D x‖^2) ≤
      C * Real.sqrt N * Real.log (3 * (N:ℝ))^k * ((N:ℝ) / 2)^2) :
    ∑ m ∈ evenPrefix N, (ψ₂ m - singularSeries m * m)^2 ≤
      C * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^k := by
  have hs := (coeff_bessel (evenPrefix N) _ hd).trans hi
  have h1 : 1 ≤ N := by omega
  have hq : 0 < N.sqrt := Nat.sqrt_pos.mpr h1
  have hL := log_scale h1
  have hl (m : ℕ) (hm : m ∈ evenPrefix N) :
      (ψ₂ m - singularSeries m * m)^2 ≤
      2 * ‖coeff (D) m‖^2 +
      (8 * (N:ℝ)^2 / N.sqrt) * majorant m ^ 2 := by
    obtain ⟨hp,hu⟩ := mem_Icc.mp (mem_filter.mp hm).1
    rw [he hp hu, sq_abs]
    have hend := Full.endpoint_tail hN hm
    simp only [div_eq_mul_inv] at hend ⊢
    linarith only [hend, sq_nonneg
      (ψ₂ m + singularSeries m * m - 2 * singularCut m N.sqrt * ((m:ℝ)-1))]
  have hb : ∑ m ∈ evenPrefix N, majorant m ^ 2 ≤ 10^18 * (N:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (majorant_mean_square N)
  have ht : Real.sqrt N ≤ 2 * (N.sqrt:ℝ) := by
    rw [Real.sqrt_le_iff, mul_pow]
    exact ⟨by positivity, by norm_num; exact GRHApplications.Arc.scale h1⟩
  have hx : (N:ℝ) / N.sqrt ≤ 2 * Real.sqrt N := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg N),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  refine (sum_le_sum hl).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans ?_
  have hz : 0 ≤ Real.sqrt N * (N:ℝ)^2 := by positivity
  rw [show 8 * (N:ℝ)^2 / N.sqrt * (10^18 * N) =
    8 * 10^18 * (N / (N.sqrt:ℝ)) * (N:ℝ)^2 by ring]
  linarith only [hz, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := k) hL) hz,
    mul_le_mul_of_nonneg_right hx (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right hC (show 0 ≤ Real.sqrt N * (N:ℝ)^2 * Real.log (3*(N:ℝ))^k by positivity)]

/-- Prefix mean square for the untapered, log-weighted ordered prime count. -/
theorem goldbach_prefix_variance (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) :
    ∑ m ∈ evenPrefix N, (ψ₂ m - singularSeries m * m)^2 ≤
      10^44 * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^5 :=
  Full.lift_variance hN le_rfl _ (Full.discrepancy_cont N)
    Full.coefficient_error (Full.discrepancy_mean_square hg N hN)

/-- The requested closed dyadic block, with the same full singular series. -/
theorem goldbach_variance (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) :
    ∑ m ∈ evenBlock N, (ψ₂ m - singularSeries m * m)^2 ≤
      10^48 * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^5 := by
  have hs : evenBlock N ⊆ evenPrefix (8*N) :=
    filter_subset_filter _ (Icc_subset_Icc (by omega) le_rfl)
  refine ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    (goldbach_prefix_variance hg _ (by omega))).trans ?_
  push_cast
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hr : Real.sqrt (8 * N) ≤ 3 * Real.sqrt N := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith⟩
  have hL := log_scale (show 1 ≤ N by omega)
  have hu : Real.log (3*(8*(N:ℝ))) ≤ 2*Real.log (3 * (N:ℝ)) := by
    rw [show (2:ℝ) = ↑(2:ℕ) by norm_num, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by nlinarith only [hn])
  have h0 : 0 ≤ Real.log (3*(8*(N:ℝ))) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 10^44 * (3 * Real.sqrt N) * (8 * (N:ℝ))^2 * (2 * Real.log (3 * (N:ℝ)))^5 := by gcongr
    _ = 6144 * 10^44 * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^5 := by ring
    _ ≤ _ := by gcongr; norm_num

end
end GRHApex
