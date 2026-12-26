module

/- Adapts GRHDeep.BinaryRankin, ExplicitBinary and GRHApplications.Representation
   (Apache-2.0). Charge at most four small primes and retain the overlap
   of the two intervals for each particular even integer. -/
public import GRHDeep.ExplicitBinary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Ternary
noncomputable section
open Finset GRHPillars GRHApplications.Singular GRHDeep.Binary

theorem divisor_factors (m Q : ℕ) (hm : 0 < m) :
    (∏ p ∈ (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ)), localFactor m p)^6 ≤
      ((3:ℝ)^4)^6 * m := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p:ℤ) ∣ (m:ℤ) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp h).2,h'⟩
  have hA : (∏ p ∈ P.filter (· < 9), localFactor m p) ≤ (3:ℝ)^4 := by
    refine le_trans (b := ∏ _p ∈ P.filter (· < 9), (3:ℝ)) ?_ ?_
    · refine prod_le_prod₀ (fun p _ => (factor_pos m p).le) fun p hp => ?_
      obtain ⟨hpr,hd⟩ := hP p (mem_filter.mp hp).1
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
      rw [factor_at_divisor m p hpr hd, div_mul_eq_mul_div, one_mul,
        ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      linarith only [sqrt_le_two_mul h2]
    · rw [prod_const]
      apply pow_le_pow_right₀ (by norm_num)
      have hs : P.filter (· < 9) ⊆ ({2,3,5,7} : Finset ℕ) := by
        intro p hp
        obtain ⟨hp',hp9⟩ := mem_filter.mp hp
        have hpr := (hP p hp').1
        interval_cases p <;> first | exact (by decide) | exact (by contradiction)
      exact (card_le_card hs).trans (by decide)
  have hB : (∏ p ∈ P.filter (fun p => ¬ p < 9), localFactor m p)^6 ≤ (m:ℝ) := by
    have hs : P.filter (fun p => ¬ p < 9) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hpr,hd⟩ := hP p (mem_filter.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨hpr,Int.natCast_dvd_natCast.mp hd,hm.ne'⟩
    rw [← prod_pow]
    refine le_trans (b := ∏ p ∈ P.filter (fun p => ¬ p < 9), (p:ℝ)) ?_ ?_
    · refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
      obtain ⟨hpr,hd⟩ := hP p (mem_filter.mp hp).1
      rw [factor_at_divisor m p hpr hd]
      exact large_factor p (by exact_mod_cast (le_of_not_gt (mem_filter.mp hp).2))
    · rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hm
        (dvd_trans (prod_dvd_prod_of_subset _ _ id hs) (Nat.prod_primeFactors_dvd m)))
  rw [← prod_filter_mul_prod_filter_not P (· < 9), mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (prod_nonneg (fun p _ => (factor_pos m p).le)) hA 6)
    hB (by positivity) (by positivity)

/-- No dependence on the number of distinct prime factors remains. -/
theorem rankin_error (Q m : ℕ) (hQ : 10^29 ≤ Q) (hm : 0 < m)
    (hu : m ≤ 32*Q^2) (he : Even m) :
    (1 / Real.sqrt Q) * ∏ p ∈ primesTo Q, localFactor m p ≤ 1/20 := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ))
  let A := ∏ p ∈ P, localFactor m p
  have hA : 0 ≤ A := prod_nonneg fun p _ => (factor_pos m p).le
  have hQ' : (10:ℝ)^29 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr (by linarith)
  have hu' : (m:ℝ) ≤ 32*(Q:ℝ)^2 := by exact_mod_cast hu
  have hb : 420 * A ≤ Real.sqrt Q := by
    apply (pow_le_pow_iff_left₀ (by positivity) hQ0.le (by decide : (6:ℕ) ≠ 0)).mp
    rw [mul_pow, show 6 = 2 * 3 by rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hd : A^6 ≤ ((3:ℝ)^4)^6 * m := divisor_factors m Q hm
    calc
      _ ≤ 420^6 * (((3:ℝ)^4)^6 * (32*(Q:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hu' (by positivity)))
          (by norm_num)
      _ = (420^6 * ((3:ℝ)^4)^6 * 32) * (Q:ℝ)^2 := by ring
      _ ≤ (Q:ℝ) * (Q:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hQ') (sq_nonneg _)
      _ = (Q:ℝ)^3 := by ring
  rw [← prod_filter_mul_prod_filter_not (primesTo Q) (fun p : ℕ => (p : ℤ) ∣ (m:ℤ)),
    one_div_mul_eq_div, div_le_div_iff₀ hQ0 (by norm_num)]
  have hh : (∏ p ∈ (primesTo Q).filter (fun p : ℕ => ¬ (p:ℤ) ∣ (m:ℤ)), localFactor m p) ≤ 21 :=
    coprime_factors m he.natCast Q
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hA)
    (by norm_num : (0:ℝ) ≤ 20)).trans (by linarith only [hb])

theorem singular_explicit (N : ℕ) (hN : (10^29)^2 ≤ N) (m : ℕ)
    (hl : 4*N ≤ m) (hu : m ≤ 8*N) (hm : Even m) :
    (19:ℝ)/20 ≤ (∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ GRHApplications.residues q,
      centre q a ^ 2 * phase (-(m:ℝ) * ((a:ℝ)/q))).re := by
  have hQ := Nat.le_sqrt'.mpr hN
  have hQ2 : 2 ≤ N.sqrt := le_trans (by norm_num) hQ
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hmQ : m ≤ 32 * (Nat.sqrt N)^2 := by
    have hle := Nat.lt_succ_sqrt N
    have hsq := Nat.mul_le_mul (by omega : N.sqrt.succ ≤ 2*N.sqrt)
      (by omega : N.sqrt.succ ≤ 2*N.sqrt)
    nlinarith only [hu, hle, hsq]
  unfold GRHApplications.residues
  rw [centre_sum, singular_sum_eq, Complex.ofReal_re]
  refine le_trans ?_ (singular_ge_rankin m hm.natCast hQ2)
  exact le_sub_comm.mp (by
    rw [show (1:ℝ)-19/20 = 1/20 by norm_num]
    exact rankin_error _ _ hQ (by omega) hmQ hm)

open GRHApplications
open scoped ComplexConjugate Classical

theorem pairMass_lower {N m : ℕ} (hl : 6*N-7 ≤ m) (hu : m ≤ 8*N) :
    (↑(4*N-7 : ℕ):ℝ) ≤ pairMass N m := by
  let f := fun i => ∑ j ∈ block N, if i+j = m then (1:ℝ) else 0
  have hf (i) : 0 ≤ f i := sum_nonneg fun _ _ => by split <;> norm_num
  have hs : Icc (max N (m-6*N)) (min (6*N) (m-N)) ⊆ block N := by
    intro n hn
    simp only [block, mem_Icc] at *
    omega
  calc
    _ ≤ ∑ _i ∈ Icc (max N (m-6*N)) (min (6*N) (m-N)), (1:ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      exact_mod_cast (show 4*N-7 ≤ min (6*N) (m-N)+1-max N (m-6*N) by omega)
    _ ≤ ∑ i ∈ Icc (max N (m-6*N)) (min (6*N) (m-N)), f i := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_Icc.mp hi
      have hj : m-i ∈ block N := mem_Icc.mpr (by omega)
      unfold f
      refine le_trans ?_ (single_le_sum (f := fun j => if i+j = m then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hj)
      rw [ite_eq_left (show i+(m-i)=m by omega)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)

theorem coefficient (N : ℕ) (hN : (10^29)^2 ≤ N) (m : ℕ) (hm : m ∈ exceptions (6*N-7) (8*N)) :
    15/4 * (N:ℝ) ≤ ‖coeff (discrepancy N) m‖ := by
  obtain ⟨hm', he, hn⟩ := mem_filter.mp hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
  have hb : 200 ≤ N := le_trans (by norm_num) hN
  have hs := singular_explicit N hN m (by omega) hu he
  have hz : coeff (discrepancy N) m =
      coeff (modelSquare N) m - coeff (fun x => primeSum N x ^ 2) m := by
    simp only [discrepancy, coeff, sub_mul]
    have hc := Complex.continuous_conj.comp (freq_cont m)
    exact intervalIntegral.integral_sub (((modelSquare_cont N).mul hc).intervalIntegrable _ _)
      ((((prime_cont N).pow 2).mul hc).intervalIntegrable _ _)
  rw [hz, coeff_prime_zero hn, sub_zero, coeff_modelSquare]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_ofReal_mul]
  refine le_trans ?_ (mul_le_mul (pairMass_lower hl hu) hs (by norm_num)
    ((Nat.cast_nonneg _).trans (pairMass_lower hl hu)))
  rw [Nat.cast_sub (by omega : 7 ≤ 4*N)]
  push_cast
  linarith only [show (200:ℝ) ≤ N by exact_mod_cast hb]

end
end GRHApex.Ternary
