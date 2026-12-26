module

/- Adapted from GRHCanon.TernaryRankin (Apache-2.0).
   Adapts GRHApex.TernaryRankin and GRHDeep.BinaryRankin
   (Apache-2.0). Isolate four small primes before taking the eighth power. -/
public import GRHCanon.TernaryRankin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Ternary
noncomputable section
open Finset GRHPillars GRHApplications.Singular GRHDeep.Binary

open GRHCanon.Ternary (eighth_power)
set_option maxHeartbeats 1200000

/- Euler and tail arguments adapted from GRHApplications.SingularRankin
   (Apache-2.0, @JasperHuwww). Remove sixteen composites before telescoping. -/
lemma euler_lower (m : ℤ) (hm : Even m) {Q : ℕ} (hQ : 2 ≤ Q) :
    32/25 ≤ ∏ p ∈ primesTo Q, (1 + gS m p) := by
  have h2m : (2 : ℤ) ∣ m := even_iff_two_dvd.mp hm
  rw [← mul_prod_erase _ _ (two_mem_primesTo hQ), gS_prime m Nat.prime_two]
  have hg2 : (1 : ℝ) + (if ((2 : ℕ) : ℤ) ∣ m then ((2 : ℕ) : ℝ) - 1 else -1) /
      (((2 : ℕ) : ℝ) - 1) ^ 2 = 2 := by
    rw [ite_eq_left (by exact_mod_cast h2m)]; norm_num
  rw [hg2]
  have hT : ∀ p ∈ (primesTo Q).erase 2, 3 ≤ p := by
    intro p hp
    obtain ⟨hne, hpP⟩ := mem_erase.mp hp
    have := (mem_filter.mp hpP).2.two_le
    omega
  have hlow : ∀ p ∈ (primesTo Q).erase 2,
      1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 + gS m p := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
    have hpr := (mem_filter.mp (mem_erase.mp hp).2).2
    rw [gS_prime m hpr]
    have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    split_ifs
    · have : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := div_nonneg (by linarith) hpos.le
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · rw [neg_div]; linarith
  have h0 : ∀ p ∈ (primesTo Q).erase 2, 0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hprod := prod_le_prod₀ h0 hlow
  let C : Finset ℕ := {4,6,8,9,10,12,14,15,16,18,20,21,22,24,25,26}
  have hc : ∀ p ∈ C, 3 ≤ p ∧ ¬p.Prime := by unfold C; decide
  have hd : Disjoint C ((primesTo Q).erase 2) :=
    disjoint_left.mpr fun p hp hp' => (hc p hp).2 (mem_filter.mp (mem_erase.mp hp').2).2
  have hhalf := half_le_prod (C ∪ (primesTo Q).erase 2) (fun p hp =>
    (mem_union.mp hp).elim (fun h => (hc p h).1) (hT p))
  rw [prod_union hd] at hhalf
  have hu : (∏ p ∈ C, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤ 25/32 := by
    norm_num [C, prod_insert]
  linarith only [hprod,hhalf,mul_le_mul_of_nonneg_right hu (prod_nonneg h0)]

lemma singular_ge_rankin (m : ℤ) (hm : Even m) {Q : ℕ} (hQ : 2 ≤ Q) :
    32/25 - (1 / Real.sqrt Q) * ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) ≤
      ∑ q ∈ Icc 1 Q, gS m q := by
  rw [trunc_eq]
  set D := (∏ p ∈ primesTo Q, p).divisors with hD
  have hQ0 : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Q by omega))
  have hfull : ∑ d ∈ D, gS m d = ∏ p ∈ primesTo Q, (1 + gS m p) :=
    euler_sum Q (gS m) (isMultiplicative_gS m)
  have hfullA : ∑ d ∈ D, gSq m d = ∏ p ∈ primesTo Q, (1 + |gS m p| * Real.sqrt p) :=
    euler_sum Q (gSq m) (isMultiplicative_gSq m)
  have hsplit := sum_filter_add_sum_filter_not D (· ≤ Q) (fun d => gS m d)
  have htail : |∑ d ∈ D.filter (fun d => ¬ d ≤ Q), gS m d| ≤
      (1 / Real.sqrt Q) * ∑ d ∈ D, gSq m d := by
    calc _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), |gS m d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), (1 / Real.sqrt Q) * gSq m d := by
          refine sum_le_sum fun d hd => ?_
          have hdQ : Q < d := by have := (mem_filter.mp hd).2; omega
          have hsq : Real.sqrt Q ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hdQ.le)
          show |gS m d| ≤ 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d)
          rw [show 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d) =
            |gS m d| * (Real.sqrt d / Real.sqrt Q) by ring]
          have : 1 ≤ Real.sqrt d / Real.sqrt Q := by rw [le_div_iff₀ hQ0]; linarith
          nlinarith [abs_nonneg (gS m d)]
      _ ≤ ∑ d ∈ D, (1 / Real.sqrt Q) * gSq m d := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => ?_
          show 0 ≤ 1 / Real.sqrt Q * (|gS m d| * Real.sqrt d)
          positivity
      _ = (1 / Real.sqrt Q) * ∑ d ∈ D, gSq m d := by rw [mul_sum]
  have hE := euler_lower m hm hQ
  rw [hfullA] at htail
  have := le_abs_self (∑ d ∈ D.filter (fun d => ¬ d ≤ Q), gS m d)
  linarith

theorem divisor_factors (m Q : ℕ) (hm : 0 < m) :
    (∏ p ∈ (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ)), localFactor m p)^8 ≤
      (13:ℝ)^8 * m := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p:ℤ) ∣ (m:ℤ) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp h).2,h'⟩
  have hA : (∏ p ∈ P.filter (· < 11), localFactor m p) ≤ 13 := by
    let F := fun p : ℕ => if p = 2 then (5:ℝ)/2 else if p = 3 then 2 else 8/5
    have hs : P.filter (· < 11) ⊆ ({2,3,5,7} : Finset ℕ) := by
      intro p hp
      obtain ⟨hp',hp11⟩ := mem_filter.mp hp
      have hpr := (hP p hp').1
      interval_cases p <;> first | exact (by decide) | exact (by contradiction)
    calc
      _ ≤ ∏ p ∈ P.filter (· < 11), F p := by
        refine prod_le_prod₀ (fun p _ => (factor_pos m p).le) fun p hp => ?_
        obtain ⟨hpr,hd⟩ := hP p (mem_filter.mp hp).1
        have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
        rw [factor_at_divisor m p hpr hd, div_mul_eq_mul_div, one_mul,
          ← le_sub_iff_add_le', div_le_iff₀ (by linarith),Real.sqrt_le_iff]
        have hh := hs hp
        simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl|rfl|rfl <;> norm_num [F]
      _ ≤ ∏ p ∈ ({2,3,5,7} : Finset ℕ), F p :=
        prod_le_prod_of_subset_of_one_le₀ hs (fun p _ => by unfold F; split_ifs <;> norm_num) (fun p _ _ => by unfold F; split_ifs <;> norm_num)
      _ ≤ _ := by norm_num [F,prod_insert]
  have hB : (∏ p ∈ P.filter (fun p => ¬ p < 11), localFactor m p)^8 ≤ (m:ℝ) := by
    have hs : P.filter (fun p => ¬ p < 11) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hpr,hd⟩ := hP p (mem_filter.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨hpr,Int.natCast_dvd_natCast.mp hd,hm.ne'⟩
    rw [← prod_pow]
    refine le_trans (b := ∏ p ∈ P.filter (fun p => ¬ p < 11), (p:ℝ)) ?_ ?_
    · refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
      obtain ⟨hpr,hd⟩ := hP p (mem_filter.mp hp).1
      rw [factor_at_divisor m p hpr hd]
      exact eighth_power p (by exact_mod_cast (le_of_not_gt (mem_filter.mp hp).2))
    · rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hm
        (dvd_trans (prod_dvd_prod_of_subset _ _ id hs) (Nat.prod_primeFactors_dvd m)))
  rw [← prod_filter_mul_prod_filter_not P (· < 11), mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (prod_nonneg (fun p _ => (factor_pos m p).le)) hA 8)
    hB (by positivity) (by positivity)

/-- No dependence on the number of distinct prime factors remains. -/
theorem rankin_error (Q m : ℕ) (hQ : 10^16 ≤ Q) (hm : 0 < m)
    (hu : m ≤ 32*Q^2) (he : Even m) :
    (1 / Real.sqrt Q) * ∏ p ∈ primesTo Q, localFactor m p ≤ 1/20 := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ))
  let A := ∏ p ∈ P, localFactor m p
  have hA : 0 ≤ A := prod_nonneg fun p _ => (factor_pos m p).le
  have hQ' : (10:ℝ)^16 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr (by linarith)
  have hu' : (m:ℝ) ≤ 32*(Q:ℝ)^2 := by exact_mod_cast hu
  have hb : 420 * A ≤ Real.sqrt Q := by
    apply (pow_le_pow_iff_left₀ (by positivity) hQ0.le (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, show 8 = 2 * 4 by rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hd : A^8 ≤ (13:ℝ)^8 * m := divisor_factors m Q hm
    calc
      _ ≤ 420^8 * ((13:ℝ)^8 * (32*(Q:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hu' (by positivity)))
          (by norm_num)
      _ = (420^8 * (13:ℝ)^8 * 32) * (Q:ℝ)^2 := by ring
      _ ≤ (Q:ℝ)^2 * (Q:ℝ)^2 := by
        have ha := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 10^16) hQ' 2
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) ha) (sq_nonneg _)
      _ = (Q:ℝ)^4 := by ring
  rw [← prod_filter_mul_prod_filter_not (primesTo Q) (fun p : ℕ => (p : ℤ) ∣ (m:ℤ)),
    one_div_mul_eq_div, div_le_div_iff₀ hQ0 (by norm_num)]
  have hh : (∏ p ∈ (primesTo Q).filter (fun p : ℕ => ¬ (p:ℤ) ∣ (m:ℤ)), localFactor m p) ≤ 21 :=
    coprime_factors m he.natCast Q
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hA)
    (by norm_num : (0:ℝ) ≤ 20)).trans (by linarith only [hb])

theorem singular_explicit (N : ℕ) (hN : (10^16)^2 ≤ N) (m : ℕ)
    (hl : 4*N ≤ m) (hu : m ≤ 8*N) (hm : Even m) :
    (123:ℝ)/100 ≤ (∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ GRHApplications.residues q,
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
    rw [show (32:ℝ)/25-123/100 = 1/20 by norm_num]
    exact rankin_error _ _ hQ (by omega) hmQ hm)

end
end GRHSynthesis.Ternary
