module

/- Adapted from GRHApplications.SingularRankin and Singular (Apache-2.0).
   The bad-prime factors are estimated before taking the sixth power. -/
public import GRHApplications.Singular
public import GRHApplications.Circle

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Binary
noncomputable section
open Finset GRHPillars GRHApplications.Singular

/-- The factors away from divisors cost at most exp(3). -/
theorem coprime_factors (m : ℤ) (hm : Even m) (Q : ℕ) :
    ∏ p ∈ (primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m),
      (1 + |gS m p| * Real.sqrt p) ≤ 21 := by
  have h2m : (2 : ℤ) ∣ m := even_iff_two_dvd.mp hm
  set T := (primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m)
  have hT : ∀ p ∈ T, 3 ≤ p := by
    intro p hp
    obtain ⟨hpP, hndiv⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hpP).2
    have hne : p ≠ 2 := by rintro rfl; exact hndiv (by exact_mod_cast h2m)
    have := hpr.two_le; omega
  have hterm : ∀ p ∈ T, 1 + |gS m p| * Real.sqrt p ≤
      Real.exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    obtain ⟨hpP, hndiv⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hpP).2
    rw [gS_prime m hpr, ite_eq_right hndiv, abs_div, abs_neg, abs_one,
      abs_of_pos (by have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
                     nlinarith)]
    have := Real.add_one_le_exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2)
    rw [show 1 / ((p : ℝ) - 1) ^ 2 * Real.sqrt p = Real.sqrt p / ((p : ℝ) - 1) ^ 2 by ring]
    linarith
  calc _ ≤ ∏ p ∈ T, Real.exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2) :=
        prod_le_prod₀ (fun p _ => by positivity) hterm
    _ = Real.exp (∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (sum_sqrt_div_le T hT)
    _ ≤ 21 := exp_three_lt.le

/-- Above the cutoff nine, the sixth power of a local factor at a
divisor costs at most the divisor itself. -/
theorem large_factor (x : ℝ) (hx : 9 ≤ x) :
    (1 + 1/(x-1) * Real.sqrt x)^6 ≤ x := by
  have hx0 : 0 < x-1 := by linarith
  have hs : Real.sqrt x ≤ 3/8 * (x-1) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [hx, sq_nonneg (x-9)]⟩
  refine (pow_le_pow_left₀ (by positivity) (show 1 + 1/(x-1) * Real.sqrt x ≤ 11/8 by
    rw [div_mul_eq_mul_div, one_mul, ← le_sub_iff_add_le', div_le_iff₀ hx0]
    linarith only [hs]) 6).trans ?_
  linarith

def localFactor (m p : ℕ) : ℝ := 1 + |gS m p| * Real.sqrt p

theorem factor_at_divisor (m p : ℕ) (hp : p.Prime) (hd : (p:ℤ) ∣ (m:ℤ)) :
    localFactor m p = 1 + 1/((p:ℝ)-1) * Real.sqrt p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  rw [localFactor, gS_prime m hp, ite_eq_left hd,
    show ((p:ℝ)-1)/((p:ℝ)-1)^2 = 1/((p:ℝ)-1) by field_simp, abs_of_pos (by positivity)]

theorem factor_pos (m p : ℕ) : 0 < localFactor m p := by unfold localFactor; positivity

theorem divisor_factors (m Q : ℕ) (hm : 0 < m) :
    (∏ p ∈ (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ)), localFactor m p)^6 ≤
      ((3:ℝ)^9)^6 * m := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ))
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p:ℤ) ∣ (m:ℤ) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp h).2,h'⟩
  have hA : (∏ p ∈ P.filter (· < 9), localFactor m p) ≤ (3:ℝ)^9 := by
    refine le_trans (b := ∏ _p ∈ P.filter (· < 9), (3:ℝ)) ?_ ?_
    · refine prod_le_prod₀ (fun p _ => (factor_pos m p).le) fun p hp => ?_
      obtain ⟨hpr,hd⟩ := hP p (mem_filter.mp hp).1
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
      rw [factor_at_divisor m p hpr hd, div_mul_eq_mul_div, one_mul,
        ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      linarith only [sqrt_le_two_mul h2]
    · rw [prod_const]
      apply pow_le_pow_right₀ (by norm_num)
      exact (card_le_card (show P.filter (· < 9) ⊆ range 9 from
        fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range 9).le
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
theorem rankin_error (Q m : ℕ) (hQ : 10^38 ≤ Q) (hm : 0 < m)
    (hu : m ≤ 32*Q^2) (he : Even m) :
    (1 / Real.sqrt Q) * ∏ p ∈ primesTo Q, localFactor m p ≤ 1/2 := by
  let P := (primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ (m:ℤ))
  let A := ∏ p ∈ P, localFactor m p
  have hA : 0 ≤ A := prod_nonneg fun p _ => (factor_pos m p).le
  have hQ' : (10:ℝ)^38 ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ) < Real.sqrt Q := Real.sqrt_pos.mpr (by linarith)
  have hu' : (m:ℝ) ≤ 32*(Q:ℝ)^2 := by exact_mod_cast hu
  have hb : 42 * A ≤ Real.sqrt Q := by
    apply (pow_le_pow_iff_left₀ (by positivity) hQ0.le (by decide : (6:ℕ) ≠ 0)).mp
    rw [mul_pow, show 6 = 2 * 3 by rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hd : A^6 ≤ ((3:ℝ)^9)^6 * m := divisor_factors m Q hm
    calc
      _ ≤ 42^6 * (((3:ℝ)^9)^6 * (32*(Q:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hu' (by positivity)))
          (by norm_num)
      _ = (42^6 * ((3:ℝ)^9)^6 * 32) * (Q:ℝ)^2 := by ring
      _ ≤ (Q:ℝ) * (Q:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) hQ') (sq_nonneg _)
      _ = (Q:ℝ)^3 := by ring
  rw [← prod_filter_mul_prod_filter_not (primesTo Q) (fun p : ℕ => (p : ℤ) ∣ (m:ℤ)),
    one_div_mul_eq_div, div_le_div_iff₀ hQ0 (by norm_num)]
  have hh : (∏ p ∈ (primesTo Q).filter (fun p : ℕ => ¬ (p:ℤ) ∣ (m:ℤ)), localFactor m p) ≤ 21 :=
    coprime_factors m he.natCast Q
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hA)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith only [hb])

theorem singular_explicit (N : ℕ) (hN : (10^38)^2 ≤ N) (m : ℕ)
    (hl : 4*N ≤ m) (hu : m ≤ 8*N) (hm : Even m) :
    (1:ℝ)/2 ≤ (∑ q ∈ Icc 1 (Nat.sqrt N), ∑ a ∈ GRHApplications.residues q,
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
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact rankin_error _ _ hQ (by omega) hmQ hm)

end
end GRHDeep.Binary
