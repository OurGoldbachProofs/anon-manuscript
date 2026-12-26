module

public import GRHDeepExt.IharaHead
public import GRHApplications.TotientSum
public import Mathlib.NumberTheory.SmoothNumbers

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.MV
noncomputable section
open Finset ArithmeticFunction

variable {Y N p : ℕ}

/-- Removing one copy of p gives a smaller smooth number. -/
theorem valuation_mass (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0 ∧ ∀ d, d ∣ n → d ∈ S) :
    (∑ n ∈ S, (n.factorization p : ℝ) * (n : ℝ)⁻¹) ≤
      (2 / (p : ℝ)) * ∑ n ∈ S, (n : ℝ)⁻¹ := by
  let f (n : ℕ) := (n.factorization p : ℝ) * (n : ℝ)⁻¹
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (p:ℝ) * (∑ n ∈ S, f n) ≤ (∑ n ∈ S, f n) + ∑ n ∈ S, (n:ℝ)⁻¹ := by
    let T := S.filter fun n => p ∣ n
    have he : ∑ n ∈ T, f n = ∑ n ∈ S, f n := by
      refine sum_subset (filter_subset _ _) fun n hn ht => ?_
      have hd : ¬ p ∣ n := fun hd => ht (mem_filter.mpr ⟨hn,hd⟩)
      simp [f,Nat.factorization_eq_zero_of_not_dvd hd]
    rw [← sum_add_distrib, ← he, mul_sum]
    have hi (n : ℕ) (hn : n ∈ T) := Nat.div_mul_cancel (mem_filter.mp hn).2
    calc
      _ = ∑ m ∈ T.image (· / p), (f m + (m : ℝ)⁻¹) := by
        rw [sum_image (by
          intro n hn m hm he
          exact (hi n hn).symm.trans ((congrArg (· * p) he).trans (hi m hm)))]
        refine sum_congr rfl fun n hn => ?_
        have hn0 := (hS n (mem_filter.mp hn).1).1
        have hm : n/p ≠ 0 := fun hz => hn0 (by simpa [hz] using (hi n hn).symm)
        have hc : n.factorization p = (n/p).factorization p + 1 := by
          conv => lhs; rw [← hi n hn]
          rw [Nat.factorization_mul hm hp.ne_zero, Finsupp.add_apply, hp.factorization_self]
        have hp0 := hp.pos
        unfold f
        rw [hc, show (n:ℝ) = (↑(n/p:ℕ) : ℝ) * p by exact_mod_cast (hi n hn).symm]
        push_cast
        field_simp
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun m _ _ => by unfold f; positivity)
        intro m hm
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
        exact (hS n (mem_filter.mp hn).1).2 _ (Nat.div_dvd_of_dvd (mem_filter.mp hn).2)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0:ℝ) < p)]
  change (∑ n ∈ S, f n) * p ≤ _
  linarith only [h, mul_le_mul_of_nonneg_right h2
    (sum_nonneg (s := S) (f := f) fun n _ => by unfold f; positivity)]

theorem log_mass (hY : 1 ≤ Y) (N : ℕ) :
    (∑ n ∈ N.smoothNumbersUpTo (Y+1), Real.log n * (n:ℝ)⁻¹) ≤
      2 * (Real.log Y + 6) * ∑ n ∈ N.smoothNumbersUpTo (Y+1), (n:ℝ)⁻¹ := by
  let S := N.smoothNumbersUpTo (Y+1)
  have hs (n : ℕ) (hn : n ∈ S) : n ≠ 0 ∧ ∀ d, d ∣ n → d ∈ S := by
    obtain ⟨hl,hm⟩ := Nat.mem_smoothNumbersUpTo.mp hn
    exact ⟨hm.1,fun d hd => Nat.mem_smoothNumbersUpTo.mpr
      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hm.1) hd).trans hl,Nat.mem_smoothNumbers_of_dvd hm hd⟩⟩
  have he (n : ℕ) (hn : n ∈ S) : Real.log n =
      ∑ p ∈ Y.primesLE, (n.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
    refine sum_subset ?_ fun p hp' hp => ?_
    · intro p hp
      obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ
        (Nat.mem_smoothNumbers'.mp (Nat.mem_smoothNumbersUpTo.mp hn).2 p ha hb),ha⟩
    · have hd : ¬ p ∣ n := fun hd => hp (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primesLE.mp hp').2, hd, (hs n hn).1⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hd]
  calc
    _ = ∑ p ∈ Y.primesLE, Real.log p * ∑ n ∈ S, (n.factorization p : ℝ) * (n:ℝ)⁻¹ := by
      simp_rw [mul_sum]
      rw [sum_comm (s := Y.primesLE)]
      refine sum_congr rfl fun n hn => ?_
      rw [he n hn, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ p ∈ Y.primesLE, 2 * (vonMangoldt p / p) * ∑ n ∈ S, (n:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have h := (Nat.mem_primesLE.mp hp).2
      rw [vonMangoldt_apply_prime h]
      have hl := Real.log_nonneg (Nat.one_le_cast.mpr h.one_le : (1:ℝ) ≤ p)
      exact (mul_le_mul_of_nonneg_left (valuation_mass h S hs) hl).trans_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans ?_ (GRHDeepExt.Ihara.mangoldt_head hY)
      refine sum_le_sum_of_subset_of_nonneg ?_
        (fun p _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
      intro p hp
      exact mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩

/-- A finite, unconditional Mertens bound, uniform in the upper cutoff. -/
theorem smooth_harmonic (hY : 4 ≤ Y) (N : ℕ) :
    (∑ n ∈ N.smoothNumbersUpTo (Y+1), (n:ℝ)⁻¹) ≤ 58 * Real.log Y := by
  let S := N.smoothNumbersUpTo (Y+1)
  let A := ∑ n ∈ S, (n:ℝ)⁻¹
  have hy := GRHPillars.one_le_log (show (4:ℝ) ≤ Y by exact_mod_cast hY)
  have hA : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  have hh := harmonic_le_one_add_log (Y^28)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum,Nat.cast_pow,Real.log_pow] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast] at hh
  push_cast at hh
  have h : 28 * Real.log Y * A ≤
      28 * Real.log Y * (1 + 28 * Real.log Y) + 2 * (Real.log Y + 6) * A := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hh
      (by linarith : 0 ≤ 28 * Real.log Y)) (log_mass (by omega : 1 ≤ Y) N))
    let T := S.filter fun n => n ≤ Y^28
    have hb : (∑ n ∈ T, (n:ℝ)⁻¹) ≤ ∑ n ∈ Icc 1 (Y^28), (n:ℝ)⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro n hn
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.mem_smoothNumbersUpTo.mp
        (mem_filter.mp hn).1).2.1, (mem_filter.mp hn).2⟩
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hb
      (by linarith : 0 ≤ 28 * Real.log Y)) (le_refl _))
    unfold A T
    rw [mul_sum, sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hn0 := Nat.pos_of_ne_zero (Nat.mem_smoothNumbersUpTo.mp hn).2.1
    split_ifs with ht
    · exact le_add_of_nonneg_right (mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn0))
        (by positivity))
    · rw [mul_zero, zero_add]
      have hu := Real.log_le_log (by positivity : (0:ℝ) < ((Y^28:ℕ):ℝ)) (Nat.cast_le.mpr (le_of_not_ge ht))
      rw [Nat.cast_pow, Real.log_pow] at hu
      push_cast at hu
      exact mul_le_mul_of_nonneg_right hu (by positivity)
  change A ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 14 * Real.log Y by linarith)
  linarith only [h, mul_le_mul_of_nonneg_right hy hA, mul_le_mul_of_nonneg_right hy
    (show 0 ≤ Real.log Y by linarith)]

end
end GRHCanon.MV
