module

/- Divisor removal adapted from GRHCanon.SmoothHarmonic (Apache-2.0). Retain p−1 exactly. -/
public import GRHCanon.PrimitiveMertens
public import GRHCanon.HarmonicTwist

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.MV
noncomputable section
open GRHCanon.RootSieve Finset Real
variable {Y N p : ℕ}

/-- Removing one copy of p gives a smaller smooth number. -/
theorem valuation_mass (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0 ∧ ∀ d, d ∣ n → d ∈ S) :
    (∑ n ∈ S, (n.factorization p : ℝ) * (n : ℝ)⁻¹) ≤
      (1 / ((p : ℝ) - 1)) * ∑ n ∈ S, (n : ℝ)⁻¹ := by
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
  rw [one_div_mul_eq_div, le_div_iff₀ (by linarith : (0:ℝ) < p-1)]
  change (∑ n ∈ S, f n) * _ ≤ _
  linarith only [h]

theorem log_mass (hY : 1 ≤ Y) (N : ℕ) :
    (∑ n ∈ N.smoothNumbersUpTo (Y+1), Real.log n * (n:ℝ)⁻¹) ≤
      (Real.log Y + 4) * ∑ n ∈ N.smoothNumbersUpTo (Y+1), (n:ℝ)⁻¹ := by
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
    _ ≤ ∑ p ∈ Y.primesLE, density p * ∑ n ∈ S, (n:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have h := (Nat.mem_primesLE.mp hp).2
      exact (mul_le_mul_of_nonneg_left (valuation_mass h S hs) (log_natCast_nonneg _)).trans_eq
        (by unfold density; ring)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
      have h := density_bounds (log_natCast_nonneg Y)
      simpa only [primes,exp_log (by positivity : (0:ℝ) < Y),Nat.floor_natCast] using h.2

/-- A triangular logarithmic weight. The first summand is kept apart. -/
theorem triangle (M : ℕ) (hm : 1 ≤ M) :
    ∑ n ∈ Icc 1 M, (log M - log n) * (n:ℝ)⁻¹ ≤ log M + log M ^ 2 / 2 := by
  let f (n : ℕ) := (log M - log n)^2 / 2
  rw [← Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (by omega : 1 < M+1)]
  have ht : ∑ n ∈ Ico 2 (M+1), (log M - log n) * (n:ℝ)⁻¹ ≤
      ∑ n ∈ Ico 2 (M+1), (f (n-1) - f n) := by
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn2,hu⟩ := mem_Ico.mp hn
    have h1 : 1 < (n:ℝ) := by exact_mod_cast hn2
    have h0 : 0 < (↑(n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
    have he : (n:ℝ)⁻¹ ≤ log n - log (↑(n-1:ℕ)) := by
      rw [← log_div (by positivity) h0.ne']
      refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div,Nat.cast_sub (by omega),Nat.cast_one]
      field_simp
      linarith
    unfold f
    have hl := log_le_log (by positivity : (0:ℝ) < n) (Nat.cast_le.mpr (Nat.le_of_lt_succ hu))
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hl),
      sq_nonneg (log n - log (↑(n-1:ℕ)))]
  have htel := sum_Ico_sub (fun n => f (n-1)) (show 2 ≤ M+1 by omega)
  simp only [Nat.add_one_sub_one] at htel
  have he := congrArg Neg.neg htel
  simp only [← sum_neg_distrib,neg_sub] at he
  rw [he] at ht
  simp [f] at ht
  simpa only [Nat.cast_one,log_one,sub_zero,inv_one,mul_one,one_add_one_eq_two] using
    (add_le_add_right ht (log M))

theorem smooth_harmonic (hy : 250 ≤ log Y) (N : ℕ) :
    (∑ n ∈ N.smoothNumbersUpTo (Y+1), (n:ℝ)⁻¹) ≤ 41/20 * log Y := by
  have hY : 1 ≤ Y := by by_contra! h; simp [Nat.eq_zero_of_le_zero (by omega : Y ≤ 0)] at hy; linarith
  let S := N.smoothNumbersUpTo (Y+1)
  let A := ∑ n ∈ S, (n:ℝ)⁻¹
  have hA : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  have h : log (↑(Y^2:ℕ)) * A ≤ log (↑(Y^2:ℕ)) + log (↑(Y^2:ℕ))^2 / 2 + (log Y + 4)*A := by
    refine le_trans ?_ (add_le_add (triangle (Y^2) (one_le_pow₀ hY)) (log_mass hY N))
    let T := S.filter fun n => n ≤ Y^2
    have ht : T ⊆ Icc 1 (Y^2) := fun n hn => mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (Nat.mem_smoothNumbersUpTo.mp (mem_filter.mp hn).1).2.1,(mem_filter.mp hn).2⟩
    have hb := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ =>
      (log (↑(Y^2:ℕ)) - log n) * (n:ℝ)⁻¹) ht (fun n h _ =>
        mul_nonneg (sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (mem_Icc.mp h).1)
          (Nat.cast_le.mpr (mem_Icc.mp h).2))) (by positivity))
    refine le_trans ?_ (add_le_add hb le_rfl)
    unfold T A S
    rw [mul_sum,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    split_ifs with h
    · exact le_of_eq (by ring)
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right (log_le_log (by positivity) (Nat.cast_le.mpr
        (le_of_not_ge h))) (by positivity)
  rw [Nat.cast_pow, log_pow] at h
  push_cast at h
  change A ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < log Y - 4 by linarith)
  linarith only [h, mul_le_mul_of_nonneg_right hy (log_natCast_nonneg Y),log_natCast_nonneg Y]

end
end GRHSynthesis.MV
