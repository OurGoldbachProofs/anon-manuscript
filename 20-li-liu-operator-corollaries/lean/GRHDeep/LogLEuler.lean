module

public import GRHDeep.LogLOne

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars Finset Filter ArithmeticFunction
open scoped Topology Classical

namespace LogL

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The local powers stop at the greatest exponent with p^k ≤ N. -/
def powers (N p : ℕ) : ℂ :=
  ∑ k ∈ Icc 1 (Nat.log p N), (χ p / (p:ℂ))^k / k

theorem prime_power_sum (N : ℕ) : (∑ p ∈ Nat.primesLE N, powers χ N p) = weighted χ 1 N := by
  rw [at_one, ← sum_filter_of_ne (p := IsPrimePow) (s := Icc 2 N)
    (f := fun n => χ n * (vonMangoldt n : ℂ) / (n * (Real.log n : ℂ)))
    (by
      intro n _ hn
      by_contra h
      exact hn (by simp [vonMangoldt_eq_zero_iff.mpr h]))]
  unfold powers
  rw [sum_sigma' (σ := fun _ : ℕ => ℕ)]
  refine sum_bij (fun a _ => a.1 ^ a.2) ?_ ?_ ?_ ?_
  · rintro ⟨p,k⟩ ha
    obtain ⟨hp,hk⟩ := mem_sigma.mp ha
    obtain ⟨hu,hp'⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    have hpow := (isPrimePow_nat_iff (p^k)).mpr ⟨p,k,hp',h1,rfl⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpow.two_le,
      Nat.pow_le_of_le_log (hp'.pos.trans_le hu).ne' h2⟩,hpow⟩
  · rintro ⟨p,k⟩ hp ⟨r,j⟩ hr he
    obtain ⟨hp,hk⟩ := mem_sigma.mp hp
    obtain ⟨hr,hj⟩ := mem_sigma.mp hr
    obtain ⟨h1,h2⟩ := Nat.Prime.pow_inj' (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hr).2
      (Nat.ne_of_gt (mem_Icc.mp hk).1) (Nat.ne_of_gt (mem_Icc.mp hj).1) he
    change p = r at h1
    change k = j at h2
    simp only [h1,h2]
  · intro n hn
    obtain ⟨hu, hp⟩ := mem_filter.mp hn
    obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
    have h := (mem_Icc.mp hu).2
    exact ⟨⟨p,k⟩,mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_self_pow hk.ne' p).trans h,hp'⟩,
      mem_Icc.mpr ⟨hk,Nat.le_log_of_pow_le hp'.one_lt h⟩⟩,rfl⟩
  · rintro ⟨p,k⟩ ha
    obtain ⟨hp,hk⟩ := mem_sigma.mp ha
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hk0 : k ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hk).1
    have hl : (Real.log p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpr.log_ne_zero
    dsimp only
    rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hpr,
      Nat.cast_pow, map_pow, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, div_pow]
    field_simp

theorem taylor_powers (N p : ℕ) :
    Complex.logTaylor (Nat.log p N + 1) (-(χ p / (p:ℂ))) = -powers χ N p := by
  rw [Complex.logTaylor, Nat.range_succ_eq_Icc_zero,
    ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp)]
  simp only [Nat.cast_zero, div_zero, zero_add, powers, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, mul_neg_one, neg_div]

theorem prime_norm {p : ℕ} (hp : p.Prime) :
    ‖χ p / (p:ℂ)‖ ≤ (p:ℝ)⁻¹ ∧ ‖χ p / (p:ℂ)‖ ≤ 1/2 := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hu : ‖χ p / (p:ℂ)‖ ≤ (p:ℝ)⁻¹ := by
    rw [norm_div, Complex.norm_natCast, ← one_div]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg _)
  exact ⟨hu, hu.trans (by rw [← one_div]; gcongr)⟩

def remainder (N p : ℕ) : ℂ := Complex.log (1 - χ p / (p:ℂ))⁻¹ - powers χ N p

theorem prime_remainder (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ‖remainder χ N p‖ ≤ 2 * ((p:ℝ)^(Nat.log p N + 1))⁻¹ := by
  obtain ⟨ha,hb⟩ := prime_norm χ hp
  have hlt : ‖χ p / (p:ℂ)‖ < 1 := by linarith
  have hi : (1 - ‖χ p / (p:ℂ)‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  rw [remainder, sub_eq_add_neg, ← taylor_powers]
  refine (Complex.norm_log_one_sub_inv_add_logTaylor_neg_le (Nat.log p N) hlt).trans ?_
  refine (div_le_self (by have := sub_pos.mpr hlt; positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log p N)])).trans ?_
  rw [mul_comm 2, ← inv_pow]
  have := sub_pos.mpr hlt
  gcongr

/-- Above the square-root cutoff the first omitted term is at most p⁻².
Below it every first omitted power exceeds N. -/
theorem remainder_sum {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ p ∈ Nat.primesLE N, remainder χ N p‖ ≤ 6 / Real.sqrt N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hr := Real.sqrt_pos.mpr hn
  have h1 : (N.sqrt:ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (by positivity) hn.le).mpr (by exact_mod_cast Nat.le_sqrt'.mp le_rfl)
  have h2 : Real.sqrt N < (N.sqrt:ℝ) + 1 := by
    apply (Real.sqrt_lt hn.le (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.lt_succ_sqrt N
  have small : (∑ p ∈ Nat.primesLE N with p ≤ N.sqrt, ‖remainder χ N p‖) ≤
      2 / Real.sqrt N := by
    have hsub : (Nat.primesLE N).filter (· ≤ N.sqrt) ⊆ Icc 1 N.sqrt := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,h⟩
    have hc : (((Nat.primesLE N).filter (· ≤ N.sqrt)).card:ℝ) ≤ Real.sqrt N := by
      apply le_trans _ h1
      exact_mod_cast (by simpa using card_le_card hsub :
        ((Nat.primesLE N).filter (· ≤ N.sqrt)).card ≤ N.sqrt)
    refine (sum_le_card_nsmul _ _ (2 * (N:ℝ)⁻¹) ?_).trans ?_
    · intro p hp
      have hp' := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      refine (prime_remainder χ N hp').trans (mul_le_mul_of_nonneg_left (inv_anti₀ hn ?_)
        (by norm_num))
      exact_mod_cast (Nat.lt_pow_succ_log_self hp'.one_lt N).le
    rw [nsmul_eq_mul]
    calc
      _ ≤ Real.sqrt N * (2 * (N:ℝ)⁻¹) := by gcongr
      _ = _ := by field_simp; rw [Real.sq_sqrt hn.le]
  have large : (∑ p ∈ Nat.primesLE N with ¬p ≤ N.sqrt, ‖remainder χ N p‖) ≤
      4 / Real.sqrt N := by
    calc
      _ ≤ ∑ p ∈ (Nat.primesLE N).filter (fun p => ¬p ≤ N.sqrt), 2 * ((p:ℝ)^2)⁻¹ := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hu,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
        have hpl : (1:ℝ) ≤ p := by exact_mod_cast hp'.pos
        have hlog : 1 ≤ Nat.log p N := Nat.log_pos hp'.one_lt hu
        refine (prime_remainder χ N hp').trans ?_
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ hpl (by omega))) (by norm_num)
      _ ≤ ∑ p ∈ Ioo N.sqrt (N+1), 2 * ((p:ℝ)^2)⁻¹ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro p hp
        obtain ⟨hp,h⟩ := mem_filter.mp hp
        exact mem_Ioo.mpr ⟨lt_of_not_ge h, Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1⟩
      _ ≤ 2 * (2 / ((N.sqrt:ℝ)+1)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by norm_num)
      _ ≤ _ := by rw [← mul_div_assoc, show (2:ℝ)*2 = 4 by norm_num]; gcongr
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ N.sqrt) _]
  exact (add_le_add small large).trans_eq (by ring)

def primeLog (N : ℕ) : ℂ :=
  ∑ p ∈ Nat.primesLE N, Complex.log (1 - χ p / (p:ℂ))⁻¹

theorem exp_primeLog (N : ℕ) :
    Complex.exp (primeLog χ N) = ∏ p ∈ Nat.primesLE N, (1 - χ p / (p:ℂ))⁻¹ := by
  rw [primeLog, Complex.exp_sum]
  refine prod_congr rfl fun p hp => Complex.exp_log (inv_ne_zero (sub_ne_zero.mpr ?_))
  intro he
  have h := (prime_norm χ (Nat.mem_primesLE.mp hp).2).2
  rw [← he, norm_one] at h
  norm_num at h

theorem primeLog_error {N : ℕ} (hN : 1 ≤ N) :
    ‖primeLog χ N - weighted χ 1 N‖ ≤ 6 / Real.sqrt N := by
  rw [primeLog, ← prime_power_sum, ← sum_sub_distrib]
  exact remainder_sum χ hN

theorem primeLog_tendsto {z : ℂ} (hz : Tendsto (weighted χ 1) atTop (𝓝 z)) :
    Tendsto (primeLog χ) atTop (𝓝 z) := by
  have h := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.const_mul 6
  rw [mul_zero] at h
  have hd : Tendsto (fun N => primeLog χ N - weighted χ 1 N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (primeLog_error χ hN).trans_eq (div_eq_mul_inv _ _)
  simpa only [sub_add_cancel, zero_add] using hd.add hz

end LogL

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The logarithms of the local Euler factors approximate the logarithm
chosen by right continuation. No unconditioned product is used at s = 1. -/
theorem euler_log_truncation (hg : PrimitiveGRH) (hχ : χ ≠ 1) :
    ∃ z : ℂ, Complex.exp z = χ.LFunction 1 ∧
      Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, Complex.log (1 - χ p / (p:ℂ))⁻¹)
        atTop (𝓝 z) ∧
      ∀ N : ℕ, 64 ≤ N →
        ‖z - ∑ p ∈ Nat.primesLE N, Complex.log (1 - χ p / (p:ℂ))⁻¹‖ ≤
          2 * 10^19 * Real.log (3 * (q:ℝ) * N)^2 / (Real.sqrt N * Real.log N) +
          6 / Real.sqrt N := by
  obtain ⟨z,hz⟩ := LogL.ordered_limit χ hg hχ
  refine ⟨z, LogL.exp_boundary χ hg hχ hz, LogL.primeLog_tendsto χ hz, ?_⟩
  intro N hN
  rw [← dist_eq_norm]
  refine (dist_triangle _ (LogL.weighted χ 1 N) _).trans ?_
  rw [dist_comm (LogL.weighted χ 1 N), dist_eq_norm, dist_eq_norm]
  exact add_le_add (LogL.tail χ hg hχ le_rfl hz hN) (LogL.primeLog_error χ (by omega))

/-- The ordinary finite Euler products at 1 converge in increasing prime order. -/
theorem euler_product_one (hg : PrimitiveGRH) (hχ : χ ≠ 1) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesLE N, (1 - χ p / (p:ℂ))⁻¹)
      atTop (𝓝 (χ.LFunction 1)) := by
  obtain ⟨z,he,hz,_⟩ := euler_log_truncation χ hg hχ
  rw [← he]
  exact hz.cexp.congr' (Eventually.of_forall (LogL.exp_primeLog χ))

end
end GRHDeep
