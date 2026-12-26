module

public import GRHDeepExt.IharaBoundary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt.Ihara
noncomputable section
open GRHPillars Finset ArithmeticFunction
open scoped Classical

/-- Counting each prime power once at each of its multiples gives the
logarithm of a factorial. -/
theorem floor_sum (N : ℕ) :
    (∑ d ∈ Ioc 0 N, vonMangoldt d * (↑(N / d : ℕ) : ℝ)) =
      ∑ n ∈ Ioc 0 N, Real.log n := by
  have hs (d : ℕ) : vonMangoldt d * (↑(N / d : ℕ) : ℝ) =
      ∑ n ∈ Ioc 0 N, if d ∣ n then vonMangoldt d else 0 := by
    rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn0,hnN⟩ := mem_Ioc.mp hn
  have he : (Ioc 0 N).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hn0.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0,
      (Nat.le_of_dvd hn0 h.1).trans hnN⟩, h.1⟩⟩
  rw [← sum_filter, he, vonMangoldt_sum]

/-- The constant in front of the logarithm is one. -/
theorem mangoldt_head {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Ioc 0 N, vonMangoldt d / (d:ℝ)) ≤ Real.log N + 6 := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : (∑ d ∈ Ioc 0 N, vonMangoldt d) ≤ 6 * (N:ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self hp.le
    rw [Chebyshev.psi,Nat.floor_natCast] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have h2 : (∑ n ∈ Ioc 0 N, Real.log n) ≤ (N:ℝ) * Real.log N := by
    refine (sum_le_card_nsmul _ _ (Real.log N) ?_).trans_eq (by simp)
    intro n hn
    obtain ⟨hn0,hnN⟩ := mem_Ioc.mp hn
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hnN)
  apply le_of_mul_le_mul_right _ hp
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, (vonMangoldt d * (↑(N / d : ℕ) : ℝ) + vonMangoldt d) := by
      refine sum_le_sum fun d hd => ?_
      have hd0 := (mem_Ioc.mp hd).1
      have hdiv : N ≤ (N / d + 1) * d := by
        rw [add_mul, one_mul, Nat.mul_comm (N / d)]
        have := Nat.div_add_mod N d
        have := Nat.mod_lt N hd0
        omega
      have hdiv' : (N:ℝ) ≤ ((↑(N/d : ℕ) : ℝ) + 1) * d := by exact_mod_cast hdiv
      rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_add_one]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr hdiv')
        vonMangoldt_nonneg
    _ ≤ _ := by
      rw [sum_add_distrib, floor_sum]
      exact (add_le_add h2 h1).trans_eq (by ring)

theorem head_bound {q N : ℕ} (χ : DirichletCharacter ℂ q) (hN : 1 ≤ N)
    {s : ℝ} (hs : 1 ≤ s) :
    ‖weighted χ s N‖ ≤ Real.log N + 6 := by
  rw [weighted, show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc 0 _]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (mangoldt_head hN))
  intro n hn
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1
  have hw : weight s n ≤ (n:ℝ)⁻¹ := by
    rw [weight, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hs)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
    abs_of_nonneg (by unfold weight; positivity : 0 ≤ weight s n), div_eq_mul_inv]
  exact mul_le_mul (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _))
    hw (by unfold weight; positivity) vonMangoldt_nonneg

end
end GRHDeepExt.Ihara
