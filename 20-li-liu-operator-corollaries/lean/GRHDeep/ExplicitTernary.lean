module

/- Numerical version of the last comparison in GRHApplications.Global
   (Apache-2.0). The logarithm is bounded by a power tangent at the threshold. -/
public import GRHDeep.ExplicitBinary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars GRHApplications

namespace Binary

theorem log_envelope (x : ℝ) (hx : 10^120 ≤ x) :
    Real.log (3*x) ≤ 285 * (x/10^120)^(1/12:ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h10 : Real.log 10 ≤ (7:ℝ)/3 := by
    have ha := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
    rw [show (10:ℝ) = (5/4)*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    linarith only [ha, Real.log_two_lt_d9]
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have h1 : 1 ≤ x/10^120 := (one_le_div (by positivity)).mpr hx
  have ha := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/12)
  have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < (x/10^120)^(1/12:ℝ))
  rw [Real.log_rpow (by positivity), Real.log_div hx0.ne' (by positivity), Real.log_pow] at hb
  rw [Real.log_mul (by norm_num) hx0.ne']
  push_cast at hb
  linarith only [h3, h10, ha, hb]

theorem log_margin (x : ℝ) (hx : 10^120 ≤ x) :
    (10^45 + 1) * Real.log (3*x)^6 ≤ (3/5) * Real.sqrt x := by
  have h1 : 1 ≤ x := le_trans (by norm_num) hx
  have hl := Real.log_nonneg (by linarith : 1 ≤ 3*x)
  have hs : Real.sqrt (10^120) = 10^60 := by
    rw [show (120:ℕ) = 60*2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  calc
    _ ≤ (10^45 + 1) * (285 * (x/10^120)^(1/12:ℝ))^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (log_envelope x hx) _) (by positivity)
    _ = ((10^45 + 1) * 285^6 / 10^60) * Real.sqrt x := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ x/10^120)]
      rw [show (1/12)*(↑(6:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith), hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

theorem explicit_margin (N : ℕ) (hN : 10^120 ≤ N) :
    10^45 * Real.sqrt N * Real.log (3 * (N:ℝ))^5 + 1 < (Nat.primeCounting (N-4) : ℝ) := by
  have hlog := log_margin N (by exact_mod_cast hN)
  have h40 : 40 ≤ N := le_trans (by norm_num) hN
  clear hN
  have hx : (40:ℝ) ≤ N := by exact_mod_cast h40
  have h4 : 4 ≤ N-4 := by omega
  have hy : (4:ℝ) ≤ ↑(N-4 : ℕ) := by exact_mod_cast h4
  have hyl := one_le_log hy
  have h3 := one_le_log (by linarith : 4 ≤ 3 * (N:ℝ))
  have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
  have hl : Real.log (↑(N-4 : ℕ)) ≤ Real.log (3 * (N:ℝ)) :=
    Real.log_le_log (by linarith) ((Nat.cast_le.mpr (Nat.sub_le N 4)).trans (by linarith))
  have hb : 1 ≤ Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5 :=
    one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ h3)
  refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge_of_four_le h4)
  rw [lt_div_iff₀ (by linarith)]
  calc
    _ ≤ ((10^45+1) * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5) * Real.log (3 * (N:ℝ)) :=
      mul_le_mul (by linarith only [hb]) hl (by linarith) (by positivity)
    _ = ((10^45+1) * Real.log (3 * (N:ℝ)) ^ 6) * Real.sqrt N := by ring
    _ ≤ (3/5) * Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg _)
    _ = (3/5) * (N:ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    _ < ↑(N-4 : ℕ) * (69/100:ℝ) := by
      rw [Nat.cast_sub (by omega : 4 ≤ N)]
      push_cast
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)

end Binary

/-- Every odd integer at least ten to the power 120 is a sum of three primes. -/
theorem ternary_goldbach_explicit (hg : PrimitiveGRH) (N : ℕ) (hN : 10^120 ≤ N) (ho : Odd N) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃ := by
  have h8 : 8 ≤ N := le_trans (by norm_num) hN
  by_contra hbad
  have hu : (Nat.primeCounting (N-4) : ℝ) ≤ ((exceptions 4 N).card : ℝ) + 1 :=
    by exact_mod_cast odd_target_injection h8 ho hbad
  exact (Binary.explicit_margin N hN).not_ge
    (hu.trans (add_le_add_left (binary_goldbach_exceptional_explicit hg N h8) 1))

end
end GRHDeep
