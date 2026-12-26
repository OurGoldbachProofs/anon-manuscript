module

/- Adapted from GRHSynthesis.TernarySharper and GRHCanon.TernarySharper (Apache-2.0).
   Adapts GRHApex.TernaryTight (Apache-2.0)
   to a single dyadic block. Subtracting a prime up to 2B from a target near
   8B avoids the loss from adding exceptional counts down to small scales. -/
public import GRHSynthesisV2.TernaryExceptions
public import GRHApex.TernaryTight

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2
noncomputable section
open GRHPillars GRHApplications Finset
open scoped Classical

namespace Ternary

theorem log_envelope (x : ℝ) (hx : ((591*10^10)^2) ≤ x) :
    Real.log (3*x) ≤ 61 * (x/((591*10^10)^2))^(1/12:ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hbase : Real.log 3 + Real.log ((591*10^10)^2) ≤ 61 := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    have he := Real.log_le_log (by positivity : (0:ℝ) < 3*((591*10^10)^2))
      (by norm_num : (3:ℝ)*((591*10^10)^2) ≤ 2^87)
    rw [Real.log_pow] at he
    push_cast at he
    linarith only [he,Real.log_two_lt_d9]
  have h1 : 1 ≤ x/((591*10^10)^2) := (one_le_div (by positivity)).mpr hx
  have ha := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/12)
  have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < (x/((591*10^10)^2))^(1/12:ℝ))
  rw [Real.log_rpow (by positivity), Real.log_div hx0.ne' (by positivity)] at hb
  rw [Real.log_mul (by norm_num) hx0.ne']
  linear_combination hbase + 12 * hb + 49 * ha

theorem log_margin (x : ℝ) (hx : ((591*10^10)^2) ≤ x) :
    (152 + 1) * Real.log (3*x)^6 ≤ 69/50 * Real.sqrt x := by
  have h1 : 1 ≤ x := le_trans (by norm_num) hx
  have hl := Real.log_nonneg (by linarith : 1 ≤ 3*x)
  have hs : Real.sqrt (((591*10^10)^2)) = (591*10^10) := by
    rw [Real.sqrt_sq (by positivity)]
  calc
    _ ≤ (152 + 1) * (61 * (x/((591*10^10)^2))^(1/12:ℝ))^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (log_envelope x hx) _) (by positivity)
    _ = ((152 + 1) * 61^6 / (591*10^10)) * Real.sqrt x := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ x/((591*10^10)^2))]
      rw [show (1/12)*(↑(6:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith), hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

theorem margin (N : ℕ) (hN : ((591*10^10)^2) ≤ N) :
    152 * Real.sqrt N * Real.log (3 * (N:ℝ))^5 + 1 < (Nat.primeCounting (2*N) : ℝ) := by
  have hlog := log_margin N (by exact_mod_cast hN)
  have h8 : 8 ≤ N := le_trans (by norm_num) hN
  clear hN
  have hx : (8:ℝ) ≤ N := by exact_mod_cast h8
  have h3 := log_scale (show 1 ≤ N by omega)
  have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
  have hb : 1 ≤ Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5 :=
    one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ h3)
  refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge_of_four_le (show 4 ≤ 2*N by omega))
  push_cast
  have hp : 0 < Real.log (2 * (N:ℝ)) := Real.log_pos (by linarith)
  have hu : Real.log (2 * (N:ℝ)) ≤ Real.log (3 * (N:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [lt_div_iff₀ hp]
  calc
    _ ≤ ((152 + 1) * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5) * Real.log (3 * (N:ℝ)) :=
      mul_le_mul (by linarith only [hb]) hu hp.le (by positivity)
    _ = ((152 + 1) * Real.log (3 * (N:ℝ)) ^ 6) * Real.sqrt N := by ring
    _ ≤ 69/50 * Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg _)
    _ = 69/50 * (N:ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    _ < _ := by
      linarith only [hx,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) N)]

end Ternary

/-- A single interval of binary exceptions suffices for each odd target. -/
theorem ternary_goldbach_explicit (hg : PrimitiveGRH) (N : ℕ) (hN : 2794248*10^20 ≤ N) (ho : Odd N) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ N = p₁ + p₂ + p₃ := by
  let M := (N + 7) / 8
  have hM : ((591*10^10)^2) ≤ M := by unfold M; omega
  have hM7 : 7 ≤ M := le_trans (by norm_num) hM
  by_contra hbad
  have hu : (Nat.primeCounting (2*M) : ℝ) ≤ ((exceptions (6*M-7) (8*M)).card : ℝ) + 1 :=
    by
      exact_mod_cast GRHApex.Ternary.block_injection (N := N) hM7
        (by unfold M; omega) (by unfold M; omega) ho hbad
  exact (Ternary.margin M hM).not_ge
    (hu.trans (add_le_add_left (Ternary.exceptional_block hg M hM) 1))

end
end GRHSynthesisV2
