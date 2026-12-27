import Mathlib
import DiagonalRamseyBookDescent.DrbSmallGreedy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem greedyWallisIdentity (n : ℕ) :
    Real.Wallis.W n * (2*(n:ℝ)+1) * (smallGreedy (n+1) (n+1):ℝ)^2 = ((4:ℝ)^n)^2 := by
  rw [smallGreedyIndex, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose]
  induction n with
  | zero => norm_num [Real.Wallis.W, Nat.centralBinom]
  | succ n ih =>
    have e : ((n:ℝ)+1) * ↑(Nat.centralBinom (n+1)) =
        2*(2*(n:ℝ)+1) * ↑(Nat.centralBinom n) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Real.Wallis.W_succ, Nat.cast_succ, pow_succ (4:ℝ), mul_pow, ← ih,
      show (Nat.centralBinom (n+1):ℝ) = _ from (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).mpr
        ((mul_comm _ _).trans e)]
    field_simp
    ring

theorem greedyPiLower (n : ℕ) :
    (4:ℝ)^n / Real.sqrt (Real.pi * (n+1)) ≤ (smallGreedy (n+1) (n+1):ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← greedyWallisIdentity, mul_comm (_ * _) (_^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_right (Real.Wallis.W_le n)
    (show (0:ℝ) ≤ 2*n+1 by positivity)
  linarith only [h,Real.pi_pos]

theorem greedyWallisLimit :
    Filter.Tendsto (fun n : ℕ => (4:ℝ)^n /
      ((smallGreedy (n+1) (n+1):ℝ)*Real.sqrt (Real.pi * (n+1))))
      Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop
      tendsto_const_nhds)
  have z := ((Real.Wallis.tendsto_W_nhds_pi_div_two.mul (h.const_sub 2)).div_const Real.pi).sqrt
  rw [show (Real.pi/2)*(2-0)/Real.pi = 1 by rw [sub_zero]; field_simp, Real.sqrt_one] at z
  refine z.congr (fun n => ?_)
  have pos : (0:ℝ) < (smallGreedy (n+1) (n+1):ℝ) := by
    rw [smallGreedyIndex]
    exact_mod_cast Nat.choose_pos (show n ≤ n+n by omega)
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← sq, div_pow,
    mul_pow, Real.sq_sqrt (by positivity), ← greedyWallisIdentity]
  field_simp
  ring

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.greedyWallisIdentity
#print axioms DiagonalRamseyBookDescent.greedyPiLower
#print axioms DiagonalRamseyBookDescent.greedyWallisLimit
