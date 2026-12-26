module

/- The logarithm estimates adapt GRHCanon.TernarySharper (Apache-2.0). -/
public import GRHSynthesis.TernaryMass
public import GRHSynthesis.TernaryArc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Ternary
noncomputable section
open Finset GRHPillars GRHPillars.Sharp GRHDeep.Weighted
open GRHApplications (block residues poly primeWeight poly_parseval)

theorem log_four (x : ℝ) (hx : 10^32 ≤ x) :
    Real.log (3*x) ≤ 77 * (x/10^32)^(1/8:ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h10 : Real.log 10 ≤ (7:ℝ)/3 := by
    have ha := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
    rw [show (10:ℝ) = (5/4)*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    linarith only [ha, Real.log_two_lt_d9]
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have h1 : 1 ≤ x/10^32 := (one_le_div (by positivity)).mpr hx
  have ha := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/8)
  have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < (x/10^32)^(1/8:ℝ))
  rw [Real.log_rpow (by positivity), Real.log_div hx0.ne' (by positivity), Real.log_pow] at hb
  rw [Real.log_mul (by norm_num) hx0.ne']
  push_cast at hb
  linarith only [h3, h10, ha, hb]

theorem zero_arc (hg : PrimitiveGRH) {N : ℕ} (hn : 10^32 ≤ N) :
    (primeSum N 0).re ≤ (25/12 + 1/50)*(N:ℝ) := by
  have hx : (10:ℝ)^32 ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hx
  have hl := log_minimum hx
  have hlog : L N ^ 4 ≤ (77^4/10^16)*Real.sqrt N := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ L N) (log_four N hx) 4).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ)/10^32)]
    rw [show (1/8)*(↑(4:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div hp.le,
      show (32:ℕ) = 16*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)]
    ring
  have hs : (Nat.sqrt N:ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
  have hq : (Nat.sqrt N:ℝ) ≤ Real.sqrt N := (Real.le_sqrt (by positivity) hp.le).mpr hs
  have he := arc_explicit hg hn 0 0 (r := 1) (b := 0) le_rfl
    (by have := Nat.sqrt_pos.mpr (show 0 < N by omega); omega)
    (by simp [residues]) (by simp)
  have hnorm : ‖primeSum N 0 - model N 1 0 0‖ ≤ 1/50 * (N:ℝ) := by
    refine le_of_sq_le_sq (he.trans ?_) (by positivity)
    calc
      _ ≤ 28400 * ((Real.sqrt N)^3 * ((77^4 / 10^16) * Real.sqrt N)) := by gcongr
      _ = (28400 * 77^4 / 10^16) * (Real.sqrt N ^ 2)^2 := by ring
      _ ≤ _ := by rw [Real.sq_sqrt hp.le, mul_pow]; gcongr; norm_num
  have hm : (model N 1 0 0).re ≤ 25/12 * (N:ℝ) := by
    have hc : centre 1 0 = 1 := by simp [centre,phase]
    simp only [model,hc,one_mul,Nat.cast_zero,zero_div,sub_zero,linearSum,
      mul_zero,phase,Complex.ofReal_zero,Complex.exp_zero,mul_one,Complex.re_sum,Complex.ofReal_re]
    exact (discrete_moments (by omega : 16 ≤ N)).1
  have hh := (Complex.re_le_norm _).trans hnorm
  rw [Complex.sub_re] at hh
  linarith

theorem prime_mass (hg : PrimitiveGRH) {N : ℕ} (hn : 10^32 ≤ N) :
    (∫ x in (0:ℝ)..1, ‖primeSum N x‖^2) ≤ 133/100 * N * L N := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := log_minimum (x := N) (by exact_mod_cast hn)
  have hl' : 0 ≤ L N := by linarith
  change (∫ x in (0:ℝ)..1, ‖poly (block N) (tapered N primeWeight) x‖^2) ≤ _
  rw [poly_parseval]
  calc
    _ ≤ (5/8*(101/100 * L N)) * (primeSum N 0).re := by
      rw [primeSum, Complex.re_sum,mul_sum]
      refine sum_le_sum fun n h => ?_
      have hw := (weight_mem (by omega : 16 ≤ N) h).1
      have hu : weight N n ≤ 5/8 := by
        rw [weight,div_le_iff₀ (by positivity)]
        linarith only [sq_nonneg (2*(n:ℝ)-7*N)]
      simp only [mul_zero,phase,Complex.ofReal_zero,Complex.exp_zero,mul_one,tapered,primeWeight]
      split
      · next hpr =>
        have h1 : (1:ℝ) ≤ n := by exact_mod_cast hpr.pos
        have h2 : (n:ℝ) ≤ 6*N := by exact_mod_cast (mem_Icc.mp h).2
        have hc : Real.log n ≤ 101/100 * L N := by
          refine (Real.log_le_log (by linarith) h2).trans ?_
          rw [show 6*(N:ℝ) = 2*(3*N) by ring,Real.log_mul (by norm_num) (by positivity)]
          unfold L at *
          linarith only [hl,Real.log_two_lt_d9]
        rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re,sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hu hc (Real.log_nonneg h1) (by norm_num)) (mul_nonneg hw (Real.log_nonneg h1))
      · simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (zero_arc hg hn)
      (by positivity : 0 ≤ 5/8*(101/100 * L N))).trans
        (by linarith only [mul_nonneg hp.le hl'])

theorem total_mass (hg : PrimitiveGRH) {N : ℕ} (hn : 10^32 ≤ N) :
    (∫ x in (0:ℝ)..1, totalMass N x) ≤ 66/25 * N * L N := by
  unfold totalMass
  rw [intervalIntegral.integral_add (f := fun x => ‖primeSum N x‖^2)
    (((prime_cont N).norm.pow 2).intervalIntegrable _ _)
    ((modelMass_cont N).intervalIntegrable _ _)]
  refine (add_le_add (prime_mass hg hn) (model_mass (by omega : 16 ≤ N)
    (log_minimum (by exact_mod_cast hn)))).trans_eq ?_
  unfold L
  ring

end
end GRHSynthesis.Ternary
