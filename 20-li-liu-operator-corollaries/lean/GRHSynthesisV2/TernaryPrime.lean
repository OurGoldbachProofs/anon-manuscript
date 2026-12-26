module

/- The mass and prime estimates adapt GRHSynthesis.TernaryPrime and TernaryMass, GRHCanon.TernarySharper (Apache-2.0). -/
public import GRHSynthesis.TernaryMass
public import GRHSynthesisV2.TernaryArc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
open Finset GRHPillars GRHPillars.Sharp GRHDeep.Weighted
open GRHApplications (block residues poly primeWeight poly_parseval)

open GRHSynthesis.Ternary (discrete_moments inv_weights model_mass_row)
section
open GRHApplications
theorem totient_bound {N : ℕ} (hn : 16 ≤ N) (hl : 59903/1000 ≤ Real.log (3 * (N:ℝ))) :
    (∑ j ∈ Icc 1 (Nat.sqrt N), 1 / (j.totient:ℝ)) ≤ 5/4 * Real.log (3 * (N:ℝ)) := by
  let Q := Nat.sqrt N
  have hq : 1 ≤ Q := Nat.sqrt_pos.mpr (by omega)
  have hp : (0:ℝ) < Q := by exact_mod_cast hq
  have hs : (Q:ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
  have he := Real.log_le_log (by positivity) (hs.trans (by linarith : (N:ℝ) ≤ 3*N))
  rw [Real.log_pow] at he
  push_cast at he
  have hh := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast] at hh
  have hb : (∑ j ∈ Icc 1 Q, (j:ℝ)⁻¹) ≤ 13/25 * Real.log (3*(N:ℝ)) := by
    linarith only [hh,hl,he]
  have hw := weighted_totient_sum Q (fun d => (d:ℝ)⁻¹) (by intro; positivity)
    (by intros; simp [mul_comm])
  refine le_trans (le_trans (sum_le_sum fun j hj => ?_) hw)
    ((mul_le_mul (inv_weights Q hq) hb
      (sum_nonneg fun _ _ => by positivity) (by norm_num)).trans (by linarith only [hl]))
  have h : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  apply le_of_eq
  field_simp


theorem model_mass {N : ℕ} (hN : 16 ≤ N) (hL : 59903/1000 ≤ Real.log (3 * (N:ℝ))) :
    (∫ x in (0:ℝ)..1, GRHDeep.Weighted.modelMass N x) ≤ 131/100 * N * Real.log (3 * (N:ℝ)) := by
  let f := fun q x => ∑ a ∈ residues q, ‖GRHDeep.Weighted.model N q a x‖^2
  have hf (q) : Continuous (f q) :=
    continuous_finsetSum _ fun a _ => (GRHDeep.Weighted.model_cont N q a).norm.pow 2
  unfold GRHDeep.Weighted.modelMass
  rw [intervalIntegral.integral_finsetSum (f := f)
    (fun q _ => (hf q).intervalIntegrable _ _)]
  calc
    _ ≤ ∑ q ∈ Icc 1 (Nat.sqrt N), 25/24 * (N:ℝ) * (1 / (q.totient:ℝ)) :=
      sum_le_sum fun _ hq => model_mass_row hN (mem_Icc.mp hq).1
    _ ≤ 25/24 * (N:ℝ) * (5/4 * Real.log (3 * (N:ℝ))) := by
      rw [← mul_sum]
      gcongr
      exact totient_bound hN hL
    _ ≤ _ := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
        (show 0 ≤ Real.log (3 * (N:ℝ)) by linarith)]

end

theorem log_four (x : ℝ) (hx : ((591*10^10)^2) ≤ x) :
    Real.log (3*x) ≤ 61 * (x/((591*10^10)^2))^(1/8:ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hbase : Real.log 3 + Real.log ((591*10^10)^2) ≤ 61 := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    have he := Real.log_le_log (by positivity : (0:ℝ) < 3*((591*10^10)^2))
      (by norm_num : (3:ℝ)*((591*10^10)^2) ≤ 2^87)
    rw [Real.log_pow] at he
    push_cast at he
    linarith only [he,Real.log_two_lt_d9]
  have h1 : 1 ≤ x/((591*10^10)^2) := (one_le_div (by positivity)).mpr hx
  have ha := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 1/8)
  have hb := Real.log_le_sub_one_of_pos (by positivity : 0 < (x/((591*10^10)^2))^(1/8:ℝ))
  rw [Real.log_rpow (by positivity), Real.log_div hx0.ne' (by positivity)] at hb
  rw [Real.log_mul (by norm_num) hx0.ne']
  linear_combination hbase + 8 * hb + 53 * ha

theorem zero_arc (hg : PrimitiveGRH) {N : ℕ} (hn : ((591*10^10)^2) ≤ N) :
    (primeSum N 0).re ≤ (25/12 + 1/100)*(N:ℝ) := by
  have hx : (591*(10:ℝ)^10)^2 ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hx
  have hl := log_minimum hx
  have hlog : L N ^ 4 ≤ (61^4/(591*10^10))*Real.sqrt N := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ L N) (log_four N hx) 4).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ)/((591*10^10)^2))]
    rw [show (1/8)*(↑(4:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_div hp.le,
      Real.sqrt_sq (by positivity)]
    ring
  have hs : (Nat.sqrt N:ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
  have hq : (Nat.sqrt N:ℝ) ≤ Real.sqrt N := (Real.le_sqrt (by positivity) hp.le).mpr hs
  have he := arc_explicit hg hn 0 0 (r := 1) (b := 0) le_rfl
    (by have := Nat.sqrt_pos.mpr (show 0 < N by omega); omega)
    (by simp [residues]) (by simp)
  have hnorm : ‖primeSum N 0 - model N 1 0 0‖ ≤ 1/100 * (N:ℝ) := by
    refine le_of_sq_le_sq (he.trans ?_) (by positivity)
    calc
      _ ≤ 36 * ((Real.sqrt N)^3 * ((61^4 / (591*10^10)) * Real.sqrt N)) := by gcongr
      _ = (36 * 61^4 / (591*10^10)) * (Real.sqrt N ^ 2)^2 := by ring
      _ ≤ _ := by rw [Real.sq_sqrt hp.le, mul_pow]; gcongr; norm_num
  have hm : (model N 1 0 0).re ≤ 25/12 * (N:ℝ) := by
    have hc : centre 1 0 = 1 := by simp [centre,phase]
    simp only [model,hc,one_mul,Nat.cast_zero,zero_div,sub_zero,linearSum,
      mul_zero,phase,Complex.ofReal_zero,Complex.exp_zero,mul_one,Complex.re_sum,Complex.ofReal_re]
    exact (discrete_moments (by omega : 16 ≤ N)).1
  have hh := (Complex.re_le_norm _).trans hnorm
  rw [Complex.sub_re] at hh
  linarith

theorem prime_mass (hg : PrimitiveGRH) {N : ℕ} (hn : ((591*10^10)^2) ≤ N) :
    (∫ x in (0:ℝ)..1, ‖primeSum N x‖^2) ≤ 134/100 * N * L N := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := log_minimum (x := N) (by exact_mod_cast hn)
  have hl' : 0 ≤ L N := by linarith
  change (∫ x in (0:ℝ)..1, ‖poly (block N) (tapered N primeWeight) x‖^2) ≤ _
  rw [poly_parseval]
  calc
    _ ≤ (5/8*(51/50 * L N)) * (primeSum N 0).re := by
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
        have hc : Real.log n ≤ 51/50 * L N := by
          refine (Real.log_le_log (by linarith) h2).trans ?_
          rw [show 6*(N:ℝ) = 2*(3*N) by ring,Real.log_mul (by norm_num) (by positivity)]
          unfold L at *
          linarith only [hl,Real.log_two_lt_d9]
        rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re,sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hu hc (Real.log_nonneg h1) (by norm_num)) (mul_nonneg hw (Real.log_nonneg h1))
      · simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (zero_arc hg hn)
      (by positivity : 0 ≤ 5/8*(51/50 * L N))).trans
        (by linarith only [mul_nonneg hp.le hl'])

theorem total_mass (hg : PrimitiveGRH) {N : ℕ} (hn : ((591*10^10)^2) ≤ N) :
    (∫ x in (0:ℝ)..1, totalMass N x) ≤ 53/20 * N * L N := by
  unfold totalMass
  rw [intervalIntegral.integral_add (f := fun x => ‖primeSum N x‖^2)
    (((prime_cont N).norm.pow 2).intervalIntegrable _ _)
    ((modelMass_cont N).intervalIntegrable _ _)]
  refine (add_le_add (prime_mass hg hn) (model_mass (by omega : 16 ≤ N)
    (log_minimum (by exact_mod_cast hn)))).trans_eq ?_
  unfold L
  ring

end
end GRHSynthesisV2.Ternary
