module

public import FunctionFieldBSDBrauerSiegel.RadialSeries
public import FunctionFieldBSDBrauerSiegel.BrumerWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset

variable {d m : ℕ} {a x C : ℝ}

def radius (m : ℕ) : ℝ := Real.exp (-(2 + 2 * Real.log m) / m)

theorem radiusBounds (hm : 2 ≤ m) :
    0 < radius m ∧ radius m < 1 ∧ 1 / (m : ℝ) ≤ 1 - radius m ∧
    (radius m)^(m+1) / (1-radius m) ≤ 1 / (m : ℝ) := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ m by linarith)
  have h0 : 0 < radius m := Real.exp_pos _
  have h1 : 1 / (m : ℝ) ≤ 1 - radius m := by
    unfold radius
    rw [neg_div, Real.exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h2 := Real.add_one_le_exp ((2 + 2 * Real.log m) / m)
    have h3 : 1 + 2 / (m : ℝ) ≤ Real.exp ((2 + 2 * Real.log m) / m) := by
      apply le_trans _ h2
      rw [add_comm]
      gcongr
      linarith
    have h4 : 0 ≤ 1 - 1 / (m : ℝ) := by field_simp; linarith
    calc
      _ ≤ (1 + 2 / (m : ℝ)) * (1 - 1 / (m : ℝ)) := by field_simp; linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_right h3 h4).trans_eq (mul_comm _ _)
  have hi : radius m < 1 := by linarith [show 0 < 1 / (m : ℝ) by positivity]
  refine ⟨h0, hi, h1, ?_⟩
  have h2 : (radius m)^m ≤ 1 / (m : ℝ)^2 := by
    unfold radius
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne', one_div, ← Real.exp_log
      (show (0 : ℝ) < (m : ℝ)^2 by positivity), ← Real.exp_neg,
      Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith
  calc
    _ ≤ (1 / (m : ℝ)^2) / (1 / (m : ℝ)) := by
      apply div_le_div₀ (by positivity) _ (by positivity) h1
      rw [pow_succ]
      exact (mul_le_of_le_one_right (by positivity) hi.le).trans h2
    _ = _ := by field_simp

theorem radialPoint (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    Real.log (regularFactor z) ≤
      (2 + Real.log m) / m + (if z = 1 then (1 : ℝ) else 0) * Real.log m -
      (logSeries m (radius m * z)).re := by
  obtain ⟨ha, hu, hl, he⟩ := radiusBounds hm
  have hn : ‖(radius m : ℂ)*z‖ = radius m := by
    rw [norm_mul, hz, mul_one, Complex.norm_of_nonneg ha.le]
  have t := (Complex.re_le_norm _).trans
    (radialRemainder m (hn.trans_lt hu))
  rw [Complex.add_re, Complex.log_re, hn] at t
  have hh := t.trans he
  have heq : Real.log (radius m) = -(2 + 2 * Real.log m) / (m : ℝ) :=
    Real.log_exp _
  have hp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  by_cases h : z = 1
  · subst z
    have hh' : -Real.log m ≤ Real.log ‖1 - (radius m : ℂ)*1‖ := by
      rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (sub_nonneg.mpr hu.le), ← Real.log_inv]
      rw [one_div] at hl
      exact Real.log_le_log (by positivity) hl
    simp only [regularFactor, ↓reduceIte, Real.log_one, one_mul]
    have hl' := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m))
    linarith only [hh', hh, show 1 / (m : ℝ) ≤ (2 + Real.log m) / m by gcongr; linarith]
  · rw [regularFactor, ite_eq_right h, ite_eq_right h, zero_mul, add_zero]
    have hcomp := radialComparison hz h ha
    rw [heq] at hcomp
    linear_combination hcomp + hh

theorem weightedMoment (hm : 2 ≤ m) (hx : 1 < x) (hc : 0 ≤ C)
    (ha : 0 ≤ a) (hu : a ≤ 1) (S : Spectrum d) (B : TraceBudget S C x) :
    -(∑ i, (logSeries m (a*S.z i)).re) ≤ C * triangle (m+1) (fun k => x^k) / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  simp_rw [radialSeriesReal]
  rw [sum_comm, ← sum_neg_distrib]
  unfold triangle
  rw [sum_range_succ (n := m)]
  push_cast
  rw [sub_self, zero_mul, add_zero, mul_sum, sum_div]
  apply sum_le_sum
  intro j hj
  have hj' : (j : ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hj
  rw [← mul_sum, ← mul_neg]
  have h0 : (0 : ℝ) < (j : ℝ)+1 := by positivity
  have h1 : a^(j+1) / ((j : ℝ)+1) ≤ ((m : ℝ)+1-(j+1))/m := by
    rw [div_le_div_iff₀ h0 hp]
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_one₀ ha hu) hp.le)
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hj')]
  have h2 := (neg_le_abs (moment S (j+1))).trans (B _ (Nat.succ_pos j))
  calc
    _ ≤ a^(j+1) / ((j : ℝ)+1) * (C*x^(j+1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ ((m : ℝ)+1-(j+1))/m * (C*x^(j+1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

theorem logMajorant (S : Spectrum d) (hm : 2 ≤ m) (hx : 1 < x) (hc : 0 ≤ C)
    (B : TraceBudget S C x) (hd : x^m ≤ (d : ℝ)) :
    Real.log (special S) ≤ logCap d (central S) m C x := by
  obtain ⟨ha, hu, _, _⟩ := radiusBounds hm
  have e := weightedMoment hm hx hc ha.le hu.le S B
  have b : triangle (m+1) (fun k => x^k) ≤ x * (x*d) / (x-1)^2 := by
    apply (triangleEstimate (m+1) hx).trans
    rw [pow_succ']
    gcongr
  rw [special, Real.log_prod (fun i _ => (regularPositive _).ne')]
  apply (sum_le_sum (s := univ) (fun i _ => radialPoint hm (S.unit i))).trans
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, centralSum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_eq_add_neg]
  apply (add_le_add_right (e.trans <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left b hc) (Nat.cast_nonneg _)) _).trans_eq
  unfold logCap
  ring

theorem effectiveLogWindow (S : Spectrum d) (hd : 1 < d) (hx : 1 < x)
    (hc : 0 ≤ C) (B : TraceBudget S C x) (hm : 2 ≤ window d x) :
    Real.log (special S) ≤ logCap d (central S) (window d x) C x :=
  logMajorant S hm hx hc B (windowPower hd hx)

#print axioms radiusBounds
#print axioms radialPoint
#print axioms weightedMoment
#print axioms logMajorant
#print axioms effectiveLogWindow

end FunctionFieldBSDBrauerSiegel
