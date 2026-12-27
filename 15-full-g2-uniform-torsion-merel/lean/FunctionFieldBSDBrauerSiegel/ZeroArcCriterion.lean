module

public import FunctionFieldBSDBrauerSiegel.RadialMajorant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset

variable {d m : ℕ}

def arcCharge (a : ℝ) (z : ℂ) :=
  if z = 1 then 0 else Real.log (1 + (1-a) / ‖1-z‖)

def weightedTrace (S : Spectrum d) (m : ℕ) (a : ℝ) :=
  ∑ j ∈ range m, a^(j+1) / ((j : ℝ)+1) * moment S (j+1)

theorem insideChord {a : ℝ} (ha : 0 < a) (hu : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    Real.log ‖1-a*z‖ ≤ Real.log (regularFactor z) + arcCharge a z := by
  have hp : 0 < ‖1-a*z‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, hz, mul_one, Complex.norm_of_nonneg ha.le] at he
    exact hu.ne he.symm
  by_cases h : z = 1
  · simp only [regularFactor, arcCharge, ite_eq_left h, Real.log_one, zero_add]
    rw [h, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (sub_nonneg.mpr hu.le)]
    exact Real.log_nonpos (by linarith) (by linarith)
  have hn : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hj : 0 < 1 + (1-a) / ‖1-z‖ := by positivity
  rw [regularFactor, arcCharge, ite_eq_right h, ite_eq_right h, ← Real.log_mul hn.ne' hj.ne']
  apply Real.log_le_log hp
  rw [mul_add, mul_one, mul_div_cancel₀ _ hn.ne']
  have e : (1 : ℂ) - a*z = 1-z + ↑(1-a)*z := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, hz, mul_one, Complex.norm_of_nonneg (sub_nonneg.mpr hu.le)]

theorem arcPoint (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    -(1 / (m : ℝ)) - (logSeries m (radius m * z)).re - arcCharge (radius m) z ≤
      Real.log (regularFactor z) := by
  obtain ⟨ha, hu, _, he⟩ := radiusBounds hm
  have hn : ‖(radius m : ℂ)*z‖ = radius m := by
    rw [norm_mul, hz, mul_one, Complex.norm_of_nonneg ha.le]
  have h := radialRemainder m (hn.trans_lt hu)
  rw [hn] at h
  have e := (Complex.abs_re_le_norm _).trans (h.trans he)
  rw [Complex.add_re, Complex.log_re] at e
  linarith only [(abs_le.mp e).1, insideChord ha hu hz]

theorem zeroArcLower (S : Spectrum d) (hm : 2 ≤ m) :
    -(d / (m : ℝ)) - weightedTrace S m (radius m) -
      ∑ i, arcCharge (radius m) (S.z i) ≤ Real.log (special S) := by
  have h := sum_le_sum (s := univ) (fun i _ => arcPoint hm (S.unit i))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_neg, mul_one_div] at h
  rw [special, Real.log_prod (fun i _ => (regularPositive _).ne')]
  have e : ∑ i, (logSeries m (radius m * S.z i)).re = weightedTrace S m (radius m) := by
    simp_rw [radialSeriesReal]
    rw [sum_comm]
    simp only [weightedTrace, moment, mul_sum]
  rw [e] at h
  exact h

theorem cutoffCharge {a η δ : ℝ} (ha : a ≤ 1) (he : 0 < η) (hd : 0 < δ) :
    Real.log (1 + (1-a)/δ) ≤ (1-a)/η + max 0 (Real.log (η/δ)) := by
  have hn := sub_nonneg.mpr ha
  have hs : Real.log (1+(1-a)/η) ≤ (1-a)/η := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+(1-a)/η by positivity)
    linarith
  rcases le_total η δ with h | h
  · apply le_trans _ (le_add_of_nonneg_right (le_max_left _ _))
    exact (Real.log_le_log (by positivity) (by gcongr : 1+(1-a)/δ ≤ 1+(1-a)/η)).trans hs
  · have e : 1+(1-a)/δ ≤ (1+(1-a)/η)*(η/δ) := by field_simp; linarith
    have l := Real.log_le_log (by positivity) e
    rw [Real.log_mul (by positivity) (by positivity)] at l
    exact l.trans (add_le_add hs (le_max_right _ _))

theorem rankFreeLog (S : Spectrum d) (hm : 2 ≤ m) {C x : ℝ} (hx : 1 < x)
    (hc : 0 ≤ C) (B : TraceBudget S C x) (hd : x^m ≤ (d : ℝ)) :
    Real.log (special S) ≤ (d : ℝ) / m *
      (2 + C*x^2/(x-1)^2 + (2 + slopeCost C x/m)*Real.log m) := by
  have hK : 0 ≤ slopeCost C x := by unfold slopeCost; positivity
  have hL := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m))
  have hp : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr := (traceCeiling S hx hc B m).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hd hK) _)
  have hr' : (central S : ℝ) ≤ ((d : ℝ)*m + slopeCost C x*d) / (m : ℝ)^2 :=
    (le_div_iff₀ (by positivity)).mpr hr
  apply (logMajorant S hm hx hc B hd).trans
  unfold logCap
  apply (add_le_add_right (mul_le_mul_of_nonneg_right hr' hL) _).trans_eq
  field_simp
  ring

theorem legendreSharpWindow {n r d : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hd : d = 2*n*r) :
    Real.log (((2 : ℝ)*n)^r) / (d / (2*(n : ℝ))) = Real.log (2*n) := by
  rw [Real.log_pow, hd]
  push_cast
  field_simp


#print axioms insideChord
#print axioms arcPoint
#print axioms zeroArcLower
#print axioms cutoffCharge
#print axioms rankFreeLog
#print axioms legendreSharpWindow

end FunctionFieldBSDBrauerSiegel
