module

public import EffectiveMordellWeilBSD.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

/-- Integrated logarithmic derivative at a real shift. F is the nonnegative
zero sum, divided by the smoothing length. -/
theorem littlewoodStep {P d Z F G V : ℝ}
    (hp : P ≤ V) (hf : 0 ≤ F) (hd : d = G-F)
    (hz : Z ≤ F/2) {value : ℝ} (formula : value ≤ P+d+Z) :
    value ≤ V+G := by linarith

theorem rankFormula {r : ℕ} {T L d P arch zeros : ℝ}
    (h0 : (r:ℝ) ≤ zeros)
    (formula : zeros = L/T+arch+P)
    (gamma : arch ≤ 4*d/T^2)
    (prime : P ≤ 4*d*Real.exp (T/2)) :
    (r:ℝ) ≤ L/T+4*d/T^2+4*d*Real.exp (T/2) := by linarith

theorem logLeadingShift {a : Data} (h : Leading a)
    {val A t V : ℝ} (ht : 0 < t) (hv : 0 < val) (ha : 0 < A)
    (prod : a.lead*(1/t)^a.rank ≤ A*val)
    (analytic : Real.log val ≤ V) :
    Real.log a.lead ≤ Real.log A+V+(a.rank:ℝ)*Real.log t := by
  have z := Real.log_le_log h.coeffPos (shiftedLeading ht prod)
  rw [Real.log_mul (mul_pos ha hv).ne' (pow_pos ht _).ne',Real.log_mul ha.ne' hv.ne',
    Real.log_pow] at z
  linarith

theorem analyticBudget {a : Data} (h : Leading a)
    {A t V : ℝ} (ht : 0 < t) (ha : 0 < A)
    (logBound : Real.log a.lead ≤ Real.log A+V+(a.rank:ℝ)*Real.log t) :
    a.lead ≤ A*Real.exp V*t^a.rank := by
  rw [← Real.log_le_log_iff h.coeffPos (by positivity : 0 < A*Real.exp V*t^a.rank),
    Real.log_mul (by positivity) (by positivity),Real.log_mul ha.ne' (Real.exp_pos V).ne',
    Real.log_exp,Real.log_pow]
  exact logBound

theorem absorbRank {a : Data} (h : Leading a) {m γ t U B : ℝ}
    (hm : 0 < m) (hg : 0 ≤ γ)
    (tors : (a.tors:ℝ) ≤ B) (dual : (a.dual:ℝ) ≤ B)
    (lo : m^a.rank ≤ γ^a.rank * a.reg)
    (lead : a.lead ≤ U*t^a.rank) :
    (a.sha:ℝ) ≤ U*B^2/a.period * (t*γ/m)^a.rank := by
  have mbs := boundMass h lead tors dual
  have b := rankSaving (Nat.cast_nonneg a.sha) hm hg lo mbs
  refine b.trans_eq ?_
  rw [div_pow,div_pow,mul_pow]
  ring

theorem positivePartBudget {r : ℕ} {t γ m C W : ℝ}
    (h : t*γ ≤ C*m) (ht : 0 ≤ t) (hg : 0 ≤ γ) (hm : 0 < m)
    (hw : 0 ≤ W) :
    W * (t*γ/m)^r ≤ W * (max 1 C)^r :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (((div_le_iff₀ hm).mpr h).trans (le_max_right _ _)) r) hw

theorem uniformShift {L T c t γ : ℝ} (hl : 0 < L) (ht : 0 < t)
    (hc : 0 < c) (htl : t ≤ L) (hγ : γ ≤ 1+T/4) (hr : t*T ≤ 30*L) :
    t*γ/(2*c*L) ≤ 5/c := by
  rw [div_le_div_iff₀ (by positivity) hc]
  have h : t*γ ≤ 10*L := by
    linarith only [htl,hr,mul_le_mul_of_nonneg_left hγ ht.le,hl]
  linarith only [mul_le_mul_of_nonneg_right h hc.le]

theorem conductorExponent {q D ε : ℝ} {g : ℕ} :
    (q+2*(g:ℝ)*D)*(1/4+ε) =
      q*(1/4+ε) + D*((g:ℝ)/2+2*g*ε) := by ring

#print axioms littlewoodStep
#print axioms rankFormula
#print axioms logLeadingShift
#print axioms analyticBudget
#print axioms absorbRank
#print axioms positivePartBudget
#print axioms uniformShift
#print axioms conductorExponent

end EffectiveMordellWeilBSD
