module

public import EffectiveMordellWeilBSD.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

theorem massIdentity {a : Data} (h : Leading a) :
    (a.sha : ℝ) * a.reg =
      a.lead * a.tors * a.dual / (a.period * a.components) := by
  have hc : 0 < (a.components : ℝ) := by exact_mod_cast h.localFactors
  apply (eq_div_iff (mul_pos h.periodPos hc).ne').mpr
  rw [h.formula]
  ring

theorem boundMass {a : Data} (h : Leading a) {B X : ℝ} (hX : a.lead ≤ X)
    (ht : (a.tors : ℝ) ≤ B) (hd : (a.dual : ℝ) ≤ B) :
    (a.sha : ℝ)*a.reg ≤ X*B^2 / a.period := by
  have hc : 1 ≤ (a.components : ℝ) := by exact_mod_cast h.localFactors
  have hp := h.periodPos
  have hb : 0 ≤ B := le_trans (by positivity) ht
  have hx := h.coeffPos
  have hxpos := hx.trans_le hX
  rw [massIdentity h, pow_two, ← mul_assoc]
  gcongr
  exact le_mul_of_one_le_right hp.le hc

theorem convexityMass {a : Data} (h : Leading a) {B C Q ε : ℝ}
    (hX : a.lead ≤ C*Q^((1:ℝ)/4 + ε)) (ht : (a.tors : ℝ) ≤ B)
    (hd : (a.dual : ℝ) ≤ B) :
    (a.sha : ℝ)*a.reg ≤ C*Q^((1:ℝ)/4 + ε)*B^2 / a.period :=
  boundMass h hX ht hd

theorem lindelofMass {a : Data} (h : Leading a) {B C Q ε : ℝ}
    (hX : a.lead ≤ C*Q^ε) (ht : (a.tors : ℝ) ≤ B)
    (hd : (a.dual : ℝ) ≤ B) :
    (a.sha : ℝ)*a.reg ≤ C*Q^ε*B^2 / a.period :=
  boundMass h hX ht hd

theorem regulatorCeiling {a : Data} (h : Leading a) {M : ℝ}
    (hm : (a.sha : ℝ)*a.reg ≤ M) : a.reg ≤ M := by
  have hs : 1 ≤ (a.sha : ℝ) := by exact_mod_cast h.finiteOrder
  exact (le_mul_of_one_le_left h.regPos.le hs).trans hm

theorem arithmeticTransfer {a : Data} {n i : ℕ} {D M : ℝ}
    (c : Comparison a n i D) (hm : (a.sha : ℝ)*a.reg ≤ M) :
    (a.sha : ℝ)*D ≤ (i:ℝ)*M / (2*n : ℝ)^a.rank := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast c.degPos
  apply (le_div_iff₀ (by positivity : 0 < (2*n : ℝ)^a.rank)).mpr
  calc
    _ = (a.sha:ℝ) * ((2*n:ℝ)^a.rank * D) := by ring
    _ = (i:ℝ)*((a.sha : ℝ)*a.reg) := by rw [c.normalize]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

theorem rankSaving {s D W m γ : ℝ} {r : ℕ}
    (hs : 0 ≤ s) (hm : 0 < m) (hg : 0 ≤ γ)
    (lo : m^r ≤ γ^r * D) (hi : s*D ≤ W) :
    s ≤ W*(γ/m)^r := by
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hm r)).mpr
  calc
    _ ≤ s * (γ^r * D) := mul_le_mul_of_nonneg_left lo hs
    _ = s*D*γ^r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (pow_nonneg hg r)

theorem ceilingTest {r : ℕ} {m γ W D : ℝ}
    (hg : 0 < γ) (hm : 0 < m) (hw : 0 < W)
    (lo : m^r ≤ γ^r*D) (hi : D ≤ W) :
    (r:ℝ)*(Real.log m - Real.log γ) ≤ Real.log W := by
  have H := Real.log_le_log (pow_pos hm r)
    (lo.trans (mul_le_mul_of_nonneg_left hi (pow_pos hg r).le))
  rw [Real.log_mul (pow_pos hg r).ne' hw.ne', Real.log_pow, Real.log_pow] at H
  linarith

theorem shiftedLeading {L rLoss U : ℝ} {r : ℕ} (ht : 0 < rLoss)
    (h : L * (1/rLoss)^r ≤ U) : L ≤ U * rLoss^r := by
  rw [one_div, inv_pow, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (pow_pos ht r)).mp h

theorem exactCancellation {U t γ m : ℝ} {r : ℕ}
    (hu : 0 ≤ U) (ht : 0 ≤ t) (hg : 0 ≤ γ) (hm : 0 < m)
    (h : t*γ ≤ m) : U*t^r*(γ/m)^r ≤ U := by
  rw [mul_assoc, ← mul_pow, ← mul_div_assoc]
  exact mul_le_of_le_one_right hu (pow_le_one₀ (by positivity) ((div_le_one hm).mpr h))

theorem positiveRankGain {U γ m : ℝ} {r : ℕ}
    (hr : r ≠ 0) (hu : 0 < U) (hg : 0 ≤ γ) (h : γ < m) :
    U*(γ/m)^r < U := by
  have hp := hg.trans_lt h
  exact mul_lt_of_lt_one_right hu (pow_lt_one₀ (by positivity) ((div_lt_one hp).mpr h) hr)

/-- A central shift needs the power of the reciprocal radius even after
division by the factorial. -/
theorem radiusCost {r : ℕ} {U t : ℝ} (ht : 0 < t) (hu : 0 < U) :
    Real.log (U*t^r) = Real.log U + (r:ℝ)*Real.log t := by
  rw [Real.log_mul hu.ne' (pow_pos ht r).ne', Real.log_pow]

#print axioms massIdentity
#print axioms boundMass
#print axioms convexityMass
#print axioms lindelofMass
#print axioms regulatorCeiling
#print axioms arithmeticTransfer
#print axioms rankSaving
#print axioms ceilingTest
#print axioms shiftedLeading
#print axioms exactCancellation
#print axioms positiveRankGain
#print axioms radiusCost

end EffectiveMordellWeilBSD
