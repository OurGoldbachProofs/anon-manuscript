module
public import EffectiveMordellWeilBSD.Ellipsoid

public import EffectiveMordellWeilBSD.Basis
public import EffectiveMordellWeilBSD.Analytic
public import EffectiveMordellWeilBSD.Density
public import EffectiveMordellWeilBSD.Descent
public import EffectiveMordellWeilBSD.Walls
public import EffectiveMordellWeilBSD.Szpiro

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

/-- A single mass estimate supplies both bounds, with the polarization
index in the numerator. Use either a first-minimum packing bound or the
weighted-volume version to supply the product estimate. -/
theorem allDimensions {a : Data} {euler : ℂ → ℂ} (bsd : StrongBSD a euler)
    {n i : ℕ} {D m X B γ : ℝ} {μ q : Fin a.rank → ℝ}
    (comparison : Comparison a n i D) (analytic : a.lead ≤ X)
    (tors : (a.tors:ℝ) ≤ B) (dual : (a.dual:ℝ) ≤ B)
    (hm : 0 < m) (hg : 0 < γ) (lower : ∀ j, m ≤ μ j)
    (productBound : ∏ j, μ j ≤ γ^a.rank*D)
    (basis : ∀ j, q j ≤ max 1 (((j.val:ℝ)+1)/4)*μ j) :
    let W := i*(X*B^2/a.period)/(2*n:ℝ)^a.rank
    (a.sha:ℝ) ≤ W*(γ/m)^a.rank ∧
    ∀ j, q j ≤ max 1 ((a.rank:ℝ)/4)*(γ^a.rank*W/m^(a.rank-1)) := by
  have h := bsd.toLeading
  have u := arithmeticTransfer comparison (boundMass h analytic tors dual)
  have hs : 1 ≤ (a.sha:ℝ) := by exact_mod_cast h.finiteOrder
  have dx := (le_mul_of_one_le_left comparison.detPos.le hs).trans u
  refine ⟨rankSaving (Nat.cast_nonneg _) hm hg.le
    (lowerDet productBound hm.le lower) u, ?_⟩
  intro j
  exact (basisHeight productBound hm lower basis j).trans (by gcongr)

theorem ellipticEstimate {a : Data} {euler : ℂ → ℂ} (bsd : StrongBSD a euler)
    {D m γ t U B : ℝ} {μ : Fin a.rank → ℝ}
    (comparison : Comparison a 1 1 D)
    (tors : (a.tors:ℝ) ≤ B) (dual : (a.dual:ℝ) ≤ B)
    (hm : 0 < m) (hg : 0 ≤ γ) (low : ∀ i, m ≤ μ i)
    (productBound : ∏ i, μ i ≤ γ^a.rank*D)
    (lead : a.lead ≤ U*t^a.rank) :
    (a.sha:ℝ) ≤ U*B^2/a.period * (t*γ/(2*m))^a.rank := by
  apply absorbRank bsd.toLeading (by positivity) hg tors dual _ lead
  rw [ellipticNormalization comparison, mul_pow]
  have h := mul_le_mul_of_nonneg_left (lowerDet productBound hm.le low)
    (by positivity : (0:ℝ) ≤ 2^a.rank)
  exact h.trans_eq (by ring)

/-- Logarithmic height form through to an ordinary power bound. -/
theorem goldfeldSzpiro {S N Δ hj d t ε C F u loss : ℝ} (hs : 0 < S)
    (hn : 0 < N) (hd : N ≤ Δ) (he : 0 < ε) (hdef : 0 ≤ d)
    (abc : EffectiveABC hj 0 t ((6*ε)/(6*(6+6*ε))) C)
    (charge : t+d/6 ≤ hj/3+hj/2+Real.log N+F)
    (period : 12*u ≤ hj+d+F)
    (analytic : loss ≤ ε*Real.log N/2) (bsd : Real.log S ≤ u+loss) :
    let K := Real.exp (((6+6*ε)*(C+F)+F)/12)
    S ≤ K*N^((1:ℝ)/2+ε) ∧ S ≤ K*Δ^((1:ℝ)/2+ε) := by
  have a : (6*ε)/(6*(6+6*ε)) < 1/6 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have z := modifiedSzpiro abc charge hdef (by positivity) a
  rw [div_eq_mul_one_div, chooseEpsilon (by positivity : 0 < 6*ε)] at z
  have sz : hj+d ≤ (6+6*ε)*Real.log N + (6+6*ε)*(C+F) := z.trans_eq (by ring)
  have b := goldfeldLog sz period analytic bsd
  exact ⟨exponentiate hn hs b,exponentiate (hn.trans_le hd) hs
    (discriminantCorollary he.le (Real.log_le_log hn hd) b)⟩

#print axioms allDimensions
#print axioms ellipticEstimate
#print axioms goldfeldSzpiro

end EffectiveMordellWeilBSD
