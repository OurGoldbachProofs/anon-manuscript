module

public import FunctionFieldBSDBrauerSiegel.ConductorAccounting
public import FunctionFieldBSDBrauerSiegel.EndpointKernel
public import FunctionFieldBSDBrauerSiegel.NeronMinima
public import FunctionFieldBSDBrauerSiegel.SpectralObstruction
public import FunctionFieldBSDBrauerSiegel.ZeroArcCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

variable {d q : ℕ} {S : Spectrum d}

theorem effectiveBSD (A : BSDData S) (hq : 1 < q)
    (I : IntegralSpectrum S q) (hd : 1 < d) {C x : ℝ} (hc : 0 ≤ C)
    (hx : 1 < x) (hqx : (q : ℝ) = x^2) (B : TraceBudget S C x) (hm : 2 ≤ window d x) :
    let L := Real.log d / Real.log q
    let E := logCap d A.rank (window d x) C x
    (A.rank : ℝ) ≤ d / (2*L) + ((2+4*slopeCost C x)/4) * d / L^2 ∧
    (A.sha : ℝ) ≤ arithmeticScale A * Real.exp E ∧
    arithmeticScale A / A.tau / (q : ℝ)^(d-A.rank) ≤ A.sha * A.R ∧
    A.sha * A.R ≤ arithmeticScale A / A.tau * Real.exp E := by
  have hs := effectiveLogWindow S hd hx hc B hm
  rw [← A.order] at hs
  exact ⟨(algebraicRank S A hd hx hc B).trans_eq (halfSlope hqx),
    goldfeldWindow A hd hx hc B hm, bsdSandwich A (by omega) I hs⟩

theorem explicitExponent (A : BSDData S) (hH : 1 < A.H)
    {E : ℝ} (he : Real.log (special S) ≤ E) :
    (A.sha : ℝ) ≤ A.H ^ ((1 : ℝ) +
      (Real.log (arithmeticScale A / A.H) + E) / Real.log A.H) := by
  have h := scalePositive A
  have h' := A.hH
  have hL := Real.log_pos hH
  apply (goldfeldSzpiro A).trans
  rw [← Real.log_le_log_iff (mul_pos h (specialPositive S)) (by positivity),
    Real.log_rpow h', Real.log_mul h.ne' (specialPositive S).ne',
    Real.log_div h.ne' h'.ne', add_mul, div_mul_cancel₀ _ hL.ne']
  linarith

theorem effectiveSurface (Y : SurfaceData S) (hq : 1 < q) (I : IntegralSpectrum S q) :
    (Y.brauer : ℝ) ≤ surfaceScale Y * 2^(d-Y.rho) ∧
    surfaceScale Y / (q : ℝ)^(d-Y.rho) ≤ (Y.brauer : ℝ)*Y.disc ∧
    Y.rho ≤ d := by
  refine ⟨(artinTateFinite Y).1.trans (artinTateFinite Y).2, ?_, Y.order.le.trans (centralBound S)⟩
  rw [Y.order, Y.leading, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (liouville S (by omega) I) (surfaceScalePositive Y).le

theorem filteredSurface (Y : SurfaceData S) (hd : 1 < d) {C x : ℝ}
    (hx : 1 < x) (hc : 0 ≤ C) (B : TraceBudget S C x) (hm : 2 ≤ window d x) :
    (Y.rho : ℝ) ≤ rankCap d C x ∧
    (Y.brauer : ℝ) * Y.disc ≤ surfaceScale Y *
      Real.exp (logCap d Y.rho (window d x) C x) := by
  refine ⟨picardWindow Y hd hx hc B, ?_⟩
  rw [Y.order, Y.leading]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (specialPositive S)).mp
    (effectiveLogWindow S hd hx hc B hm)) (surfaceScalePositive Y).le

#print axioms effectiveBSD
#print axioms explicitExponent
#print axioms effectiveSurface
#print axioms filteredSurface

end FunctionFieldBSDBrauerSiegel
