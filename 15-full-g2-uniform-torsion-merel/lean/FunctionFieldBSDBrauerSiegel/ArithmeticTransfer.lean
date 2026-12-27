module

public import FunctionFieldBSDBrauerSiegel.RadialMajorant
public import FunctionFieldBSDBrauerSiegel.CentralInteger

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

variable {d q : ℕ} {S : Spectrum d}

def arithmeticScale (A : BSDData S) : ℝ := A.H * A.T * A.U / A.D

def surfaceScale (Y : SurfaceData S) : ℝ := Y.A * Y.tors ^ 2

theorem scalePositive (A : BSDData S) : 0 < arithmeticScale A := by
  have := A.hT
  have := A.hU
  have := A.hH
  have := A.hD
  unfold arithmeticScale
  positivity

theorem regDenominator (A : BSDData S) : 1 ≤ A.R * A.tau := by
  obtain ⟨a, ha, eq⟩ := A.integralPairing
  rw [eq]
  exact_mod_cast ha

theorem goldfeldSzpiro (A : BSDData S) :
    (A.sha : ℝ) ≤ arithmeticScale A * special S := by
  change (A.sha : ℝ) ≤ A.H * A.T * A.U / A.D * special S
  rw [← A.leading, mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (regDenominator A)

theorem goldfeldWindow (A : BSDData S) (hd : 1 < d) {C x : ℝ} (hx : 1 < x)
    (hc : 0 ≤ C) (B : TraceBudget S C x) (hm : 2 ≤ window d x) :
    (A.sha : ℝ) ≤ arithmeticScale A * Real.exp (logCap d A.rank (window d x) C x) := by
  rw [A.order]
  exact (goldfeldSzpiro A).trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_iff_le_exp (specialPositive S)).mp
      (effectiveLogWindow S hd hx hc B hm)) (scalePositive A).le)

theorem bsdSandwich (A : BSDData S) (hq : 0 < q) (I : IntegralSpectrum S q)
    {E : ℝ} (he : Real.log (special S) ≤ E) :
    arithmeticScale A / A.tau / (q : ℝ)^(d-A.rank) ≤ A.sha * A.R ∧
    A.sha * A.R ≤ arithmeticScale A / A.tau * Real.exp E := by
  have hτ := A.htau
  have hp := scalePositive A
  have e : A.sha * A.R = arithmeticScale A / A.tau * special S := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (A.tau : ℝ) ≠ 0)]
    exact A.leading
  rw [A.order, e, div_eq_mul_one_div (arithmeticScale A / A.tau)]
  exact ⟨mul_le_mul_of_nonneg_left (liouville S hq I) (by positivity),
    mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (specialPositive S)).mp he)
      (by positivity)⟩

theorem logSandwich {V F L H e E : ℝ} (hV : V = F * L)
    (hF : 0 < F) (hL : 0 < L) (hH : 1 < H)
    (lo : e ≤ Real.log L) (hi : Real.log L ≤ E) :
    (Real.log F + e) / Real.log H ≤ Real.log V / Real.log H ∧
    Real.log V / Real.log H ≤ (Real.log F + E) / Real.log H := by
  rw [hV, Real.log_mul hF.ne' hL.ne']
  have := Real.log_pos hH
  constructor <;> gcongr

theorem brauerSiegel (A : BSDData S) (hH : 1 < A.H)
    {e E : ℝ} (lo : e ≤ Real.log (special S)) (hi : Real.log (special S) ≤ E) :
    (Real.log (arithmeticScale A / A.tau) + e) / Real.log A.H ≤
      Real.log (A.sha * A.R) / Real.log A.H ∧
    Real.log (A.sha * A.R) / Real.log A.H ≤
      (Real.log (arithmeticScale A / A.tau) + E) / Real.log A.H := by
  have hτ := A.htau
  have hp := scalePositive A
  apply logSandwich _ (by positivity) (specialPositive S) hH lo hi
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (A.tau : ℝ) ≠ 0)]
  exact A.leading

theorem realRegulatorConversion (A : BSDData S) (lq : ℝ) :
    A.sha * (A.R * lq^A.rank) * A.tau =
      arithmeticScale A * (special S * lq^A.rank) := by
  rw [← mul_assoc (arithmeticScale A), show arithmeticScale A * special S =
    A.sha * A.R * A.tau from A.leading.symm]
  ring

theorem surfaceScalePositive (Y : SurfaceData S) : 0 < surfaceScale Y := by
  have := Y.hA
  have := Y.htors
  unfold surfaceScale
  positivity

theorem artinTateFinite (Y : SurfaceData S) :
    (Y.brauer : ℝ) ≤ Y.brauer * (Y.disc : ℝ) ∧
    (Y.brauer : ℝ) * Y.disc ≤ surfaceScale Y * 2^(d-Y.rho) := by
  rw [Y.order]
  constructor
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by exact_mod_cast (show 1 ≤ Y.disc from Y.hdisc))
  · rw [Y.leading]
    exact mul_le_mul_of_nonneg_left (specialTrivial S) (surfaceScalePositive Y).le

theorem artinTateRatio (Y : SurfaceData S) (hA : 1 < Y.A)
    (hq : 0 < q) (I : IntegralSpectrum S q) {E : ℝ} (hi : Real.log (special S) ≤ E) :
    (Real.log (surfaceScale Y) - ↑(d-Y.rho) * Real.log q) / Real.log Y.A ≤
      Real.log ((Y.brauer : ℝ)*Y.disc) / Real.log Y.A ∧
    Real.log ((Y.brauer : ℝ)*Y.disc) / Real.log Y.A ≤
      (Real.log (surfaceScale Y) + E) / Real.log Y.A := by
  have lo := Real.log_le_log (by positivity) (liouville S hq I)
  rw [one_div, Real.log_inv, Real.log_pow] at lo
  rw [Y.order, sub_eq_add_neg]
  exact logSandwich Y.leading (surfaceScalePositive Y) (specialPositive S) hA lo hi

theorem picardWindow (Y : SurfaceData S) (hd : 1 < d) {C x : ℝ}
    (hx : 1 < x) (hc : 0 ≤ C) (B : TraceBudget S C x) :
    (Y.rho : ℝ) ≤ rankCap d C x := by
  rw [Y.order]
  exact brumerUlmer S hd hx hc B

theorem surfaceZeta (Z K : ℝ) (hK : 0 ≤ K) (hz : Z * special S = K)
    (hq : 0 < q) (I : IntegralSpectrum S q) :
    Z ≤ K * (q : ℝ)^(d-central S) := by
  have hs := specialPositive S
  have hl := liouville S hq I
  rw [div_le_iff₀ (by positivity : 0 < (q : ℝ)^(d-central S))] at hl
  have hz' : 0 ≤ Z := by
    rw [← hz] at hK
    exact nonneg_of_mul_nonneg_left hK hs
  rw [← hz, mul_assoc]
  exact le_mul_of_one_le_right hz' hl

#print axioms scalePositive
#print axioms regDenominator
#print axioms goldfeldSzpiro
#print axioms goldfeldWindow
#print axioms bsdSandwich
#print axioms logSandwich
#print axioms brauerSiegel
#print axioms realRegulatorConversion
#print axioms surfaceScalePositive
#print axioms artinTateFinite
#print axioms artinTateRatio
#print axioms picardWindow
#print axioms surfaceZeta

end FunctionFieldBSDBrauerSiegel
