module

/- Coefficients and dyadic estimates for the full prime convolution. -/
public import GRHApex.FlatFarey
public import GRHApex.GoldbachExceptions

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open Finset GRHPillars GRHDeepExt
open GRHApplications (coeff poly primeWeight coeff_square coeff_sum residues log_scale)
open scoped Classical

namespace Flat

/-- For every target in the prefix the extra terms of the smooth
continuation cannot occur in its positive convolution. -/
theorem flat_coeff {N m : ℕ} (hp : 1 ≤ m) (hu : m ≤ N) (w : ℕ → ℂ) :
    coeff (fun x => poly (support N) (tapered N w) x ^ 2) m =
      coeff (fun x => poly (Full.block N) w x ^ 2) m := by
  rw [coeff_square, coeff_square]
  change (∑ i ∈ Full.block (2*N), ∑ j ∈ Full.block (2*N),
    if i+j=m then tapered N w i * tapered N w j else 0) = _
  rw [Full.collapse (fun i j => tapered N w i * tapered N w j) (show m ≤ 2*N by omega),
    Full.collapse (fun i j => w i * w j) hu]
  refine sum_congr rfl fun i hi => ?_
  have := (mem_Icc.mp hi).2
  rw [tapered, tapered, weight_one (hp.trans hu) (by exact_mod_cast (show i ≤ N by omega)),
    weight_one (hp.trans hu) (by exact_mod_cast (show m-i ≤ N by omega)),
    Complex.ofReal_one,one_mul,one_mul]

theorem coefficient_error {N m : ℕ} (hp : 1 ≤ m) (hu : m ≤ N) :
    ‖coeff (discrepancy N) m‖ =
      |ψ₂ m - singularCut m N.sqrt * ((m:ℝ)-1)| := by
  have he : coeff (modelSquare N) m = coeff (Full.modelSquare N) m := by
    unfold modelSquare Full.modelSquare
    rw [coeff_sum _ (fun q x => ∑ a ∈ residues q, model N q a x ^ 2)
      (fun q _ => continuous_finsetSum _ fun a _ => (model_cont N q a).pow 2),
      coeff_sum _ (fun q x => ∑ a ∈ residues q, Full.model N q a x ^ 2)
      (fun q _ => continuous_finsetSum _ fun a _ => (Full.model_cont N q a).pow 2)]
    refine sum_congr rfl fun q _ => ?_
    rw [coeff_sum _ (fun a x => model N q a x ^ 2) (fun a _ => (model_cont N q a).pow 2),
      coeff_sum _ (fun a x => Full.model N q a x ^ 2) (fun a _ => (Full.model_cont N q a).pow 2)]
    refine sum_congr rfl fun a _ => ?_
    rw [model_eq_poly,Full.model_eq_poly]
    exact flat_coeff hp hu _
  have hsub (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
      coeff (fun x => f x - g x) m = coeff f m - coeff g m := by
    simp only [coeff,sub_mul]
    have hc := Complex.continuous_conj.comp (GRHApplications.freq_cont m)
    exact intervalIntegral.integral_sub ((hf.mul hc).intervalIntegrable _ _)
      ((hg.mul hc).intervalIntegrable _ _)
  rw [← Full.coefficient_error hp hu]
  unfold discrepancy Full.discrepancy
  rw [hsub _ (fun x => primeSum N x ^ 2) (modelSquare_cont N) ((prime_cont N).pow 2),
    hsub _ (fun x => Full.primeSum N x ^ 2) (Full.modelSquare_cont N) ((Full.prime_cont N).pow 2), he]
  have h : coeff (fun x => primeSum N x ^ 2) m = coeff (fun x => Full.primeSum N x ^ 2) m :=
    flat_coeff hp hu primeWeight
  rw [h]

end Flat

/-- The smoothed continuation leaves every coefficient up to N unchanged. -/
theorem goldbach_prefix_variance_three (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) :
    ∑ m ∈ evenPrefix N, (ψ₂ m - singularSeries m * m)^2 ≤
      10^59 * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^3 :=
  Full.lift_variance hN (by norm_num) _ (Flat.discrepancy_cont N)
    Flat.coefficient_error (Flat.discrepancy_mean_square hg N hN)

/-- The requested closed dyadic block, with the same full singular series. -/
theorem goldbach_variance_three (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N) :
    ∑ m ∈ evenBlock N, (ψ₂ m - singularSeries m * m)^2 ≤
      10^63 * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^3 := by
  have hs : evenBlock N ⊆ evenPrefix (8*N) :=
    filter_subset_filter _ (Icc_subset_Icc (by omega) le_rfl)
  refine ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    (goldbach_prefix_variance_three hg _ (by omega))).trans ?_
  push_cast
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hr : Real.sqrt (8 * N) ≤ 3 * Real.sqrt N := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith⟩
  have hL := log_scale (show 1 ≤ N by omega)
  have hu : Real.log (3*(8*(N:ℝ))) ≤ 2*Real.log (3 * (N:ℝ)) := by
    rw [show (2:ℝ) = ↑(2:ℕ) by norm_num, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by nlinarith only [hn])
  have h0 : 0 ≤ Real.log (3*(8*(N:ℝ))) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 10^59 * (3 * Real.sqrt N) * (8 * (N:ℝ))^2 * (2 * Real.log (3 * (N:ℝ)))^3 := by gcongr
    _ = 1536 * 10^59 * Real.sqrt N * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^3 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Explicit exceptional count for the ordinary (unweighted) ordered count. -/
theorem goldbach_exceptions (hg : PrimitiveGRH) {ε : ℝ} (hε : 0 < ε) (X : ℕ)
    (hx : 256 ≤ X) (he : ε ≤ Real.log (3 * (X:ℝ))) (hc : 2 * logCutoff ε ≤ Real.log X) :
    ((pairExceptions X ε).card:ℝ) ≤
      (2049 * 10^59 / ε^2) * (Real.sqrt X * Real.log (3 * (X:ℝ))^3) :=
  Full.ordinary_bound (by norm_num) (goldbach_prefix_variance_three hg) (by decide) hε X hx he hc

end
end GRHApex
