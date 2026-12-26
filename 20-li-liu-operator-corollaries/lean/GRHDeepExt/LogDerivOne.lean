module

public import GRHDeepExt.IharaHead
public import GRHPillars.OneValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars
open scoped Classical

namespace Ihara

theorem log_lower {q : ℕ} (hq : 3 ≤ q) :
    2 ≤ Real.log (3 * (q:ℝ)) ∧ 3/4 ≤ Real.log (Real.log (3 * (q:ℝ))) := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h : 2 * (109/100) ≤ Real.log (3 * (q:ℝ)) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 3*3) (by linarith))
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_three_gt_d9]
  refine ⟨by linarith,le_trans ?_ (Real.log_le_log (by norm_num) h)⟩
  rw [Real.log_mul (by norm_num) (by norm_num)]
  have hm := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 109/100)
  norm_num at hm
  linarith [Real.log_two_gt_d9]

/-- Rounding up increases the logarithm by less than log 2. -/
theorem cutoff {L : ℝ} (hL : 2 ≤ L) :
    ∃ N : ℕ, 64 ≤ N ∧ 10^21 * L * (1 + Real.log L) ≤ Real.sqrt N ∧
      Real.log N ≤ 98 + 2 * Real.log L + 2 * Real.log (1 + Real.log L) := by
  let B := 10^21 * L * (1 + Real.log L)
  have h : 0 < Real.log L := Real.log_pos (by linarith)
  have hB : 8 ≤ B := by
    unfold B
    exact le_trans (by linarith : (8:ℝ) ≤ 10^21 * L)
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hb : 64 ≤ B^2 := by nlinarith only [hB]
  let N := ⌈B^2⌉₊
  have hN : B^2 ≤ (N:ℝ) := Nat.le_ceil _
  have hN' : (N:ℝ) ≤ 2 * B^2 := by
    linarith only [hb, (Nat.ceil_lt_add_one (sq_nonneg B) : (N:ℝ) < B^2 + 1)]
  refine ⟨N, by exact_mod_cast hb.trans hN,
    (Real.le_sqrt (by linarith : 0 ≤ B) (by positivity)).mpr hN,
    (Real.log_le_log (by linarith : 0 < (N:ℝ)) hN').trans ?_⟩
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 10^3) (by norm_num : (10:ℝ)^3 ≤ 2^10)
  rw [Real.log_pow, Real.log_pow] at ht
  unfold B
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast at ht ⊢
  linarith only [ht,Real.log_two_lt_d9]

theorem cutoff_budget {q N : ℕ} (hq : 3 ≤ q) (hN : 64 ≤ N)
    (hs : 10^21 * Real.log (3 * (q:ℝ)) * (1 + Real.log (Real.log (3 * (q:ℝ)))) ≤ Real.sqrt N)
    (hn : Real.log N ≤ 98 + 2 * Real.log (Real.log (3 * (q:ℝ))) +
      2 * Real.log (1 + Real.log (Real.log (3 * (q:ℝ))))) :
    budget q N ≤ 1 := by
  let L := Real.log (3 * (q:ℝ))
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hN' : (64:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hl,hu⟩ := log_lower hq
  change 2 ≤ L at hl
  change 3/4 ≤ Real.log L at hu
  change Real.log N ≤ 98 + 2 * Real.log L + 2 * Real.log (1 + Real.log L) at hn
  have h1 : Real.log N ≤ 98 + 4 * Real.log L := by
    linarith only [hn,Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.log L)]
  have ha : Real.log (3 * (q:ℝ) * N) ≤ 52 * L := by
    rw [Real.log_mul (by positivity) (by positivity)]
    change L + _ ≤ _
    linarith only [hl,h1,Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
  have hb : Real.log (3 * (N:ℝ)) ≤ 80 * (1 + Real.log L) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [hu,h1,Real.log_three_lt_d9]
  have hp : 0 ≤ Real.log (3 * (N:ℝ)) := Real.log_nonneg (by linarith)
  unfold budget
  rw [div_le_one (by positivity)]
  calc
    _ ≤ 2 * 10^17 * (52 * L) * (80 * (1 + Real.log L)) := by gcongr
    _ ≤ 10^21 * L * (1 + Real.log L) := by
      linarith only [show 0 ≤ L * (1 + Real.log L) by positivity]
    _ ≤ _ := hs

theorem modulus {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    3 ≤ q := by
  by_contra! hu
  have he : q = 2 := by omega
  subst q
  exact hχ (AtOne.modulus_two χ)

end Ihara

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A bound uniform on the closed real ray starting at one. -/
theorem log_deriv_real (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1) {s : ℝ} (hs : 1 ≤ s) :
    ‖logDeriv χ.LFunction s‖ ≤
      2 * Real.log (Real.log (3 * (q:ℝ))) +
      2 * Real.log (1 + Real.log (Real.log (3 * (q:ℝ)))) + 105 := by
  have h3 := Ihara.modulus hq χ hχ
  obtain ⟨N,hN,he,hn⟩ := Ihara.cutoff (Ihara.log_lower h3).1
  have hb : ‖-logDeriv χ.LFunction s - Ihara.weighted χ s N‖ ≤ 1 := by
    refine le_trans ?_ (Ihara.cutoff_budget h3 hN he hn)
    rcases eq_or_lt_of_le hs with e|h
    · subst s
      rw [Complex.ofReal_one]
      exact Ihara.boundary χ hg hχ hN
    · exact Ihara.right_tail χ hg hχ h hN
  rw [← norm_neg]
  refine (norm_le_norm_sub_add _ (Ihara.weighted χ s N)).trans ?_
  linarith only [hb,hn,Ihara.head_bound χ (show 1 ≤ N by omega) hs]

/-- Explicit leading coefficient two for the logarithmic derivative at one.
The logarithm of the length is charged once by counting multiples of prime powers. -/
theorem log_deriv_one_refined (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1) :
    ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤
      2 * Real.log (Real.log (3 * (q:ℝ))) +
      2 * Real.log (1 + Real.log (Real.log (3 * (q:ℝ)))) + 105 := by
  have h := log_deriv_real χ hg hq hχ le_rfl
  rw [Complex.ofReal_one] at h
  exact h

/-- Ihara bound with a numerical constant, also for imprimitive characters. -/
theorem log_deriv_one (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1) :
    ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤ 144 * Real.log (Real.log (3 * (q:ℝ))) := by
  have hl := (Ihara.log_lower (Ihara.modulus hq χ hχ)).2
  refine (log_deriv_one_refined χ hg hq hχ).trans ?_
  linarith only [hl,Real.log_le_sub_one_of_pos
    (by linarith : 0 < 1 + Real.log (Real.log (3 * (q:ℝ))))]

/-- A conductor threshold for every coefficient strictly larger than two. -/
theorem log_deriv_one_eps (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1)
    (ε : ℝ) (he : 0 < ε)
    (hx : 1 + (206 + 4 * Real.log (4/ε)) / ε ≤ Real.log (Real.log (3 * (q:ℝ)))) :
    ‖deriv χ.LFunction 1 / χ.LFunction 1‖ ≤ (2+ε) * Real.log (Real.log (3 * (q:ℝ))) := by
  let t := Real.log (Real.log (3 * (q:ℝ)))
  have ht : 3/4 ≤ t := (Ihara.log_lower (Ihara.modulus hq χ hχ)).2
  have hp : 0 < 1 + t := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < (1+t)/(4/ε) by positivity)
  rw [Real.log_div hp.ne' (by positivity), div_div_eq_mul_div] at hl
  have hm : 206 + 4 * Real.log (4/ε) ≤ (t-1)*ε :=
    (div_le_iff₀ he).mp (by change _ ≤ t at hx; linarith)
  refine (log_deriv_one_refined χ hg hq hχ).trans ?_
  change 2*t + 2*Real.log (1+t) + 105 ≤ (2+ε)*t
  linarith only [hm,hl]

namespace Ihara
open Set Metric GRHPillars.Contour

/-- Integral comparison with the first term retained. -/
theorem zeta_bound {d : ℝ} (hd : 0 < d) :
    ‖riemannZeta ((1+d : ℝ) : ℂ)‖ ≤ 1 + d⁻¹ := by
  let s := 1 + d
  have hs : 1 < s := by unfold s; linarith
  have hζ : riemannZeta (s : ℂ) = ((∑' n : ℕ, (n:ℝ)^(-s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (show 1 < (s:ℂ).re from hs), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Real.rpow_neg (by positivity), Complex.ofReal_inv, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_natCast,one_div]
  rw [hζ, Complex.norm_of_nonneg (tsum_nonneg (fun n => by positivity))]
  have ha : AntitoneOn (fun x : ℝ => x ^ (-s)) (Ici ((↑(2:ℕ):ℝ) - 1)) := by
    intro x hx y _ hxy
    have h : 1 ≤ x := by norm_num at hx; exact hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)
  have h2 : (↑(2:ℕ):ℝ) - 1 = 1 := by norm_num
  have h := ha.abs_tsum_sub_sum_range_le_integral (by decide)
    (by rw [h2]; exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
    (fun x hx => by rw [h2,mem_Ioi] at hx; positivity)
  rw [h2, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
    show -s+1 = -d by unfold s; ring, neg_div_neg_eq, one_div] at h
  have he : (∑ n ∈ Finset.range 2, (n:ℝ)^(-s)) = 1 := by
    norm_num [Finset.sum_range_succ,Real.zero_rpow (by linarith : -s ≠ 0)]
  rw [he] at h
  linarith [(abs_le.mp h).2]

/-- Integrate a normalized analytic logarithm along a real segment.
This adapts GRHPillars.AtOne.variation (Apache-2.0) to a disk centered at one. -/
theorem variation (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1)
    {m : ℝ} (hm : 144 * Real.log (Real.log (3 * (q:ℝ))) = m) :
    |Real.log ‖χ.LFunction 1‖ -
      Real.log ‖χ.LFunction ((1+m⁻¹ : ℝ) : ℂ)‖| ≤ 1 := by
  have hl := (log_lower (modulus hq χ hχ)).2
  have hp : 2 < m := by linarith
  have hd : 0 < m⁻¹ := by positivity
  have hu : m⁻¹ < 1/2 := by rw [← one_div,div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  let g := χ.LFunction ∘ (fun z : ℂ => 1+z)
  have ha : AnalyticOnNhd ℂ g (ball 0 (1/2)) := by
    intro z _
    exact ((DirichletCharacter.differentiable_LFunction hχ).analyticAt (1+z)).comp
      (analyticAt_const.add analyticAt_id)
  have hz : ∀ z ∈ ball (0:ℂ) (1/2), g z ≠ 0 := by
    intro z hz
    have hs : 1/2 < (1+z).re := by
      norm_num
      linarith [mem_ball_zero_iff.mp hz, neg_le_abs z.re, Complex.abs_re_le_norm z]
    simpa only [g, Function.comp_apply, regularizedL, ite_eq_right hχ] using
      regularizedL_ne χ (all_of_primitive hg) hs
  obtain ⟨J,h0,hJ,hRe⟩ := DiskLog.exists_normalizedLog_on_ball
    (by norm_num : (0:ℝ) < 1/2) ha hz
  have hsub (x : ℝ) (hx : x ∈ Icc 0 m⁻¹) : (x:ℂ) ∈ ball (0:ℂ) (1/2) := by
    rw [mem_ball_zero_iff,Complex.norm_of_nonneg hx.1]
    exact hx.2.trans_lt hu
  have hb (x : ℝ) (hx : x ∈ Ico 0 m⁻¹) : ‖logDeriv g x‖ ≤ m := by
    unfold g
    rw [logDeriv_comp (DirichletCharacter.differentiable_LFunction hχ _) (by fun_prop)]
    have hdg : HasDerivAt (fun z : ℂ => 1+z) 1 (x:ℂ) := (hasDerivAt_id' _).const_add _
    rw [hdg.deriv, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add]
    refine (log_deriv_real χ hg hq hχ (show 1 ≤ 1+x by linarith [hx.1])).trans ?_
    linarith only [hm,hl,Real.log_le_sub_one_of_pos
      (by linarith : 0 < 1 + Real.log (Real.log (3 * (q:ℝ))))]
  have hd' : m⁻¹ ∈ Icc (0:ℝ) m⁻¹ := ⟨hd.le,le_rfl⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x : ℝ => J (x:ℂ)) (f' := fun x : ℝ => logDeriv g (x:ℂ))
    (fun x hx => (hJ _ (hsub x hx)).comp_ofReal.hasDerivWithinAt) hb m⁻¹ hd'
  rw [Complex.ofReal_zero,h0,sub_zero,sub_zero,mul_inv_cancel₀ (by linarith)] at h
  have hh := (Complex.abs_re_le_norm _).trans h
  rw [hRe _ (hsub _ hd'),abs_sub_comm] at hh
  simpa [g] using hh

end Ihara

/-- Two-sided Littlewood inequalities with a numerical constant. -/
theorem littlewood_explicit (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1) :
    1 / (400 * Real.log (Real.log (3 * (q:ℝ)))) ≤ ‖χ.LFunction 1‖ ∧
    ‖χ.LFunction 1‖ ≤ 400 * Real.log (Real.log (3 * (q:ℝ))) := by
  let t := Real.log (Real.log (3 * (q:ℝ)))
  let m := 144 * t
  have ht : 3/4 ≤ t := (Ihara.log_lower (Ihara.modulus hq χ hχ)).2
  have hm : 0 < m := by unfold m; positivity
  have hd : 0 < m⁻¹ := by positivity
  have hx : 1 < 1 + m⁻¹ := by linarith
  have hζ := Ihara.zeta_bound hd
  rw [inv_inv] at hζ
  have hu : Real.exp 1 * (1 + m) ≤ 400 * t := by
    refine (mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (by positivity : 0 ≤ 1 + m)).trans ?_
    unfold m
    linarith only [ht]
  let a := ‖χ.LFunction 1‖
  let b := ‖χ.LFunction ((1+m⁻¹ : ℝ) : ℂ)‖
  have ha : 0 < a := norm_pos_iff.mpr (χ.LFunction_apply_one_ne_zero hχ)
  have hb : 0 < b := norm_pos_iff.mpr (χ.LFunction_ne_zero_of_one_le_re
    (s := ((1+m⁻¹ : ℝ) : ℂ)) (Or.inl hχ) hx.le)
  obtain ⟨ha',hb'⟩ := AtOne.values_le_zeta χ hx
  rw [norm_inv] at hb'
  have hv : |Real.log a - Real.log b| ≤ 1 := Ihara.variation χ hg hq hχ rfl
  have h1 := Real.exp_le_exp.mpr (abs_le.mp hv).2
  have h2 := Real.exp_le_exp.mpr (show Real.log b - Real.log a ≤ 1 by
    linarith only [(abs_le.mp hv).1])
  rw [Real.exp_sub,Real.exp_log ha,Real.exp_log hb] at h1 h2
  constructor
  · change 1 / (400*t) ≤ a
    rw [one_div, inv_le_comm₀ (by positivity) ha]
    have hi : a⁻¹ = b / a * b⁻¹ := by field_simp
    rw [hi]
    exact (mul_le_mul h2 (hb'.trans hζ) (by positivity : 0 ≤ b⁻¹)
      (Real.exp_pos _).le).trans hu
  · exact ((div_le_iff₀ hb).mp h1).trans
      ((mul_le_mul_of_nonneg_left (ha'.trans hζ) (Real.exp_pos _).le).trans hu)

/-- For real characters the lower bound holds without an absolute value. -/
theorem littlewood_explicit_real (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ ≠ 1)
    (hr : ∀ a, (χ a).im = 0) :
    (χ.LFunction 1).im = 0 ∧
    1 / (400 * Real.log (Real.log (3 * (q:ℝ)))) ≤ (χ.LFunction 1).re := by
  rw [AtOne.real_value χ hχ hr]
  exact ⟨rfl, (littlewood_explicit χ hg hq hχ).1⟩

end
end GRHDeepExt
