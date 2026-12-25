module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.OscLocalDisk

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Contour
noncomputable section
open Complex Metric MeasureTheory Set
open scoped Interval

namespace Osc

def poisson (d y t : ℝ) : ℝ := d / (d^2 + (t-y)^2)

theorem poisson_continuous {d : ℝ} (hd : 0 < d) (y : ℝ) : Continuous (poisson d y) := by
  unfold poisson
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

theorem poisson_integral {d a b : ℝ} (hd : 0 < d) (hab : a ≤ b) (y : ℝ) :
    (∫ t in Set.Icc a b, poisson d y t) ≤ Real.pi := by
  let F := fun t => Real.arctan ((t-y) / d)
  have hderiv (t : ℝ) : HasDerivAt F (poisson d y t) t := by
    have h := (Real.hasDerivAt_arctan ((t-y)/d)).comp t
      (((hasDerivAt_id' t).sub_const y).div_const d)
    convert h using 1
    · rfl
    unfold poisson
    field_simp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((poisson_continuous hd y).intervalIntegrable _ _)]
  unfold F
  linarith [Real.arctan_lt_pi_div_two ((b-y)/d), Real.neg_pi_div_two_lt_arctan ((a-y)/d)]

/-- Moving exactly one horizontal distance-to-the-line in the vertical direction
changes a pole term by at most twice its Poisson kernel. -/
theorem pole {d : ℝ} (hd : 0 < d) (t : ℝ) {ρ : ℂ} (hρ : ρ.re = 1/2) (m : ℕ) :
    ‖(m : ℂ) / (point d (t+d) - ρ) - (m : ℂ) / (point d t - ρ)‖ ≤
      (m : ℝ) * 2 * poisson d ρ.im t := by
  let u := point d (t+d) - ρ
  let v := point d t - ρ
  have hdist (r : ℝ) : d ≤ ‖point d r - ρ‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp [point, hρ]
  have hu : 0 < ‖u‖ := hd.trans_le (hdist _)
  have hv : 0 < ‖v‖ := hd.trans_le (hdist _)
  have hdiff : ‖v-u‖ = d := by
    rw [show v-u = -((d:ℂ) * I) by unfold v u point; push_cast; ring,
      norm_neg, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hd.le]
  have hle : ‖v‖ ≤ 2 * ‖u‖ := by
    have hm : d ≤ ‖u‖ := hdist _
    linarith [norm_sub_norm_le v u]
  have heq : ‖v‖^2 = d^2 + (t-ρ.im)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [v, point, hρ]
    ring
  change ‖(m : ℂ) / u - (m : ℂ) / v‖ ≤ _
  rw [div_sub_div _ _ (norm_pos_iff.mp hu) (norm_pos_iff.mp hv),
    mul_comm u (m : ℂ), ← mul_sub, norm_div, norm_mul, norm_mul, Complex.norm_natCast, hdiff,
    poisson, ← heq]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) m)]

theorem errors (x y p q : ℂ) :
    ‖x-y‖ ≤ ‖x+p‖ + ‖y+q‖ + ‖p-q‖ := by
  calc
    _ = ‖(x+p) - (y+q) - (p-q)‖ := by congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)

theorem variation {d a : ℝ} (hd : 0 < d) (hu : d ≤ 1/8)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, ρ.re = 1/2)
    (he : ∀ u : ℝ, |u-a| ≤ 1/4 →
      ‖contourLog χ (point d u) + ∑ ρ ∈ Z, (m ρ : ℂ) / (point d u - ρ)‖ ≤
        errorConstant * logHeight q a)
    (t : ℝ) (ht : t ∈ Icc (a-1/8) (a+1/8)) :
    ‖contourLog χ (point d (t+d)) - contourLog χ (point d t)‖ ≤
      2 * (errorConstant * logHeight q a) +
        ∑ ρ ∈ Z, (m ρ : ℝ) * 2 * poisson d ρ.im t := by
  have h1 := he (t+d) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h2 := he t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [two_mul]
  refine (errors _ _ _ _).trans (add_le_add (add_le_add h1 h2) ?_)
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => pole hd t (hZ ρ hρ) _)

theorem integrate {d : ℝ} (hd : 0 < d) (a D : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ)
    {g : ℝ → ℝ} (hc : Continuous g)
    (h : ∀ t ∈ Icc (a-1/8) (a+1/8), g t ≤ 2 * D +
      ∑ ρ ∈ Z, (m ρ : ℝ) * 2 * poisson d ρ.im t) :
    (∫ t in Icc (a-1/8) (a+1/8), g t) ≤ D/2 + (∑ ρ ∈ Z, (m ρ : ℝ)) * (2 * Real.pi) := by
  let S := Icc (a-1/8) (a+1/8)
  let f := fun (ρ : ℂ) t => (m ρ : ℝ) * 2 * poisson d ρ.im t
  have hi (ρ : ℂ) (_ : ρ ∈ Z) : Integrable (f ρ) (volume.restrict S) :=
    (continuous_const.mul (poisson_continuous hd ρ.im)).integrableOn_Icc
  have hk : Integrable (fun _ => 2 * D) (volume.restrict S) :=
    continuous_const.integrableOn_Icc
  have hs := integrable_finsetSum Z hi
  refine (setIntegral_mono_on hc.integrableOn_Icc (hk.add hs) measurableSet_Icc h).trans ?_
  change (∫ t in S, (2*D + ∑ ρ ∈ Z, f ρ t)) ≤ _
  rw [integral_add hk hs, integral_finsetSum Z hi, setIntegral_const]
  have hv : volume.real S = 1/4 := by
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  rw [hv, smul_eq_mul, show 1/4 * (2*D) = D/2 by ring, Finset.sum_mul]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun ρ _ => ?_
  unfold f
  rw [integral_const_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (poisson_integral hd (by linarith) ρ.im) (by positivity)

end Osc

open Osc

def variationConstant : ℝ := errorConstant/2 + countConstant * (2 * Real.pi)

theorem variationConstant_pos : 0 < variationConstant := by
  have hE : 0 < errorConstant := by unfold errorConstant; positivity
  have hN : 0 < countConstant := div_pos (by norm_num) (Real.log_pos (by norm_num))
  unfold variationConstant
  positivity

/-- Averaging a displacement by the distance to the critical line eliminates
the pointwise inverse-distance loss. The interval is independent of d. -/
theorem local_variation_explicit (hg : PrimitiveGRH) :
    0 < variationConstant ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (d : ℝ),
      0 < d → d ≤ 1/8 → ∀ a : ℝ,
      (∫ t in Set.Icc (a-1/8) (a+1/8),
        ‖contourLog χ (((1/2+d : ℝ) : ℂ) + ((t+d : ℝ) : ℂ)*I) -
          contourLog χ (((1/2+d : ℝ) : ℂ) + t*I)‖) ≤ variationConstant * logHeight q a := by
  refine ⟨variationConstant_pos, ?_⟩
  intro q _ χ d hd hu a
  have h := all_of_primitive hg
  obtain ⟨Z, m, hZ, hm, he⟩ := disk h χ a
  have hc : Continuous (fun t => contourLog χ (point d t)) :=
    continuous_contour χ h (show (1:ℝ)/2 < 1/2+d by linarith) (by linarith)
  have hct : Continuous (fun t : ℝ => ‖contourLog χ (point d (t+d)) -
      contourLog χ (point d t)‖) :=
    ((hc.comp (continuous_id.add continuous_const)).sub hc).norm
  have hb := integrate hd a (errorConstant * logHeight q a) Z m hct
    (variation hd hu χ Z m hZ (fun u => he d u hd hu))
  exact hb.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hm
    (show 0 ≤ 2 * Real.pi by positivity))).trans_eq (by unfold variationConstant; ring))

theorem local_variation (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (d : ℝ),
      0 < d → d ≤ 1/8 → ∀ a : ℝ,
      (∫ t in Set.Icc (a-1/8) (a+1/8),
        ‖contourLog χ (((1/2+d : ℝ) : ℂ) + ((t+d : ℝ) : ℂ)*I) -
          contourLog χ (((1/2+d : ℝ) : ℂ) + t*I)‖) ≤ C * logHeight q a := by
  exact ⟨variationConstant, local_variation_explicit hg⟩

end
end GRHPillars.Contour
