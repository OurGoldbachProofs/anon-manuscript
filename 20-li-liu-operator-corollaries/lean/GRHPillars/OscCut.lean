module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.SharpSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open Set MeasureTheory

/-- When the shift crosses an endpoint of the frequency interval, exactly
one of the two translated values survives the cut. -/
theorem high_variation_point {A : ℝ → ℂ} {T d M : ℝ} (hm : ∀ t, ‖A t‖ ≤ M)
    (hM : 0 ≤ M) (hT : 1 ≤ T) (hd : 0 < d) (hd' : d ≤ 1) (t : ℝ) :
    let B := A - (Icc (-T) T).indicator A
    ‖B t - B (t+d)‖ ≤ ‖A t - A (t+d)‖ +
      (Icc (-T-d) (-T)).indicator (fun _ => M) t +
      (Icc (T-d) T).indicator (fun _ => M) t := by
  intro B
  have hL : 0 ≤ (Icc (-T-d) (-T)).indicator (fun _ => M) t :=
    indicator_nonneg (fun _ _ => hM) t
  have hR : 0 ≤ (Icc (T-d) T).indicator (fun _ => M) t :=
    indicator_nonneg (fun _ _ => hM) t
  simp only [B, Pi.sub_apply]
  by_cases ht : t ∈ Icc (-T) T
  · rw [indicator_of_mem ht, sub_self]
    by_cases hu : t+d ∈ Icc (-T) T
    · rw [indicator_of_mem hu, sub_self, sub_self, norm_zero]
      positivity
    have hr : t ∈ Icc (T-d) T := by
      refine ⟨?_, ht.2⟩
      by_contra! h
      exact hu ⟨by linarith [ht.1], by linarith⟩
    have hl : t ∉ Icc (-T-d) (-T) := fun h => by linarith [hr.1, h.2]
    rw [indicator_of_notMem hu, sub_zero, zero_sub, norm_neg, indicator_of_mem hr,
      indicator_of_notMem hl, add_zero]
    exact (hm _).trans (le_add_of_nonneg_left (norm_nonneg _))
  · rw [indicator_of_notMem ht, sub_zero]
    by_cases hu : t+d ∈ Icc (-T) T
    · have hl : t ∈ Icc (-T-d) (-T) := by
        refine ⟨by linarith [hu.1], ?_⟩
        by_contra! h
        exact ht ⟨by linarith, by linarith [hu.2]⟩
      rw [indicator_of_mem hu, sub_self, sub_zero, indicator_of_mem hl]
      exact (hm _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_add_of_nonneg_right hR))
    rw [indicator_of_notMem hu, sub_zero]
    exact (le_add_of_nonneg_right hL).trans (le_add_of_nonneg_right hR)

/-- Removing the central band adds at most two boundary intervals, each of
length d, to the integral controlling the translated difference. -/
theorem high_variation {A : ℝ → ℂ} {T d M : ℝ}
    (hi : Integrable A) (hm : ∀ t, ‖A t‖ ≤ M) (hM : 0 ≤ M) (hT : 1 ≤ T)
    (hd : 0 < d) (hd' : d ≤ 1) :
    let B := A - (Set.Icc (-T) T).indicator A
    (∫ t : ℝ, ‖B t - B (t+d)‖) ≤ (∫ t : ℝ, ‖A t - A (t+d)‖) + 2 * M := by
  intro B
  have hb : Integrable B := hi.sub (hi.indicator measurableSet_Icc)
  have ha := (hi.sub (hi.comp_add_right d)).norm
  have hw (a : ℝ) : Integrable ((Icc (a-d) a).indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by
      rw [Real.volume_Icc]; finiteness))
  have hmass (a : ℝ) : (∫ t : ℝ, (Icc (a-d) a).indicator (fun _ => M) t) = d*M := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      show a-(a-d) = d by ring, max_eq_left hd.le, smul_eq_mul]
  refine (integral_mono (hb.sub (hb.comp_add_right d)).norm
    ((ha.add (hw (-T))).add (hw T)) (high_variation_point hm hM hT hd hd')).trans ?_
  rw [integral_add' (ha.add (hw (-T))) (hw T), integral_add' ha (hw (-T)),
    hmass (-T), hmass T]
  simp only [Pi.sub_apply]
  linarith [mul_le_mul_of_nonneg_right hd' hM]

end
end GRHPillars.Sharp
