import AlgebraicLifting.LogConcave.FacetPrisms

/-! First variation of ordinary volume by squeezing the added layer. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

namespace Facet

variable {D : Chamber n ρ} {e : FacetCoordinates n} {i : ρ} {h k : ρ → ℝ}
  (he : ∀ t y, D.L i (e (t,y)) = t)

variable [DecidableEq ρ]

theorem move_zero (h : ρ → ℝ) (i : ρ) : move h i 0 = h := by
  simp [move]

theorem eventually_move (hh : h ∈ D.C) (i : ρ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), move h i t ∈ D.C := by
  have hc : Continuous (move h i) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j; simp only [move_self]; fun_prop
    simp only [move_other hj]
    exact continuous_const
  exact hc.continuousAt.eventually (D.isOpen.mem_nhds ((move_zero h i).symm ▸ hh))

include he

theorem slope_bounds (hh : h ∈ D.C) {u : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ s : ℝ, |s| ≤ δ → ∀ j, j ≠ i → D.L j (e (h i+s,u)) ≤ h j)
    {t : ℝ} (ht : 0 < t) (htδ : t ≤ δ) (hm : move h i t ∈ D.C) :
    facetFactor e * ((1-t/δ)^n * volume.real (face D e i h)) ≤
      slope (fun r => volume.real (D.K (move h i r))) 0 t ∧
    slope (fun r => volume.real (D.K (move h i r))) 0 t ≤
      facetFactor e * ((1+t/δ)^n * volume.real (face D e i h)) := by
  have hc := compact he hh
  have ha := div_pos ht hδ
  have ha' := (div_le_one hδ).mpr htδ
  have hat := div_mul_cancel₀ t hδ.ne'
  have hh' := (D.body hh).compact
  have hm' := (D.body hm).compact
  have hl := lower he hu ha hat ha'
  have hU := upper he hu ha hat
  have hll := (prism_volume e (h i) ht.le (shiftedScale_compact hc u (1-t/δ) (t/δ))).1
  obtain ⟨huu,hfin⟩ := prism_volume e (h i) ht.le (shiftedScale_compact hc u (1+t/δ) (-(t/δ)))
  rw [shiftedScale_volume _ _ (sub_nonneg.mpr ha')] at hll
  rw [shiftedScale_volume _ _ (by positivity)] at huu
  rw [slope_def_field,sub_zero,move_zero,← measureReal_sdiff (move_mono D h i ht.le)
    hh'.measurableSet hm'.measure_ne_top,le_div_iff₀ ht,div_le_iff₀ ht,mul_comm _ t,mul_comm _ t,
    ← hll,← huu]
  exact ⟨measureReal_mono hl (measure_ne_top_of_subset Set.sdiff_subset hm'.measure_ne_top),
    measureReal_mono hU hfin⟩

variable [Fintype ρ]

/-- The coefficient is measured in the chosen facet coordinates. -/
theorem volume_derivative (hh : h ∈ D.C) :
    HasDerivWithinAt (fun t => volume.real (D.K (move h i t)))
      (facetFactor e * volume.real (face D e i h)) (Set.Ioi 0) 0 := by
  obtain ⟨u,δ,hδ,hu⟩ := clearance he hh
  rw [hasDerivWithinAt_iff_tendsto_slope,Set.sdiff_singleton_eq_self
    (show (0 : ℝ) ∉ Set.Ioi 0 by simp)]
  let B := fun a : ℝ => facetFactor e * (a^n * volume.real (face D e i h))
  have hl : Tendsto (fun t => B (1-t/δ)) (𝓝[>] 0)
      (𝓝 (facetFactor e * volume.real (face D e i h))) := by
    have hc : Continuous (fun t => B (1-t/δ)) := by unfold B; fun_prop
    simpa [B] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hr : Tendsto (fun t => B (1+t/δ)) (𝓝[>] 0)
      (𝓝 (facetFactor e * volume.real (face D e i h))) := by
    have hc : Continuous (fun t => B (1+t/δ)) := by unfold B; fun_prop
    simpa [B] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      B (1-t/δ) ≤ slope (fun r => volume.real (D.K (move h i r))) 0 t ∧
      slope (fun r => volume.real (D.K (move h i r))) 0 t ≤ B (1+t/δ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      (eventually_move hh i).filter_mono nhdsWithin_le_nhds] with t ht htδ hm
    exact slope_bounds he hh hδ hu ht (le_of_lt htδ) hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)

end Facet

end AlgebraicLifting.LogConcave
