module

/- Extended the GRHClassical suite (Apache-2.0) with the character and counting results. -/

public import GRHPillars.ArCentre
public import GRHPillars.PrimeEstimates
public import GRHPillars.Mobius
public import GRHPillars.Lindelof
public import GRHPillars.OneValue
public import GRHPillars.PiLi
public import GRHPillars.GridEndpoint
public import GRHPillars.SeriesAudit

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars

/-- The interval and the two ordered Möbius tails share one constant. -/
theorem proved_ShortDivisorAnalyticInputTendsto (hg : PrimitiveGRH) (σ : ℝ)
    (hσ : 0 < σ) (hσ' : σ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ShortDivisorAnalyticInputTendsto C σ := by
  obtain ⟨D,hD,h⟩ := moment_tail hg σ hσ hσ'
  refine ⟨max (8*psiConstant) D,lt_max_of_lt_right hD,?_,?_⟩
  · intro N q c l u hN hq hqN hc hlu hu
    exact (proved_psi_interval hg N q c l u hN hq hqN hc hlu hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.sqrt_nonneg _)) (sq_nonneg _))
  · intro j Y hj hY
    obtain ⟨t,ht,hb⟩ := h j Y hj hY
    exact ⟨t,ht,hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem proved_ShortDivisorAnalyticInputCorrected (hg : PrimitiveGRH) (σ : ℝ)
    (hσ : 0 < σ) (hσ' : σ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ShortDivisorAnalyticInputCorrected C σ :=
  proved_ShortDivisorAnalyticInputTendsto hg σ hσ hσ'

end GRHPillars
