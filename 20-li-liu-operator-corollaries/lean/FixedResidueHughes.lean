import FixedResidueHughes.CuspDispersion
import FixedResidueHughes.DualBox
import FixedResidueHughes.TwoRings
import FixedResidueHughes.IncidenceShift
import FixedResidueHughes.FreeMultiplier
import FixedResidueHughes.RoughRefinement
import FixedResidueHughes.SplitLevel
import FixedResidueHughes.SplitDeterminants
import FixedResidueHughes.DualSchedules
import FixedResidueHughes.IteratedShort
import FixedResidueHughes.IteratedLong
import FixedResidueHughes.JointCritical
import FixedResidueHughes.ReturnLattice
import FixedResidueHughes.ReciprocalRanges
import FixedResidueHughes.MeshVolumes
import FixedResidueHughes.EdgeRanges
import FixedResidueHughes.PlaneRanges
import FixedResidueHughes.PlaneJunction
import FixedResidueHughes.PlaneDispersion
import FixedResidueHughes.AverageLemmas
import FixedResidueHughes.JoinedDispersion
import FixedResidueHughes.ShiftFrontier
import FixedResidueHughes.SquareSlopes
import FixedResidueHughes.CycleBalance
import FixedResidueHughes.CubicDual
import FixedResidueHughes.SieveBoxes
import FixedResidueHughes.LocalProducts
import FixedResidueHughes.ThirdShift
import FixedResidueHughes.HarmanRanges
import FixedResidueHughes.SquareAveraging
import FixedResidueHughes.DualLattice
import FixedResidueHughes.SignedDispersion
import FixedResidueHughes.Lattice
import FixedResidueHughes.Levels
import FixedResidueHughes.LocalCycles
import FixedResidueHughes.CycleCounting
import FixedResidueHughes.SquareTriple
import FixedResidueHughes.CharacterEnergy
import FixedResidueHughes.Exponents
import FixedResidueHughes.Kloosterman
import FixedResidueHughes.LargeShift
import FixedResidueHughes.Factored
import FixedResidueHughes.QuotientMoments
import FixedResidueHughes.SquarePowers
import FixedResidueHughes.Pareto

namespace FixedResidueHughes

/-- Simultaneous choice of an order for the ratio estimate and the two cutoffs
for the dispersion argument, with all the strict margins left visible. -/
theorem commonSchedule (δ β κ : ℚ) (hβ : 0 < β) (hk : κ < 1) :
    (δ < 1/180 ∧ β < κ) ↔
    ∃ (k : ℕ) (t ω γ : ℚ), 0 < k ∧ 2*δ < t ∧
      2*(k:ℚ)*δ < 2/3-t-(1/2+δ)*(1+1/(k:ℚ)) ∧ feasible β κ ω γ := by
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨t,ht,_,hu,_⟩ := factoredSchedule δ h
    obtain ⟨ω,γ,hf⟩ := (rateProjection β κ).mpr ⟨hβ,h',hk⟩
    exact ⟨7,t,ω,γ,by decide,ht,by norm_num; linarith,hf⟩
  rintro ⟨k,t,ω,γ,hp,ht,hu,hf⟩
  refine ⟨?_,((rateProjection β κ).mp ⟨ω,γ,hf⟩).2.1⟩
  by_contra! hh
  have hb := bestOrder k hp
  have kp : (0 : ℚ) < k := by exact_mod_cast hp
  unfold surplus at hb
  linarith only [ht,hu,hb,hh,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(k:ℚ) by positivity),
    mul_le_mul_of_nonneg_right (add_le_add_right hh (1/2))
      (show 0 ≤ 1+1/(k:ℚ) by positivity)]

end FixedResidueHughes
