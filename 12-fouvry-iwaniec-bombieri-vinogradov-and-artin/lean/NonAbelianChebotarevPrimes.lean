import NonAbelianChebotarevPrimes.ChordMoments
import NonAbelianChebotarevPrimes.CyclotomicCounts
import NonAbelianChebotarevPrimes.DivisorTwists
import NonAbelianChebotarevPrimes.MellinBounds
import NonAbelianChebotarevPrimes.ProductMoments
import NonAbelianChebotarevPrimes.RayleighTransfer
import NonAbelianChebotarevPrimes.RoughSwitch
import NonAbelianChebotarevPrimes.SpectralWeights
import NonAbelianChebotarevPrimes.SquareProfiles
import NonAbelianChebotarevPrimes.TraceInputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes

theorem splitDoesNotSaturate :
    CyclotomicCounts.density 1 6 2 2 true * 2 ≠ 1 := by
  rw [CyclotomicCounts.splitThird]
  norm_num

theorem splitMargin (D S J : ℝ) (h : RoughSwitch.forwardBox D S J) :
    CyclotomicCounts.density 1 6 2 2 true * 2 * (D-S)-2*J < -(39/100) := by
  rw [CyclotomicCounts.splitThird]
  exact (RoughSwitch.shareBarrier D S J h).2

end NonAbelianChebotarevPrimes
