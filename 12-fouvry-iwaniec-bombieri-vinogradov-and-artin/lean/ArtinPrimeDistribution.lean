import Mathlib
import ArtinPrimeDistribution.HankelChecks
import ArtinPrimeDistribution.IndexSieve
import ArtinPrimeDistribution.NormObstructions
import ArtinPrimeDistribution.SignedTruncation
import ArtinPrimeDistribution.SplitFibres
import ArtinPrimeDistribution.TailTransfer
import ArtinPrimeDistribution.ResidueMass
import ArtinPrimeDistribution.Switching
import ArtinPrimeDistribution.Variational
import ArtinPrimeDistribution.BinaryBudget
import ArtinPrimeDistribution.Convolutions
import ArtinPrimeDistribution.FractionalPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution

/-- A compatible pair of restrictions is central and therefore has a singleton orbit. -/
theorem fixedConjugate {G A B : Type} [Group G] [Group A] [CommGroup B]
    (f : G →* A) (g : G →* B)
    (inj : Function.Injective fun x => (f x, g x))
    (x : G) (hx : f x = 1) (y : G) : y*x*y⁻¹ = x := by
  rw [SplitFibres.central f g inj x hx, mul_assoc, mul_inv_cancel, mul_one]

end ArtinPrimeDistribution
