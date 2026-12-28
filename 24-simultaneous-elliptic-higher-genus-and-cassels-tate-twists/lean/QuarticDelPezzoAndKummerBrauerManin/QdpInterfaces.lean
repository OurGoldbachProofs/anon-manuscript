module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

/-- External counting data for a specified class of unramified rational primes.
The inputs are the logarithmic integral, the factor |G|/|C|, log discriminant,
absolute degree, and the actual set of primes in the window. -/
structure CountData where
  x : ℕ
  lower : 2 ≤ x
  ratio : ℝ
  positive : 0 < ratio
  logDisc : ℝ
  degree : ℕ
  primes : Finset ℕ
  prime : ∀ q ∈ primes, Nat.Prime q
  bound : ∀ q ∈ primes, q ≤ x

noncomputable def CountData.main (d : CountData) : ℝ :=
  ∫ t : ℝ in (2:ℝ)..(d.x:ℝ), (Real.log t)⁻¹

noncomputable def CountData.err (d : CountData) : ℝ :=
  Real.sqrt d.x * ((1 / (2 * Real.pi) + 3 / Real.log d.x) * d.logDisc +
    (Real.log d.x / (8 * Real.pi) + 1 / (4 * Real.pi) + 6 / Real.log d.x) * d.degree)

/-- Numerical conclusion of the unramified estimate in Corollary 1.2.
The interpretation of the data and the estimate are external. -/
def ChebotarevEstimate (d : CountData) : Prop :=
  |d.ratio * d.primes.card - d.main| ≤ d.err

end Qdp
