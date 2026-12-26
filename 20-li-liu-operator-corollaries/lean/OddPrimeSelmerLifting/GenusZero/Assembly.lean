import OddPrimeSelmerLifting.GenusZero.OldPlaces
import OddPrimeSelmerLifting.GenusZero.TwoDescent
import OddPrimeSelmerLifting.GenusZero.LocalPairing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

open Finset

/-- Compile equality of old square-class data into a single index.
No regularity assumption on the local functions is needed at 2 or ℓ. -/
theorem old_ratio {I D : Type} {T : Finset I}
    (data : ℕ → I → D) (localIndex : I → D → ℤ)
    (c d : ℕ → ℕ) (u : ℕ) (S : ℕ → Prop)
    (sum : ∀ p, S p → CasselsRatio (c p) (d p) 0 0 u T
      (fun i => localIndex i (data p i))) {p q : ℕ} (hp : S p) (hq : S q)
    (same : ∀ i ∈ T, data p i = data q i) :
    (c p : ℤ)-d p = (c q : ℤ)-d q := by
  rw [sum p hp, sum q hq]
  exact congrArg _ (sum_congr rfl (fun i h => congrArg (localIndex i) (same i h)))

/-- Bound the odd descent by the dimension of the character part of
the unit group, the class group, and the permitted valuation columns.
The *sign* of the ratio determines which side has to be zero. -/
theorem odd_descent {c d f rank sha phiSha r u cl columns : ℕ} {w : ℤ}
    (upper : d ≤ u+cl+columns) (noClass : cl = 0) (none : columns = 0)
    (hr : r ≤ 1)
    (eq : (c : ℤ)-d = r-2*(u : ℤ))
    (ct : CasselsTate c d 0 0 0 f) (kum : Kummer 0 f rank sha phiSha)
    (par : r = 1 → FiniteShaParity sha) (sign : SignLaw 0 0 c d w) :
    d = u ∧ c+u = r ∧ f = r ∧ rank = r ∧ sha = 0 ∧ phiSha = 0 ∧ w = (-1 : ℤ)^r := by
  exact ⟨by omega, by omega, by simpa using minimal_rank ct kum par sign hr (by omega)⟩

/-- The binary class can force rank zero even when the odd primary
Tate--Shafarevich group is nontrivial. -/
theorem two_vs_odd {f₂ s₂ f s rank phiSha : ℕ}
    (low : f₂ ≤ 1) (even : f₂ % 2 = 0) (two : f₂ = rank+s₂)
    (ct : CasselsTate 1 1 0 0 0 f) (odd : Kummer 0 f rank s phiSha) :
    rank = 0 ∧ s₂ = 0 ∧ f = 2 ∧ s = 2 := by
  have := full_small ct (by decide)
  unfold Kummer at odd
  omega

end OddPrimeSelmerLifting.GenusZero
