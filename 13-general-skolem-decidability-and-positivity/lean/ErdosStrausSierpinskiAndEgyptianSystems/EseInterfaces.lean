module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

namespace Inputs

/-- The finite domain excludes n=1. -/
def bad (k n : ℕ) : Prop :=
  ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ k*x*y*z = n*(x*y+x*z+y*z)

noncomputable def count (N : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact ((Finset.Icc 2 N).filter P).card

noncomputable def losses (k N : ℕ) : ℝ := count N (bad k)

noncomputable def scale (N : ℕ) (u : ℝ) : ℝ := N * Real.exp (-u)

noncomputable def pwRate (k N : ℕ) : ℝ :=
  ((Real.log N)^2 / (Nat.totient k : ℝ)) ^ ((1:ℝ)/3)

noncomputable def cubicRate (k N : ℕ) : ℝ :=
  ((Real.log N)^3 / (k : ℝ)) ^ ((1:ℝ)/4)

noncomputable def threeQuarters (N : ℕ) : ℝ :=
  Real.log N ^ ((3:ℝ)/4)

/-- Fixed-numerator estimate with an unspecified multiplicative constant. -/
def Vaughan (k : ℕ) : Prop :=
  ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    losses k N ≤ A * scale N (c * Real.log N ^ ((2:ℝ)/3))

/-- Theorem 1.3, restricted to 2 ≤ n ≤ N. -/
def PomeranceWeingartner : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ, 4 ≤ k → 2 ≤ N → (k:ℝ) ≤ (Real.log N)^2 →
    losses k N ≤ scale N (C * pwRate k N)

/-- The threshold is stored symbolically to avoid expanding the numeral. -/
def tower (j : ℕ) : ℕ := 2^(2^j)

/-- Theorem 1.1 in the December revision. -/
def Trybushnyi : Prop :=
  ∀ k N : ℕ, tower 77 ≤ N → 4 ≤ k → (k:ℝ) ≤ (Real.log N)^3 / 2^72 →
    losses k N ≤ scale N (cubicRate k N / 220)

def FourRefinement : Prop :=
  ∀ N : ℕ, tower 77 ≤ N → losses 4 N ≤ scale N (threeQuarters N / 311)

def dyadic (N p : ℕ) : Prop :=
  Nat.Prime p ∧ N < 2*p ∧ p % 840 = 1

def missed (B p : ℕ) : Prop :=
  ¬ ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ 0 < t ∧ 4*a*b*t-1 ≤ B ∧ 4*a*b*t-1 ∣ p*t+a

noncomputable def cutoff (κ : ℝ) (N : ℕ) : ℕ :=
  ⌊Real.exp (κ * Real.log N ^ ((1:ℝ)/4))⌋₊

/-- Upper half of the GRH-based prime transfer, for one progression. -/
def Murakami : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ κ : ℝ, 0 < κ → κ ≤ K →
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
      (count N (fun p => dyadic N p ∧ missed (cutoff κ N) p) : ℝ) ≤
        scale N (c * threeQuarters N)

end Inputs

end Ese
