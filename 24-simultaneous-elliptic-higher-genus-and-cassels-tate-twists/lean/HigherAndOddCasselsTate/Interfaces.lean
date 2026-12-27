import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherAndOddCasselsTate.Window
noncomputable section
def height (N X : ℕ) := Real.log (2 * (N:ℝ) * X)

def primes (N : ℕ) (C : ℕ → Prop) (x : ℕ) := by
  classical
  exact (Finset.range (x+1)).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ C q)

def interval (N : ℕ) (C : ℕ → Prop) (X : ℕ) :=
  primes N C (2*X) \ primes N C X

def theta (N : ℕ) (C : ℕ → Prop) (x : ℕ) := ∑ q ∈ primes N C x, Real.log (q : ℝ)

/-- Normalized endpoint estimate after deleting prime powers and exclusions. -/
def Endpoints (N n X : ℕ) (δ : ℝ) (C : ℕ → Prop) :=
  ∀ t : ℕ, t = X ∨ t = 2*X →
    |theta N C t / δ - (t:ℝ)| ≤ 100 * n * √(X:ℝ) * height N X ^ 2

end
end HigherAndOddCasselsTate.Window

namespace HigherAndOddCasselsTate

/-- Local signs and the algebraic parity identity, expressed in integers. -/
structure Signs (ι : Type) [Fintype ι] where
  localSign : ι → ℤ
  unitSign : ∀ i, localSign i = 1 ∨ localSign i = -1
  rank : ℕ
  parity : (-1 : ℤ)^rank = ∏ i, localSign i

/-- The common numerical Kummer and image identities for the first two
successive descent pairings. The first space includes the global points. -/
structure Layers (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  first : LinearMap.BilinForm K V
  second : LinearMap.BilinForm K W
  tors : ℕ
  rank : ℕ
  dimOne : ℕ
  dimTwo : ℕ
  dimThree : ℕ
  kummer : Module.finrank K V = tors + rank + dimOne
  imageOne : Module.finrank K (LinearMap.ker first) = tors + rank + dimTwo
  sourceTwo : Module.finrank K W = Module.finrank K (LinearMap.ker first)
  imageTwo : Module.finrank K (LinearMap.ker second) = tors + rank + dimThree

/-- A biadditive finite-primary pairing, with values in any additive group. -/
structure Perfect (G D : Type) [AddCommGroup G] [AddCommGroup D] where
  pair : G →+ G →+ D
  alt : ∀ x, pair x x = 0
  separates : ∀ x, (∀ y, pair x y = 0) → x = 0

end HigherAndOddCasselsTate
