import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting.Window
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
end ClassGroupRedeiLifting.Window
