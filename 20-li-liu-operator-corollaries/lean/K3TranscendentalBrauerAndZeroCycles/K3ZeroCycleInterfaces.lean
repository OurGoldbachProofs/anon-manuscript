import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles

namespace Quartic

abbrev Coeff := Fin 4 → ℚ

def diagonal {K : Type*} [Field K] [Algebra ℚ K] (a : Coeff) (x : Fin 4 → K) : K :=
  ∑ i, algebraMap ℚ K (a i) * x i ^ 4

def Equivalent (a b : Coeff) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → ℚˣ) (c : ℚˣ),
    ∀ i, a (σ i) = c.val * b i * (u i).val ^ 4

def Exceptional (a : Coeff) : Prop :=
  Equivalent a ![1,1,2,-2] ∨ Equivalent a ![1,1,8,-8]

/-- Gvirtz–Skorobogatov, main theorem and supplement over the rationals.
B models the two-primary part modulo constants and A the algebraic image. -/
def Comparison (a : Coeff) {B : Type*} [AddCommGroup B] (A : AddSubgroup B) : Prop :=
  (¬ Exceptional a → A = ⊤) ∧
  (Exceptional a → ∃ e : B ≃+ ZMod 8, ∀ x, x ∈ A ↔ ∃ y : ZMod 8, e x = 2 • y)

end Quartic

namespace Window

def primes (t : ℕ) : Finset ℕ := (Finset.range (t+1)).filter Nat.Prime

def theta (t : ℕ) : ℝ := ∑ p ∈ primes t, Real.log p

def error (X : ℕ) : ℝ := 384 * Real.sqrt X * Real.log (2 * (X : ℝ)) ^ 2

/-- Endpoint estimate for the ordinary prime theta function on a short interval. -/
def Endpoints (X H : ℕ) : Prop :=
  ∀ t : ℕ, t = X ∨ t = X+H → |theta t - (t : ℝ)| ≤ error X

end Window

end K3TranscendentalBrauerAndZeroCycles
end
