module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

/-- The uniform multiplier version, parameterised by a proposed constant. -/
def EffectiveAbc (K e : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → a.Coprime b →
    (c:ℝ) ≤ K * (↑(UniqueFactorizationMonoid.radical (a*b*c : ℕ)) : ℝ) ^ (1+e)

def EffectiveAbcMax (M e : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → a.Coprime b →
    (c:ℝ) ≤ max M ((↑(UniqueFactorizationMonoid.radical (a*b*c : ℕ)) : ℝ) ^ (1+e))

def tow : ℕ → ℕ → ℕ
  | 0, t => t
  | j+1, t => 2 ^ tow j t

/-- Theorem A, equation (1.1). -/
def TheoremA : Prop :=
  ∀ e : ℝ, 0 < e → EffectiveAbcMax (tow 6 (10^15 * (1+⌈1/e⌉₊))) e

/-- An exact least-order formulation. Lists allow zeros. -/
def DicksonPillaiNiven : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    (3^k % 2^k + 3^k / 2^k ≤ 2^k ↔
      IsLeast {s : ℕ | ∀ n : ℕ, ∃ xs : List ℕ, xs.length ≤ s ∧ (xs.map (· ^ k)).sum = n}
        (2^k + 3^k / 2^k - 2))

def KubinaWunderlich : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 471600000 → 3^k % 2^k + 3^k / 2^k ≤ 2^k

def SmallPowers : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 5 →
    ∀ n : ℕ, ∃ xs : List ℕ, xs.length ≤ 2^k + 3^k / 2^k - 2 ∧ (xs.map (· ^ k)).sum = n

/-- Three marks X Y (x X - Y), evaluated at (3^n : 2^n m).
The archimedean and finite-place estimates used here are given in the report.
This is a specialization including those estimates, with constants depending on x and e. -/
def MarkedLineEstimate : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x → 0 < x → ∀ e : ℝ, 0 < e → ∃ C : ℝ,
    ∀ n m : ℕ, 0 < m → 0 < x*(3/2:ℝ)^n - m → x*(3/2:ℝ)^n - m < 1 →
    let D := ((minpoly ℚ x).natDegree:ℝ)
    let g := Real.log (Nat.gcd (3^n) m)
    D * (1-e) * (n*Real.log 3 - g) ≤
      C + D * (n*Real.log 3 - 2*g) + Real.log (x*(3/2:ℝ)^n - m)

end Iwm
