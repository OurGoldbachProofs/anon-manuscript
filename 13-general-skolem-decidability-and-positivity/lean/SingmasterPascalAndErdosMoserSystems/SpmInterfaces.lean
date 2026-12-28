module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Theorem 1.3, only the two-point conclusion in the left half.
The quantifier over finite subsets avoids any choice of a bounding box. -/
noncomputable def MRSTTBulkBound : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 1 < t →
    ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, x.1.choose x.2 = t ∧ 2*x.2 ≤ x.1 ∧
      Real.exp ((Real.log x.1) ^ ((2 : ℝ)/3 + e)) ≤ x.2) → S.card ≤ 2

noncomputable def towerTwo : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => 2 ^ towerTwo j x

/-- Theorem A, epsilon = 1/6, with the large-value branch raised to power 6. -/
noncomputable def EffectiveAbcMax : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c →
    c ≤ towerTwo 6 (10^15*7) ∨
      c^6 ≤ (UniqueFactorizationMonoid.radical (a*b*c))^7

/-- Theorem B for the integral form Z times the degree-l homogenization
of 8(X)_l + l!, at (m:1), with eta = 1/4. Constants depend on l. -/
noncomputable def BinaryHeightInput : Prop :=
  ∀ l : ℕ, 3 ≤ l →
    (∀ z : ℂ, (Polynomial.C 8 * descPochhammer ℂ l +
      Polynomial.C (l.factorial : ℂ)).eval z = 0 →
        (Polynomial.C 8 * descPochhammer ℂ l +
          Polynomial.C (l.factorial : ℂ)).derivative.eval z ≠ 0) →
    ∃ C : ℕ, ∀ m : ℕ, l ≤ m → m^(4*l-5) ≤ C *
      UniqueFactorizationMonoid.radical (8*m.descFactorial l + l.factorial)^4

/-- Marked-curve height estimate after comparison to the affine coordinates.
The geometric construction and the finite exceptional set enter here. -/
noncomputable def PairHeightInput : Prop :=
  ∀ k l : ℕ, 3 ≤ k → k < l →
    ∃ a b : ℝ, 0 < a ∧ ∀ n m : ℕ, 2*k ≤ n → 2*l ≤ m →
      n.choose k = m.choose l → a * Real.log (m : ℝ) ≤ b

end Spm
