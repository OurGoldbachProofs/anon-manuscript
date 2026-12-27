import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace IntegerSumProductAdelicSystems

-- Positive primitive pairs, one joint truncated count, and a rational exceptional equation.
def TruncatedMarkedLines (k : ℕ) (P : MvPolynomial (Fin k) ℚ) : Prop :=
  P ≠ 0 ∧ ∀ x y : Fin k → ℕ,
    (∀ i, 0 < x i ∧ 0 < y i ∧ x i ≠ y i ∧ Nat.Coprime (x i) (y i)) →
    MvPolynomial.eval (fun i => (x i : ℚ) / y i) P ≠ 0 →
    (∏ i, max (x i) (y i)) ^ (k-1) ≤
      ((∏ i, x i * y i * Nat.dist (x i) (y i)).primeFactors.prod id) ^ k

def EffectiveAbc (q K : ℕ) : Prop :=
  0 < q ∧ ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    (a+b) ^ q ≤ K * ((a*b*(a+b)).primeFactors.prod id) ^ (q+1)

-- A two-coordinate specialization with the same finite-rank group in both slots.
def UnitEquationBound (F : Type) [Field F] (G : Subgroup Fˣ) (C : ℕ) : Prop :=
  ∀ a b : F, a ≠ 0 → b ≠ 0 → ∀ S : Finset (Fˣ × Fˣ),
    (∀ u ∈ S, u.1 ∈ G ∧ u.2 ∈ G ∧ a * (u.1 : F) + b * (u.2 : F) = 1) →
      S.card ≤ C

noncomputable def towerTwo : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => 2 ^ towerTwo j x

-- The explicit three-set statement, kept separate from the marked-line input.
def ThreeSetsBound : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F] [DecidableEq F],
    Module.finrank ℚ F ≤ d → ∀ (A B C : Finset F) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
      A.card ≤ N → B.card ≤ N → C.card ≤ N →
      towerTwo 9 (10^9 * (m+1)^2 + d) ≤ N →
      (A.card * B.card : ℝ) * (N : ℝ) ^ (-(1 / (m+1) : ℝ)) <
        (Finset.image₂ (· + ·) A B).card ∨
      (A.card * C.card : ℝ) * (N : ℝ) ^ (-(1 / (m+1) : ℝ)) <
        (Finset.image₂ (· * ·) A C).card

end IntegerSumProductAdelicSystems
