import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def NonCommutativeOrderControlInput {α : Type}
    (varDim baseDeg : α → ℕ)
    (orderControlled : α → ℕ → ℕ → Prop) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ b p₀ : ℕ, 1 ≤ b ∧
      (∀ p : ℕ, Nat.Prime p → p₀ < p → b.factorization p = 0) ∧
      ∀ X : α, varDim X = s → baseDeg X ≤ d →
        ∀ p : ℕ, Nat.Prime p → orderControlled X p (b.factorization p)

section
variable {α : Type}
    (varDim baseDeg : α → ℕ)
    (orderControlled : α → ℕ → ℕ → Prop)

/- Theorem M2 (Wave 13D §5, eqs. `(12)-(14)`): for large primes `p > p₀`, hyperspecial
pro-`p` root subgroups `X_{ij}(z) X_{jk}(1) = z E_{ik}` generate the full maximal order
with zero error (`c_p = 0`); for bounded primes `p ≤ p₀`, congruence depth `r₀ = 2 + v_p(B!)`
and `p`-adic `exp(log(x)/B!)^{B!} = x` together with Burnside/CRT give a uniform
determinant exponent `c_p` across the finite M1 model table. -/
variable (largePrimeZeroError : ∀ s d : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ p₀ : ℕ, ∀ X : α, varDim X = s → baseDeg X ≤ d →
      ∀ p : ℕ, Nat.Prime p → p₀ < p → orderControlled X p 0)
variable (smallPrimeBoundedExp : ∀ s d p₀ : ℕ, 1 ≤ s → 1 ≤ d →
    ∃ cFun : ℕ → ℕ, ∀ X : α, varDim X = s → baseDeg X ≤ d →
      ∀ p : ℕ, Nat.Prime p → p ≤ p₀ → orderControlled X p (cFun p))
include largePrimeZeroError smallPrimeBoundedExp

-- Specialize the shared predicate to the displayed order-control evaluators.
local notation "NonCommutativeOrderControlInput" =>
  _root_.NonCommutativeOrderControlInput varDim baseDeg orderControlled

theorem proved_NonCommutativeOrderControlInput : NonCommutativeOrderControlInput := by sorry

end
