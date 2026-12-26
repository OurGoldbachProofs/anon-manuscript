import OddPrimeSelmerLifting.Descent
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

namespace Local

/-- A Tate code (symbol, component count or polygon length, split flag).
Symbols 0 to 8 are good, multiplicative, II, III, IV, I*, IV*, III*, II*.
The validity predicate excludes all other codes. -/
abbrev Fiber := ℕ × ℕ × Bool

def valid (s : Fiber) : Prop :=
  s.1 ≤ 8 ∧ (s.1 = 1 → 0 < s.2.1) ∧
    (s.1 = 5 → s.2.1 = 1 ∨ s.2.1 = 2 ∨ s.2.1 = 4)

def component (s : Fiber) : ℕ :=
  if s.1 = 1 then
    if s.2.2 then s.2.1 else if s.2.1 % 2 = 0 then 2 else 1
  else if s.1 = 5 then s.2.1
  else if s.1 = 3 ∨ s.1 = 7 then 2
  else if (s.1 = 4 ∨ s.1 = 6) ∧ s.2.2 then 3 else 1

def term (ℓ : ℕ) (s : Fiber) : ℕ :=
  if s.1 = 1 ∧ s.2.2 then s.2.1.factorization ℓ
  else if (s.1 = 4 ∨ s.1 = 6) ∧ s.2.2 ∧ ℓ = 3 then 1 else 0

theorem one_two_four {ℓ n : ℕ} (odd : 3 ≤ ℓ) (h : n = 1 ∨ n = 2 ∨ n = 4) :
    n.factorization ℓ = 0 := by
  rcases h with rfl | rfl | rfl
  · simp
  · exact Nat.factorization_eq_zero_of_lt (by omega)
  · rw [show 4 = (2:ℕ)^2 by decide, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_lt (by omega : 2 < ℓ), smul_zero]

theorem table {ℓ : ℕ} (odd : 3 ≤ ℓ) (s : Fiber) (ok : valid s) :
    (component s).factorization ℓ = term ℓ s := by
  have three : Nat.factorization 3 ℓ = if ℓ = 3 then 1 else 0 := by
    by_cases e : ℓ = 3
    · subst ℓ
      simp [Nat.prime_three.factorization]
    · rw [ite_eq_right e]
      exact Nat.factorization_eq_zero_of_lt (by omega)
  have h := ok.2.2
  have h₁ : (1:ℕ).factorization ℓ = 0 := one_two_four odd (by omega)
  have h₂ : (2:ℕ).factorization ℓ = 0 := one_two_four odd (by omega)
  by_cases e : s.1 = 5
  · simp [component, term, e, one_two_four odd (h e)]
  unfold component term
  split_ifs at three ⊢ <;> first | rfl | omega | (exfalso; tauto)

/-- Logarithm of the finite cokernel/kernel ratio. -/
def index (ℓ q : ℕ) (s t : Fiber) (differential : ℕ) : ℤ :=
  (term ℓ t : ℤ) - term ℓ s + if q = ℓ then (differential : ℤ) else 0

theorem index_eq {ℓ q u : ℕ} {s t : Fiber} (odd : 3 ≤ ℓ) (a : valid s) (b : valid t) :
    index ℓ q s t u =
      ((component t).factorization ℓ : ℤ) - (component s).factorization ℓ +
        if q = ℓ then (u : ℤ) else 0 := by rw [index, table odd _ a, table odd _ b]

theorem duality (ℓ q : ℕ) (s t : Fiber) (u v : ℕ) (diff : u+v = 1) :
    index ℓ q s t u + index ℓ q t s v = if q = ℓ then 1 else 0 := by
  unfold index
  split <;> omega

theorem fresh_zero {i j h x y : ℕ}
    (euler : h = i+j) (ram : i = 0 ∧ j = 0) (perp : x+y = h) :
    h = 0 ∧ x = 0 ∧ y = 0 := by omega

theorem wild_images {x y i j h : ℕ} {r : ℤ}
    (euler : h = i+j+1) (perp : x+y = h) (ratio : (x : ℤ) - i = r) :
    (y : ℤ) - j = 1-r ∧ - (i : ℤ) ≤ r ∧ r ≤ j+1 := by omega

end Local

end OddPrimeSelmerLifting.GenusZero
