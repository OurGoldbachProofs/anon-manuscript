module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]

/-- No nonzero denominator of degree at most d annihilates d+B coefficients
of any shift. Trailing zero coefficients are allowed. -/
def Bounded (S : ℕ → K) (B : ℕ) : Prop :=
  ∀ (s d : ℕ) (q : Fin (d+1) → K), q ≠ 0 →
    ∃ i : ℕ, i < d+B ∧ ∑ j : Fin (d+1), S (s+i+j.val) * q j ≠ 0

/-- Coefficient at t^(-i-1) after multiplication by the given polynomial. -/
def coeff (S : ℕ → K) {n : ℕ} (q : Fin n → K) (i : ℕ) : K :=
  ∑ j, S (i+j.val) * q j

def Hankel (S : ℕ → K) (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => S (i.val+j.val)

def Gap (S : ℕ → K) (d w : ℕ) : Prop :=
  ∀ a : ℕ, a < w → (Hankel S (d+a+1)).det = 0

def Bad (S : ℕ → K) (d w : ℕ) : Prop :=
  ∃ q : Fin (d+1) → K, q ≠ 0 ∧ ∀ i < d+w, coeff S q i = 0

end Plw
