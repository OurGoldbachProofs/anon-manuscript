module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

variable {V U : Type}

/-- A triangle and all its subfaces are present precisely through positive
triangle weights. Permutation invariance makes the rule independent of order. -/
def TriangleWeights (T : V → V → V → ℕ) : Prop :=
  (∀ x y z, T x y z = T y x z) ∧ (∀ x y z, T x y z = T x z y) ∧
  (∀ x y, T x x y = 0) ∧ (∀ x, ∃ y z, 0 < T x y z)

def edge [Fintype V] (T : V → V → V → ℕ) (x y : V) : ℕ := ∑ z, T x y z

/-- A labelled copy of the entire link, including the edge weights. -/
def LinkChart [Fintype V] (T : V → V → V → ℕ) (x : V)
    (A : U → U → ℕ) (e : U → V) : Prop :=
  (∀ i j, e i = e j → i = j) ∧
  (∀ y, 0 < edge T x y ↔ ∃ i, e i = y) ∧
  (∀ i j, T x (e i) (e j) = A i j)

variable [Fintype V]

def mass (d : V → ℕ) (f : V → ℝ) : ℝ := ∑ i, d i * f i

def volume (d : V → ℕ) (f : V → ℝ) : ℝ := ∑ i, d i * (f i)^2

def act (A : V → V → ℕ) (f : V → ℝ) (i : V) : ℝ := ∑ j, A i j * f j

def form (A : V → V → ℕ) (f : V → ℝ) : ℝ := ∑ i, f i * act A f i

/-- Sharp Rayleigh upper bound for the normalized adjacency, together with
a nonzero, centered eigenvector attaining it. -/
def ExactSecond (A : V → V → ℕ) (d : V → ℕ) (q : ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, 0 < d i ∧ ∑ j, A i j = d i) ∧
  (∀ f : V → ℝ, mass d f = 0 → form A f ≤ q * volume d f) ∧
  ∃ f : V → ℝ, (∃ i, f i ≠ 0) ∧ mass d f = 0 ∧
    ∀ i, act A f i = q * d i * f i

theorem unitBound (A : V → V → ℕ) (d : V → ℕ)
    (sym : ∀ i j, A i j = A j i) (deg : ∀ i, ∑ j, A i j = d i)
    (f : V → ℝ) : form A f ≤ 1 * volume d f := by
  have diag : ∑ i, ∑ j, (A i j : ℝ) * f i ^ 2 = volume d f := by
    simp_rw [← Finset.sum_mul, ← Nat.cast_sum, deg]
    rfl
  have other : ∑ i, ∑ j, (A i j : ℝ) * f j ^ 2 = volume d f := by
    rw [Finset.sum_comm, ← diag]
    exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => by rw [sym j i]
  have h : 2 * form A f ≤ volume d f + volume d f := by
    unfold form act
    conv_rhs => lhs; rw [← diag]
    conv_rhs => rhs; rw [← other]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (A i j)) (sq_nonneg (f i - f j))]
  linarith only [h]

def scatter (x y z : ℝ) : ℝ := (x-y)^2 + (x-z)^2 + (y-z)^2

theorem scatter_nonneg (x y z : ℝ) : 0 ≤ scatter x y z := by
  unfold scatter
  positivity

end

end LorentzianMatroidExpansion.Sharp
