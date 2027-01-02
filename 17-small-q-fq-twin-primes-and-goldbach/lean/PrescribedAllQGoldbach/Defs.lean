module
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

@[expose] public section
namespace PrescribedAllQGoldbach
noncomputable section

variable {K : Type} [Field K] [Fintype K]
local notation "R" => Polynomial K

structure Datum (K : Type) [Field K] [Fintype K] where
  n : ℕ
  a : ℕ
  slope : Kˣ
  H : Polynomial K
  Q : Polynomial K
  r : Polynomial K
  top : Fin a → K
  large : 1 < n
  nz : H ≠ 0
  deg : H.natDegree ≤ n
  lead : H.coeff n = 1 - slope.val
  monic : Q.Monic
  room : a + Q.natDegree ≤ n
  units : IsCoprime Q (r * (Polynomial.C slope.val * r + H))
  binary : Fintype.card K = 2 → Polynomial.X * (Polynomial.X + 1) ∣ H

def lengthD (A : Datum K) := A.a + A.Q.natDegree

def count (A : Datum K) : ℕ :=
  Set.ncard {X : R | X.Monic ∧ X.natDegree = A.n ∧ Irreducible X ∧
    Irreducible (Polynomial.C A.slope.val * X + A.H) ∧ A.Q ∣ X - A.r ∧
    ∀ i : Fin A.a, X.coeff (A.n-1-i.val) = A.top i}

def localV (H P : R) : ℝ := by
  classical
  exact 1 - (if P ∣ H then (1:ℝ) else 2) / (Fintype.card K : ℝ)^P.natDegree

def series (H : R) : ℝ :=
  ∏' P : {P : R // P.Monic ∧ Irreducible P},
    localV H P.val / (1 - 1 / (Fintype.card K : ℝ)^P.val.natDegree)^2

def prediction (A : Datum K) : ℝ := by
  classical
  exact (Fintype.card K : ℝ)^(A.n-lengthD A) * series A.H /
    (∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors A.Q).toFinset, localV A.H P) / (A.n:ℝ)^2

def ratio (A : Datum K) : ℝ := count A / prediction A

def sublinear (s : ℕ → Datum K) : Prop :=
  (∀ N : ℕ, ∀ᶠ i in Filter.atTop, N ≤ (s i).n) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Filter.atTop, (lengthD (s i) : ℝ) ≤ ε * (s i).n

def price : ℝ := 397333503283433615 / 10^18

def smallChar (K : Type) [Field K] : Prop := ringChar K = 2 ∨ ringChar K = 3

end
end PrescribedAllQGoldbach
