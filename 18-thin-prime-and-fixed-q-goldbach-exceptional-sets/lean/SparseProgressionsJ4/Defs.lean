module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4
noncomputable section

-- The summation coordinate is minus the first residue.
def hit (q h x : ℕ) : ℝ :=
  if x.Coprime q ∧ (x+h).Coprime q then 1 else 0

def rows (q h : ℕ) : ℝ := ∑ x ∈ Finset.range q, hit q h x

def scale (q h : ℕ) : ℝ := ((q : ℝ) / q.totient)^2 * rows q h / q

def factor (p h : ℕ) : ℝ :=
  if p ∣ h then (p : ℝ) / (p-1) else 1 - 1 / ((p : ℝ)-1)^2

def rate (v : ℝ) : ℝ := v ^ (1/5 : ℝ) * Real.log (3/v) ^ (4/5 : ℝ)
def coarse (v : ℝ) : ℝ := v ^ (1/7 : ℝ) * Real.log (2/v)

end
end SparseProgressionsJ4
