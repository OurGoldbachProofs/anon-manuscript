import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- Costs use the Hardy norm on the two boundary lines. The index runs
over the middle blocks after removing the two Sobolev factors. -/
structure StripData where
  L : ℝ
  S : ℝ
  a : ℝ
  Q : ℝ
  main : ℝ
  gram : ℝ
  diagonal : ℝ
  model : ℝ
  mass : ℝ
  C : ℝ
  offset : ℕ → ℝ
  block : ℕ → ℝ
  op : ℝ
  traceCost : ℝ

def ShiftedStripAnalyticInput (x : StripData) : Prop :=
  (1 / x.C ≤ x.Q ∧ x.Q ≤ x.C) ∧
  (x.gram - x.diagonal = -x.mass ∧ x.model = -x.main) ∧
  (∀ i, |x.block i| ≤ x.C * x.L^2 * Real.exp (-x.a * x.offset i)) ∧
  (∀ i, |x.block i| ≤ x.C * x.S * Real.exp ((1/2-x.a) * x.offset i)) ∧
  ∀ B : ℝ, x.S ≤ B → (∀ i, |x.block i| ≤ x.C * B) →
    let H := x.C * B * (1 + min x.L (1/2-x.a)⁻¹)
    x.op ≤ H ∧ x.traceCost ≤ x.L * H

section
/- The local explicit formula and diagonal subtraction give the first
majorant. Selberg gives the second. Transfer the two bounds through
the common boundary weight, then apply the row and column estimate. -/
variable (x : StripData) (raw : ℕ → ℝ)
  (riesz : 1 ≤ x.C * x.Q ∧ x.Q ≤ x.C) (hc : 0 < x.C)
  (inversion : x.gram + x.mass = x.diagonal ∧ x.model + x.main = 0)
  (weight : ∀ i, |x.block i| ≤ |raw i| * Real.exp (-x.a * x.offset i))
  (explicitFormula : ∀ i, |raw i| ≤ x.C * x.L^2)
  (sieve : ∀ i, |raw i| ≤ x.C * x.S * Real.exp (x.offset i / 2))
  (schur : ∀ B : ℝ, x.S ≤ B → (∀ i, |x.block i| / x.C ≤ B) →
    let H := x.C * B * (1 + min x.L (1/2-x.a)⁻¹)
    x.op ≤ H ∧ x.traceCost ≤ x.L * H)
include riesz hc inversion weight explicitFormula sieve schur

local notation "ShiftedStripAnalyticInput" => _root_.ShiftedStripAnalyticInput x

theorem proved_ShiftedStripAnalyticInput : ShiftedStripAnalyticInput := by sorry

end
