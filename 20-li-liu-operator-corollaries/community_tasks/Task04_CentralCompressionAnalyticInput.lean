import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- D is the derivative coordinate on the completed test space, H
the central subspace. The last two costs are in derivative coordinates. -/
structure CentralData (D H : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  riesz : D ≃L[ℝ] H
  S : ℝ
  C : ℝ
  mass : ℝ
  compression : ℝ
  d : ℝ
  V : ℝ
  hs : ℝ
  traceCost : ℝ
  level : ℕ → ℝ
  remainder : ℕ → ℝ

def CentralCompressionAnalyticInput {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (x : CentralData D H) : Prop :=
  (‖x.riesz.toContinuousLinearMap‖ ≤ x.C ∧
    ‖x.riesz.symm.toContinuousLinearMap‖ ≤ x.C) ∧
  x.mass ≤ x.C * x.S ∧ x.compression ≤ x.C * (x.S + x.mass) ∧
  x.hs ≤ x.C * x.d ∧
  (∀ j, x.level j ≤ x.C * x.d) ∧
  (∀ j, x.remainder j ≤ x.C * (x.V / 2^j)) ∧
  ∀ j, x.traceCost ≤ (∑ i ∈ Finset.range j, x.level i) + x.remainder j

section
/- Combine the H₀¹ norm comparisons and the rank-two rectangle
estimate with the remaining diagonal squares. -/
variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (x : CentralData D H)
    (hc : 0 ≤ x.C)
    (norms : ∀ v, ‖x.riesz v‖ ≤ x.C * ‖v‖ ∧ ‖v‖ ≤ x.C * ‖x.riesz v‖)
    (sieve : x.mass ≤ x.C * x.S) (atoms : x.compression ≤ x.C * (x.S + x.mass))
    (kernel : x.hs ≤ x.C * x.d)
    (cost : ℕ → ℕ → ℝ)
    (rectangles : ∀ j, x.level j ≤ ∑ k ∈ Finset.range (2^j), cost j k)
    (rankTwo : ∀ j k, cost j k ≤ x.C * x.d / 2^j)
    (squares : ∀ j, x.remainder j ≤ x.C * (x.V / 2^j))
    (transfer : ∀ j, x.traceCost ≤ (∑ i ∈ Finset.range j, x.level i) + x.remainder j)
include hc norms sieve atoms kernel rectangles rankTwo squares transfer

local notation "CentralCompressionAnalyticInput" => _root_.CentralCompressionAnalyticInput x

theorem proved_CentralCompressionAnalyticInput : CentralCompressionAnalyticInput := by sorry

end
