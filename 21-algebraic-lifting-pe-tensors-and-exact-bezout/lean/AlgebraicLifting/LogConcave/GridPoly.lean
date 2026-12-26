import AlgebraicLifting.LogConcave.Slots

/-! Centered finite convex hulls approximating arbitrary compact convex bodies. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

def FinitePoly {m : ℕ} (P : Shape m) :=
  (∃ S : Set (Fin m → ℝ), S.Finite ∧ convexHull ℝ S = P) ∧ 0 ∈ P

theorem FinitePoly.body {m : ℕ} {P : Shape m} (hp : FinitePoly P) : Body P := by
  obtain ⟨⟨S,hS,rfl⟩,h0⟩ := hp
  exact ⟨hS.isCompact_convexHull ℝ,convex_convexHull _ _,⟨_,h0⟩⟩

end AlgebraicLifting.LogConcave
