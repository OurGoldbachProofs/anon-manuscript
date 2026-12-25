import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Mixed volume in coordinate space

The real volume is Lebesgue measure in standard coordinates. The
polarization has no extra factorial. The empty Minkowski sum is {0}. -/
noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open MeasureTheory

variable {ι : Type} [Fintype ι]

def embed (x : ι → ℕ) : ι → ℝ := fun i => (x i : ℝ)

def hull (V : Finset (ι → ℕ)) : Set (ι → ℝ) :=
  convexHull ℝ (embed '' (V : Set (ι → ℕ)))

def latticeCount (Q : Set (ι → ℝ)) := Nat.card {x : ι → ℕ // embed x ∈ Q}

def mixedVolume (P : ι → Set (ι → ℝ)) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset ι).powerset,
    (-1 : ℝ) ^ (Fintype.card ι - s.card) * volume.real (∑ i ∈ s, P i)

end AlgebraicLifting.MixedVolume
