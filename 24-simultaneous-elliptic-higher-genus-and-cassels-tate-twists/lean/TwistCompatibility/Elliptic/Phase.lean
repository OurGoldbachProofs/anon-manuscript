import TwistCompatibility.Upstream.Universal

noncomputable section
namespace TwistCompatibility.Elliptic.Phase
open Matrix
open scoped Classical

variable {ι ο K : Type} [Fintype ι] [Fintype ο] [Field K]

/-- The output equations have independent rows. The bottom principal block
has already been eliminated. -/
structure System (ι ο K : Type) [Field K] where
  W : Matrix ι ι K
  R : Matrix ο ι K
  e : ι → K
  c : ι → K
  d : ι → K
  a : ο → K
  b : ο → K
  X : Matrix ι ι K
  Y : Matrix ι ι K
  u : ι → K
  independent : LinearIndependent K R.row
  binary : ∀ i, e i = 0 ∨ e i = 1
  lower : ∀ i j, e i = 0 → e j = 0 → W i j = 0
  lowerX : ∀ i j, e i = 0 → e j = 0 → X i j = 0
  lowerY : ∀ i j, e i = 0 → e j = 0 → Y i j = 0

namespace System
variable (D : System ι ο K)

def M (t : ι → K) :=
  diagonal t * D.W + (diagonal t * D.W)ᵀ + diagonal (fun i => D.e i * t i)

def border (t : ι → K) := fromBlocks (D.M t) D.Rᵀ D.R 0

def equation (x y : ι → K) (i : ι) :=
  x i * ((D.W *ᵥ y) i + D.d i) + y i * ((D.W *ᵥ x) i + D.c i) +
  D.e i*x i*y i + ((D.X *ᵥ x) i)^2 + ((D.Y *ᵥ y) i)^2 + D.u i

def good (z : (ι → K) × (ι → K)) : Prop :=
  D.R *ᵥ z.1 = D.a ∧ D.R *ᵥ z.2 = D.b ∧
  (∀ i, D.e i = 0 → (D.W *ᵥ z.1) i + D.c i ≠ 0 ∨ (D.W *ᵥ z.2) i + D.d i ≠ 0) ∧
  D.equation z.1 z.2 = 0

def feasible (t : ι → K) : Prop :=
  ∃ (s x y : ι → K) (v w : ο → K), (∀ i, s i ^ 2 = t i) ∧
    D.R *ᵥ x = D.a ∧ D.R *ᵥ y = D.b ∧
    ∀ i, D.e i = 0 →
      ((D.W *ᵥ x) i + D.c i ≠ 0 ∨ (D.W *ᵥ y) i + D.d i ≠ 0) ∧
      (D.border t *ᵥ Sum.elim x v) (.inl i) + t i * D.c i + (D.Yᵀ *ᵥ s) i = 0 ∧
      (D.border t *ᵥ Sum.elim y w) (.inl i) + t i * D.d i + (D.Xᵀ *ᵥ s) i = 0

def stratum (r : ℕ) (t : ι → K) := D.feasible t ∧ (D.border t).rank = r
end System
end TwistCompatibility.Elliptic.Phase
