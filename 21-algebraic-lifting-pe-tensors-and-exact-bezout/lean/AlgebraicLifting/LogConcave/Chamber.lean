import AlgebraicLifting.LogConcave.Pair

/-! Support numbers varying over an open cone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}

variable {n : ℕ} {ρ : Type}

def region (L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (h : ρ → ℝ) :=
  {x | ∀ i, L i x ≤ h i}

structure Chamber (n : ℕ) (ρ : Type) where
  L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ
  C : Set (ρ → ℝ)
  isOpen : IsOpen C
  pos : ∀ {h}, h ∈ C → ∀ i, 0 < h i
  body : ∀ {h}, h ∈ C → Body (region L h)
  add : ∀ {h k}, h ∈ C → k ∈ C → h + k ∈ C
  scale : ∀ {h} {t : ℝ}, h ∈ C → 0 < t → t • h ∈ C
  sum_eq : ∀ {h k}, h ∈ C → k ∈ C → region L (h+k) = region L h + region L k
  scale_eq : ∀ {h} {t : ℝ}, h ∈ C → 0 < t → region L (t • h) = t • region L h
  facet : ∀ {h}, h ∈ C → ∀ i, ∃ x, L i x = h i ∧ ∀ j, j ≠ i → L j x < h j

abbrev Chamber.K (D : Chamber n ρ) := region D.L

def Regularization {α : Type} (P : α → Set (Fin (n+1) → ℝ)) : Prop :=
  ∃ (ρ : Type) (_ : Fintype ρ) (D : Chamber n ρ) (T : Set (Fin (n+1) → ℝ)),
    Body T ∧ ∀ t : ℝ, 0 < t → ∀ i, ∃ h ∈ D.C, D.K h = P i + t • T

end AlgebraicLifting.LogConcave
