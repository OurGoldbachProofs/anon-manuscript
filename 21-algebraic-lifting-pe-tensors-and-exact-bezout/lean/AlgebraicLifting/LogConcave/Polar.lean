import AlgebraicLifting.LogConcave.FanSimple

/-! The mixed volume form in the ambient space of support numbers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

abbrev SupportForm (n : ℕ) (ρ : Type) :=
  MultilinearMap (RingHom.id ℝ) (fun _ : Fin (n+1) => ρ → ℝ) ℝ

structure ChamberPolar [DecidableEq ρ] (D : Chamber n ρ) where
  T : SupportForm n ρ
  agrees : ∀ v : Fin (n+1) → ρ → ℝ, (∀ j, v j ∈ D.C) →
    T v = mixedVolume (fun j => D.K (v j))
  perm : ∀ (v : Fin (n+1) → ρ → ℝ) (σ : Equiv.Perm (Fin (n+1))),
    T (fun j => v (σ j)) = T v
  translate : ∀ (v : Fin (n+1) → ρ → ℝ) (j : Fin (n+1)) (x : Fin (n+1) → ℝ),
    T (Function.update v j (fun i => D.L i x)) = 0
  support : ∀ h ∈ D.C, ∀ I : Fin (n+1) → ρ,
    T (fun j => Pi.single (I j) 1) ≠ 0 →
    ∃ x ∈ (D.K h).extremePoints ℝ, ∀ j, D.L (I j) x = h (I j)

end AlgebraicLifting.LogConcave
