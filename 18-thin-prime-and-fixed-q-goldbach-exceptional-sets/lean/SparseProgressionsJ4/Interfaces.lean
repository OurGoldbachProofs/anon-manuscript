module
public import SparseProgressionsJ4.Defs
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace SparseProgressionsJ4

-- Normalized residual energy on one frequency band, including quadrature weights.
structure BandInput {β : Type} (s : Finset β) (bin : β → ℕ) (energy : β → ℝ)
    (v C : ℝ) : Prop where
  band : ∀ i : ℕ, ∑ j ∈ s with bin j = i, energy j ^ 2 ≤
    C * rate (v / 2^i)

structure TailInput {α : Type} (s : Finset α) (tail : α → ℝ) (v C : ℝ) : Prop where
  tailMoment : ∑ i ∈ s, tail i ^ 2 ≤ s.card * (C * v)

structure ZeroBand (mass principal J L T E : ℝ) : Prop where
  lift : |mass - principal| ≤ E * (J * Real.sqrt (L*T) + J^2)

end SparseProgressionsJ4
