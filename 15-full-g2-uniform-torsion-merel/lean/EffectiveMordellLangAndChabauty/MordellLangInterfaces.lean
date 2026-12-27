module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

/-- The rank part of strong BSD, for the arithmetic continuation at one.
The analytic factor is the quotient after removing the conjectured zero. -/
structure StrongBSD (rank : ℕ) (L euler : ℂ → ℂ) where
  unit : ℂ → ℂ
  radius : ℝ
  pos : 0 < radius
  hol : ∀ s : ℂ, 1 < s.re ∨ ‖s - 1‖ < radius →
    AnalyticAt ℂ unit s ∧ unit s ≠ 0
  agrees : ∀ s : ℂ, 3/2 < s.re → euler s = (s-1)^rank * unit s
  germ : ∀ᶠ s in nhds (1 : ℂ), L s = (s-1)^rank * unit s

/-- At an auxiliary geometric point record the distinct vanishing orders
of bases adapted to the local filtration, for D, K-D and K respectively.
Here D is the fixed divisor of the reduced annihilator on rational disks. -/
structure CanonicalSeries (g d w : ℕ) where
  functions : Finset ℕ
  residual : Finset ℕ
  canonical : Finset ℕ
  genus : canonical.card = g
  constants : functions.Nonempty
  subsystem : w ≤ residual.card
  riemannRoch : functions.card + g = d + 1 + residual.card
  product : ∀ i ∈ functions, ∀ j ∈ residual, i + j ∈ canonical

/-- A saturated lattice of annihilating differentials reduces without
dimension loss. Rows give the conditions imposed by the rational generators. -/
structure LogConditions (p g r w : ℕ) [Fact p.Prime] where
  equations : (Fin g → ℚ_[p]) →ₗ[ℚ_[p]] (Fin r → ℚ_[p])
  reduction : Module.finrank ℚ_[p] (LinearMap.ker equations) = w


/-- Euclidean coordinates of the free quotient with its canonical metric.
The map from the group need not be injective. -/
abbrev RankSpace (r : ℕ) := EuclideanSpace ℝ (Fin r)

noncomputable def ntSquare {G : Type*} [AddCommGroup G] {r : ℕ}
    (v : G →+ RankSpace r) (P : G) : ℝ := ‖v P‖ ^ 2

/-- The diagonal height inequality off the diagonal. For the canonical
centering the linear error can be zero. Other origins can cost a linear term. -/
structure MumfordDiagonal {G : Type*} [AddCommGroup G] {r : ℕ}
    (v : G →+ RankSpace r) (S : Set G) (g : ℕ) (C L : ℝ) : Prop where
  genus : 2 ≤ g
  constant : 0 ≤ C
  slope : 0 ≤ L
  estimate : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
    inner ℝ (v P) (v Q) ≤ (ntSquare v P + ntSquare v Q) / (2 * g) +
      C + L * (‖v P‖ + ‖v Q‖)

/-- One instance of a uniform small-points estimate, on the subgroup,
with the height frame and positive rational fraction specified. -/
structure UniformLangHeight {G : Type*} (h : G → ℝ) (a : ℚ) (frame : ℝ)
    (B : ℕ) : Prop where
  fraction : 0 < a
  scale : 0 < frame
  count : ∀ T : Finset G, (∀ P ∈ T, h P ≤ (a : ℝ) * frame) → T.card ≤ B

/-- Bounded-degree specialization to a curve. The exceptional points on
the set being counted are listed separately. For the marked projective
line one can take both heights to be the projective height, and the
truncated term to be the radical. -/
structure TruncatedHeight {G : Type*} (h : G → ℝ) (S : Set G)
    (k disc truncated big : G → ℝ) (ε : ℚ) (K A D H : ℝ) where
  exceptions : Finset G
  tolerance : 0 < ε
  multiplier : 0 ≤ A
  estimate : ∀ P ∈ S, P ∉ exceptions →
    k P ≤ disc P + truncated P + (ε : ℝ) * big P + K
  comparison : ∀ P ∈ S, P ∉ exceptions →
    h P ≤ A * (k P - disc P - truncated P - (ε : ℝ) * big P) + D
  exceptional : ∀ P ∈ S, P ∈ exceptions → h P ≤ H

end EffectiveMordellLangAndChabauty
