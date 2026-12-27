module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
/-- Zeros in the open critical strip refer to the continued function. -/
structure DedekindERH (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop where
  agreement : ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s
  regular : DifferentiableOn ℂ Z {s | s ≠ 1}
  zeros : ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2

/-- The coefficient assignment is supplied by the Artin Euler factors. -/
structure ArtinRH {G : Type*} [Group G] [Finite G] {r : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ)
    (coeff : (G →* Matrix.GeneralLinearGroup (Fin r) ℂ) → ℕ → ℂ)
    (L : ℂ → ℂ) : Prop where
  series : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coeff ρ) s (L s)
  regular : DifferentiableOn ℂ L {s | s ≠ 1}
  zeros : ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1/2

structure EffectiveABC (constant : ℕ → ℕ) : Prop where
  estimate : ∀ a b c k : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 0 < k →
    c^k ≤ constant k * ((a*b*c).primeFactors.prod id)^(k+1)

/-- Truncated counting, canonical plus boundary height, discriminant and ample height
    in the same units. Algorithms for the exceptional loci and constants are additional data. -/
structure TruncatedVojta {X : Type*} (canonicalBoundary count disc ample : X → ℝ)
    (deg : X → ℕ) (exceptional : ℕ → ℕ → Set X) (constant : ℕ → ℕ → ℕ) : Prop where
  proper : ∀ d k : ℕ, 0 < d → 0 < k → exceptional d k ≠ Set.univ
  estimate : ∀ d k : ℕ, 0 < d → 0 < k → ∀ x, deg x ≤ d → x ∉ exceptional d k →
    canonicalBoundary x ≤ count x + disc x + ample x / k + constant d k

/-- Separate spectral gap and comparison with a map to the sphere. -/
structure SpectralComparison (index gon : ℕ → ℕ) (gap : ℕ → ℝ) : Prop where
  kimSarnak : ∀ n, 0 < n → 975 / 4096 ≤ gap n
  liYau : ∀ n, 0 < n → gap n * index n ≤ 24 * (gon n : ℝ)

/-- The set describes closed points of degree at most d. -/
structure FreyFaltings {P : Type*} (gon : ℕ → ℕ) (points : ℕ → ℕ → Set P) : Prop where
  finite : ∀ n d, 0 < n → 2*d < gon n → (points n d).Finite

/-- Outgoing isogenies, over a fixed field and in fixed dimension. -/
structure MasserWustholz {A : Type*} (isogenous : A → A → Prop)
    (degree : A → A → ℕ → Prop) (height : A → ℝ) (d C κ : ℕ) : Prop where
  bound : ∀ a b, isogenous a b → ∃ n : ℕ, 0 < n ∧ degree a b n ∧
    (n : ℝ) ≤ C * (max 1 (height a) * d)^κ

/-- Comparison for the determinant of the Hodge bundle, with total finite length
    in logarithmic units. The second length belongs to the Cartier dual kernel. -/
structure DifferentialLengths (d n : ℕ) (h h' u v : ℝ) : Prop where
  fieldDegree : 0 < d
  degree : 0 < n
  effective : 0 ≤ u
  dualEffective : 0 ≤ v
  duality : u + v = d * Real.log n
  pullback : d * (h' - h) = d * Real.log n / 2 - u

noncomputable def gammaSum (q : ℕ) (χ : ℕ → ℤ) : ℝ :=
  ∑ a ∈ Finset.Ico 1 q, χ a * Real.log (Real.Gamma ((a : ℝ) / q))

noncomputable def logDerivative (L : ℂ → ℂ) (s : ℂ) : ℝ :=
  (deriv L s / L s).re

/-- Maximal imaginary quadratic order, q the absolute discriminant, w the full unit
    count. The metric here is the one with minimum at about minus three quarters. -/
structure CMHeightFormula (q h w : ℕ) (χ : ℕ → ℤ) (L : ℂ → ℂ) (height : ℝ) : Prop where
  conductor : 2 < q
  classNumber : 0 < h
  units : 0 < w
  nonzero : L 0 ≠ 0 ∧ L 1 ≠ 0
  series : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun a => (χ a : ℂ)) s (L s)
  colmez : height = -logDerivative L 0 / 2 - Real.log q / 4
  lerch : logDerivative L 0 = -Real.log q + w * gammaSum q χ / (2 * h)

/-- A common field, with the level structure fixed. The upper bound is per field. -/
structure SurfacePointBound {F S : Type*} (degree : F → ℕ)
    (rational : F → Set S) (U : ℕ → ℕ) : Prop where
  finite : ∀ k, (rational k).Finite
  bound : ∀ k D, degree k ≤ D → (rational k).ncard ≤ U D

end EffectiveModularCurvesAndIsogenies
