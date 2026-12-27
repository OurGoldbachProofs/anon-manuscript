import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.ArborealInterfaces

def tower : ℕ → ℕ → ℕ
  | 0, t => t
  | j+1, t => 2 ^ tower j t

def radical (m : ℕ) := ∏ p ∈ m.primeFactors, p

noncomputable def threshold (e : ℝ) := tower 6 (10^15 * (1 + ⌈1/e⌉₊))

/-- The explicit threshold form over the rational field. -/
structure EffectiveABC : Prop where
  estimate : ∀ (e : ℝ), 0 < e → ∀ a b c : ℕ, 0 < a → 0 < b →
    a.Coprime b → a+b = c →
    (c : ℝ) ≤ max (threshold e : ℝ) ((radical (a*b*c) : ℝ)^(1+e))

/-- Agreement in the half plane of convergence is essential. -/
structure DedekindERH : Prop where
  continuation : ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ,
    (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧
    (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ Z s) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2

/-- A numerical presentation of a fixed smooth proper pair, big bundle and model.
Points run over the algebraic closure. Closed denotes closed subsets defined over
the base field. Both discriminant and truncated count are absolutely normalized. -/
structure HeightPresentation (X : Type*) where
  divisor : Set X
  closed : Set X → Prop
  relativeDegree : X → ℕ
  logCanonical : X → ℝ
  bigHeight : X → ℝ
  rootDiscriminantLog : X → ℝ
  truncated : X → ℝ

/-- The algorithm outputs the exceptional set as well as the constant.
The input pair and choices of heights are fixed before r and epsilon. -/
structure EffectiveVojta {X : Type*} (P : HeightPresentation X) where
  exceptional : ℕ → ℚ → Set X
  constant : ℕ → ℚ → ℕ
  proper : ∀ r e, 1 ≤ r → 0 < e → P.closed (exceptional r e) ∧
    exceptional r e ≠ Set.univ ∧ P.divisor ⊆ exceptional r e ∧ 0 < constant r e
  estimate : ∀ r e, 1 ≤ r → 0 < e → ∀ x, x ∉ exceptional r e → P.relativeDegree x ≤ r →
    P.logCanonical x ≤ P.rootDiscriminantLog x + P.truncated x +
      (e:ℝ) * P.bigHeight x + constant r e

/-- Ingram's two inequalities for a given degree, with logarithmic heights. -/
structure Ingram {P : Type*} (d : ℕ) (mc crit : P → ℝ) where
  lowerCost : ℝ
  upperCost : ℝ
  compare : ∀ f, mc f / (2*(d:ℝ)-1) - lowerCost ≤ crit f ∧ crit f ≤ 4 * mc f + upperCost

noncomputable def logarithmicIntegral (X : ℝ) := ∫ u in (2:ℝ)..X, 1 / Real.log u

noncomputable def chebError (X logDisc degree : ℝ) :=
  Real.sqrt X * ((1/(2*Real.pi) + 3/Real.log X) * logDisc +
    (Real.log X/(8*Real.pi) + 1/(4*Real.pi) + 6/Real.log X) * degree)

/-- Unramified counts for a fixed Galois extension of Q. The event is a
conjugacy-stable set, possibly empty. The cardinal fraction is not inverted. -/
structure Chebotarev {G : Type*} [Group G] [Finite G]
    (logDisc : ℝ) (count : Set G → ℝ → ℕ) : Prop where
  estimate : DedekindERH → ∀ C : Set G, (∀ g h, g ∈ C → h*g*h⁻¹ ∈ C) →
    ∀ X : ℝ, 2 ≤ X →
    |(count C X : ℝ) - (Nat.card C : ℝ) / Nat.card G * logarithmicIntegral X| ≤
      (Nat.card C : ℝ) / Nat.card G * chebError X logDisc (Nat.card G)

theorem radical_dvd (m : ℕ) : radical m ∣ m := Nat.prod_primeFactors_dvd _

theorem abc_large (a : EffectiveABC) {e : ℝ} (he : 0 < e)
    {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : u.Coprime v) (hw : u+v=w)
    (h : threshold e < w) : (w:ℝ) ≤ (radical (u*v*w) : ℝ)^(1+e) :=
  (le_max_iff.mp (a.estimate e he _ _ _ hu hv hc hw)).resolve_left
    (not_le.mpr (by exact_mod_cast h))

theorem ingram_value {P : Type*} {d : ℕ} {mc crit : P → ℝ}
    (data : Ingram d mc crit) (hd : 2 ≤ d) (f : P) (h : crit f = 0) :
    mc f ≤ data.lowerCost * (2*(d:ℝ)-1) := by
  have he : 0 < 2*(d:ℝ)-1 := by have : (2:ℝ) ≤ d := by exact_mod_cast hd
                                linarith
  rw [← div_le_iff₀ he]
  linarith [(data.compare f).1]

end EffectivePCFAndArborealGalois.ArborealInterfaces

#print axioms EffectivePCFAndArborealGalois.ArborealInterfaces.radical_dvd
#print axioms EffectivePCFAndArborealGalois.ArborealInterfaces.abc_large
#print axioms EffectivePCFAndArborealGalois.ArborealInterfaces.ingram_value
