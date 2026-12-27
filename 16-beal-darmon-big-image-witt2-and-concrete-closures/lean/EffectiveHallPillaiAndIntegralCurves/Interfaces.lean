import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.Interfaces

/-! External inputs. Heights are absolute logarithmic heights.
The geometric validity of presentations and the algorithms supplying the data
are separate from the numerical implications of these contracts. -/

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def tower : ℕ → ℕ → ℕ
  | 0, t => t
  | j+1, t => 2 ^ tower j t

noncomputable def threshold (ε : ℝ) : ℕ := tower 6 (10^15 * (1 + ⌈ε⁻¹⌉₊))

structure EffectiveABC : Prop where
  estimate : ∀ (ε : ℝ), 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ max (threshold ε : ℝ) ((rad (a*b*c) : ℝ) ^ (1+ε))

/-- One fixed smooth proper integral variety, reduced normal crossings divisor,
big bundle, models, excluded places and presentations. X indexes geometric points,
F the fields generated over the base, V the places. Contacts contain exactly the
nonexcluded finite places meeting the divisor, once each. Z indexes closed codes. -/
structure VojtaData (X F V Z : Type*) where
  dimension : ℕ
  fieldOf : X → F
  relativeDegree : F → ℕ
  absoluteDegree : F → ℕ
  positiveDegree : ∀ f, 0 < absoluteDegree f
  absDisc : F → ℕ
  positiveDisc : ∀ f, 0 < absDisc f
  divisor : Set X
  locus : Z → Set X
  contacts : X → Finset V
  norm : V → ℕ
  normLarge : ∀ v, 1 < norm v
  logCanonical : X → ℝ
  bigHeight : X → ℝ

variable {X F V Z : Type*}

noncomputable def localCost (P : VojtaData X F V Z) (x : X) : ℝ :=
  (Real.log (P.absDisc (P.fieldOf x)) +
    ∑ v ∈ P.contacts x, Real.log (P.norm v)) / P.absoluteDegree (P.fieldOf x)

def validCut (P : VojtaData X F V Z) (r : ℕ) (ε : ℚ) (z : Z) (c : ℤ) : Prop :=
  P.locus z ≠ Set.univ ∧ P.divisor ⊆ P.locus z ∧
  ∀ x, P.relativeDegree (P.fieldOf x) ≤ r → x ∉ P.locus z →
    P.logCanonical x ≤ localCost P x + (ε : ℝ) * P.bigHeight x + c

/-- The second output allows a prescribed integer only in positive dimension. -/
structure EffectiveTruncatedVojta (P : VojtaData X F V Z) where
  choose : ℕ → ℚ → Z × ℕ
  correct : ∀ r ε, 1 ≤ r → 0 < ε → 0 < (choose r ε).2 ∧
    validCut P r ε (choose r ε).1 (choose r ε).2
  prescribe : 0 < P.dimension → ℕ → ℚ → ℤ → Z
  prescribed : ∀ h r ε c, 1 ≤ r → 0 < ε → validCut P r ε (prescribe h r ε c) c

/-- For a fixed geometrically integral projective variety of general type
over a finitely generated field of characteristic zero, with empty boundary.
L indexes extensions and Y l their rational points. The supplied geometric
exceptional set is the same after base change. No numerical bound is supplied. -/
structure StrongBombieriLang {L : Type*} (Y : L → Type*) (fgOverBase : L → Prop)
    (exceptional : ∀ l, Set (Y l)) : Prop where
  finite : ∀ l, fgOverBase l → (exceptional l)ᶜ.Finite

/-- I indexes the distinct geometric preimages of the three values. -/
structure BelyiData (I : Type*) [Fintype I] where
  genus : ℕ
  degree : ℕ
  degreePos : 0 < degree
  value : I → Fin 3
  index : I → ℕ
  indexPos : ∀ i, 0 < index i
  fibres : ∀ j, (∑ i, if value i = j then index i else 0) = degree
  hurwitz : (∑ i, (index i - 1)) + 2 = 2 * genus + 2 * degree

theorem towerPos (j t : ℕ) : 0 < tower (j+1) t := by
  rw [tower]
  positivity

theorem radPos (n : ℕ) : 0 < rad n := by
  exact Finset.prod_pos fun p h => (Nat.mem_primeFactors.mp h).1.pos

end EffectiveHallPillaiAndIntegralCurves.Interfaces

#print axioms EffectiveHallPillaiAndIntegralCurves.Interfaces.towerPos
#print axioms EffectiveHallPillaiAndIntegralCurves.Interfaces.radPos
