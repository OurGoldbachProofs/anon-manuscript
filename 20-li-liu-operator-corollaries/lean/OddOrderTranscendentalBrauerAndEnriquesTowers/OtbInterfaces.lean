import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Window
def primes (P : ℕ → Prop) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (t+1)).filter (fun p => p.Prime ∧ P p)

def theta (P : ℕ → Prop) (t : ℕ) : ℝ := ∑ p ∈ primes P t, Real.log p

def error (M X : ℕ) : ℝ := 384 * Real.sqrt X * Real.log ((M : ℝ) * X) ^ 2

/-- The density is 1/d. The endpoint estimate concerns primes, excluding proper prime powers. -/
def Endpoints (P : ℕ → Prop) (d M X H : ℕ) : Prop :=
  ∀ t : ℕ, t = X ∨ t = X+H → |d * theta P t - (t : ℝ)| ≤ d * error M X

def CubicPlace (q : ℕ) : Prop := q % 9 = 4 ∧ ∃ t : ℕ, t^3 % q = 2

def CubicERH (X H : ℕ) : Prop := Endpoints CubicPlace 18 6 X H

def ProgressionERH (m X H : ℕ) : Prop :=
  Endpoints (fun q => q % m = 1) (Nat.totient m) (2*m) X H

end Window
namespace PrimeWindow

def primes (t : ℕ) : Finset ℕ := (Finset.range (t+1)).filter Nat.Prime

def theta (t : ℕ) : ℝ := ∑ p ∈ primes t, Real.log p

def error (X : ℕ) : ℝ := 384 * Real.sqrt X * Real.log (2 * (X : ℝ)) ^ 2

/-- Endpoint estimate for the ordinary prime theta function on a short interval. -/
def Endpoints (X H : ℕ) : Prop :=
  ∀ t : ℕ, t = X ∨ t = X+H → |theta t - (t : ℝ)| ≤ error X

end PrimeWindow

namespace Comparison

/-- Local invariants indexed by the real place 0 and the rational primes. -/
abbrev Profile := ℕ →₀ AddCircle (1:ℚ)

noncomputable def total (f : Profile) := f.sum (fun _ v => v)

/-- Coordinates for localization of constant classes in the ABHN sequence.
The finite components determine the component at infinity. -/
noncomputable def globalTrace (f : Profile) := f - Finsupp.single 0 (total f)

/-- Torsors descending to the base and restriction of classes after twisting.
F is the adelic fibre over a fixed rational point, X the total adelic space. -/
structure Lefschetz (F X : Type) where
  inclusion : F → X
  Test : Type
  Twist : Test → Type
  BaseLift : ∀ t, Twist t → Type
  Lift : ∀ t, Twist t → Type
  Class : ∀ t, Twist t → Type
  BaseClass : ∀ t, Twist t → Type
  map : ∀ t d, Lift t d → X
  eval : ∀ t d, Class t d → Lift t d → Profile
  baseValue : ∀ t d, BaseClass t d → BaseLift t d → Profile
  twistAtPoint : ∀ t, Σ d, BaseLift t d
  fibreProduct : ∀ t d, BaseLift t d → F → Lift t d
  cartesian : ∀ t d b z, map t d (fibreProduct t d b z) = inclusion z
  restrictClass : ∀ t d, Class t d → BaseClass t d
  compare : ∀ t d b z c, eval t d c (fibreProduct t d b z) =
    globalTrace (baseValue t d (restrictClass t d c) b)


/-- A Picard-rank comparison for algebraic classes and the adelic evaluation of constants. -/
structure Picard (X B : Type) [AddCommGroup B] where
  rho : ℕ
  algebraic : AddSubgroup B
  Ground : Type
  constant : Ground → B
  profile : Ground → Profile
  evaluation : B → X → Profile
  rankOne : rho = 1 → ∀ b ∈ algebraic, ∃ v, b = constant v
  pullback : ∀ v x, evaluation (constant v) x = globalTrace (profile v)

/-- Cohomological and topological comparisons for an open symbol chart.
W presents symbol words on the cyclotomic function field. The map to H
includes transfer to the ground function field. X is the adelic space. -/
structure Odd (X B H W P : Type) [TopologicalSpace X] [AddCommGroup B]
    [AddCommGroup H] [AddCommGroup W] (word : W) (valid : P → Prop)
    (value : P → AddCircle (1:ℚ)) where
  rational : Set X
  algebraic : AddSubgroup B
  beta : B
  generic : B →+ H
  faithful : Function.Injective generic
  transfer : W →+ H
  atGeneric : generic beta = transfer word
  pairing : B →+ (X → AddCircle (1:ℚ))
  constant : Type
  pull : constant → B
  lattice : (-320:ℤ)^3 % 7 ≠ 0 → (-1015280:ℤ) % 7 = 0 → (-5616:ℤ) % 7 ≠ 0 →
    ∀ b ∈ algebraic, ∃ c, (32:ℕ) • b=pull c
  fixed : ∀ c x y, pairing (pull c) x=pairing (pull c) y
  splice : P → X
  away : AddCircle (1:ℚ)
  evaluate : ∀ p, valid p → pairing beta (splice p)=away+value p
  localization : ∀ b, IsClosed {x | pairing b x=0}
  specialize : ∀ b x, x ∈ rational → ∃ a : Profile, pairing b x=total (globalTrace a)
end Comparison
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
