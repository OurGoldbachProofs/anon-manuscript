module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- The primitive, signed integer version of effective abc at exponent 1 + δ. -/
def EffectiveAbc (δ C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ a b c : ℤ, a + b = c → a * b * c ≠ 0 → Int.gcd a b = 1 →
    max (a.natAbs : ℝ) (c.natAbs : ℝ) ≤
      C * ((UniqueFactorizationMonoid.radical (a * b * c).natAbs : ℕ) : ℝ) ^ (1 + δ)

def PowerFree (n : ℕ) (a : ℤ) : Prop :=
  a ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ n ∣ a

/-- Coordinates on the Mordell–Weil group modulo its torsion. -/
structure Lattice (G : Type) [AddCommGroup G] (r : ℕ) where
  projection : G →+ (Fin r → ℤ)
  onto : Function.Surjective projection
  kernel : ∀ P, projection P = 0 ↔ IsOfFinAddOrder P

/-- Rank part of BSD together with functional equation parity. -/
structure StrongBSD (G : Type) [AddCommGroup G] (W : ℤ) (r : ℕ) where
  lattice : Lattice G r
  analyticOrder : ℕ
  rankEq : r = analyticOrder
  functionalEquation : W = (-1) ^ analyticOrder

noncomputable def frequency (s : ℕ → Finset ℤ) (f : ℤ → ℤ) (B : ℕ) : ℝ :=
  ((s B).filter (fun d => f d = -1)).card / ((s B).card : ℝ)

def SignStatistics (s : ℕ → Finset ℤ) (f : ℤ → ℤ) (δ : ℝ) : Prop :=
  Filter.Tendsto (frequency s f) Filter.atTop (nhds δ)

/-- Explicit interval estimate for a single specified set of prime conditions. -/
structure ArtinWindow (L U : ℕ) (test : ℕ → Prop) [DecidablePred test] where
  main : ℝ
  error : ℝ
  bound : |(((Finset.Ioc L U).filter test).card : ℝ) - main| ≤ error
  margin : error < main

def killed (p : ℕ) (G : Type) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | p • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro a b ha hb
    exact (smul_add p a b).trans (by rw [show p • a = 0 from ha, show p • b = 0 from hb, add_zero])
  neg_mem' := by
    intro a ha
    exact (smul_neg p a).trans (by rw [show p • a = 0 from ha, neg_zero])

/-- G is the primary group, and the first argument of the pairing is killed by p. -/
structure CasselsTate (p : ℕ) (G : Type) [AddCommGroup G] where
  primary : ∀ x : G, ∃ n : ℕ, (p ^ n : ℕ) • x = 0
  pairing : killed p G →+ G →+ ZMod p
  alternating : ∀ x, pairing x x = 0

/-- Comparison inputs for rank r, rational p-torsion dimension τ,
Selmer dimension s and a computed alternating minor of size 2t. -/
structure Comparison (p r τ s t : ℕ) (G : Type) [AddCommGroup G] where
  ct : CasselsTate p G
  kummer : Nat.card (killed p G) * p ^ (r + τ) = p ^ s
  cycles : (Fin (2*t) → ZMod p) →+ killed p G
  minor : ∀ v, (∀ w, ct.pairing (cycles w) (cycles v) = 0) → v = 0

/-- Binary cubics from the three possible ideals above 2 and the three
unit classes modulo cubes. The first component is the norm multiplier. -/
def forms17 : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-1,2,-9,15,-7), (1,0,3,3,5), (-1,2,15,39,33),
   (-2,2,-6,18,-2), (2,2,18,42,38), (-2,18,138,354,302),
   (-2,18,-84,132,-68), (2,-2,12,-12,12), (-2,2,12,36,28)]

def evalBinary (c : ℤ × ℤ × ℤ × ℤ × ℤ) (a b : ℤ) : ℤ :=
  c.2.1*a^3 + c.2.2.1*a^2*b + c.2.2.2.1*a*b^2 + c.2.2.2.2*b^3

def form24 (a b : ℤ) := 2*a^3 + 15*a^2*b + 36*a*b^2 + 30*b^3

def NormDescent17 : Prop :=
  ∀ x y : ℤ, y^2 = x^3 + 17 → ∃ c ∈ forms17, ∃ a b : ℤ,
    evalBinary c a b = 2 ∧ x = c.1 * (a^2 + a*b - 4*b^2)

def NormDescent24 : Prop :=
  ∀ x y : ℤ, y^2 = x^3 + 24 → ∃ a b : ℤ, form24 a b = 2 ∧ x = a^2 - 6*b^2

def ThueBounds17 : Prop :=
  ∀ c ∈ forms17, ∀ a b : ℤ, evalBinary c a b = 2 → |a| ≤ 29 ∧ |b| ≤ 26

def ThueBound24 : Prop :=
  ∀ a b : ℤ, form24 a b = 2 → |b| ≤ 31

def ThueBoundsNeg7 : Prop :=
  ∀ a b : ℤ, a^3 + 3*a^2*b - 3*a*b^2 - 3*b^3 = 1 → |a| ≤ 2 ∧ |b| ≤ 3

/-- A and B are isogeny and dual Selmer groups. C is a class group.
P is the target Mordell–Weil group, T is the source p-torsion in Sha,
and H is the target p-torsion in Sha. Local conditions at the exceptional
places are needed for the class group injection. -/
structure IsogenyComparison (p num den : ℕ) (A B C P T H : Type)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup P]
    [AddCommGroup T] [AddCommGroup H] where
  torsion : ∀ a : A, p • a = 0
  dualTorsion : ∀ b : B, p • b = 0
  ratio : Nat.card A * den = Nat.card B * num
  ideal : B →+ C
  idealInj : Function.Injective ideal
  kummer : P →+ A
  forget : A →+ T
  exactKummer : ∀ a, forget a = 0 ↔ a ∈ Set.range kummer
  push : T →+ H
  dualForget : B →+ H
  exactPush : ∀ t, push t = 0 ↔ t ∈ Set.range forget
  localImage : ∀ t, push t ∈ Set.range dualForget

end QuarticAndSexticTwistsMordell
