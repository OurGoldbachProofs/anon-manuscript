module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellWeilBSD

/-- Numerical invariants in Tate's convention. The regulator pairs the free
groups of the variety and its dual, with heights summed over the base. -/
structure Data where
  rank : ℕ
  sha : ℕ
  tors : ℕ
  dual : ℕ
  components : ℕ
  period : ℝ
  reg : ℝ
  lead : ℝ

/-- All finite Euler factors included, no archimedean factor in the coefficient.
Finiteness is witnessed by an actual cardinal, including the identity. -/
structure Leading (a : Data) : Prop where
  finiteOrder : 1 ≤ a.sha
  torsion : 0 < a.tors
  dualTorsion : 0 < a.dual
  localFactors : 1 ≤ a.components
  periodPos : 0 < a.period
  regPos : 0 < a.reg
  coeffPos : 0 < a.lead
  formula : a.lead * a.tors * a.dual =
    a.period * a.reg * a.sha * a.components
  emptyDet : a.rank = 0 → a.reg = 1

/-- The germ agrees with the arithmetic Euler product to the right of 3/2.
The disk and right half-plane refer to the quotient after removing the zero. -/
structure StrongBSD (a : Data) (euler : ℂ → ℂ) extends Leading a where
  unit : ℂ → ℂ
  radius : ℝ
  pos : 0 < radius
  hol : ∀ s : ℂ, 1 < s.re ∨ ‖s - 1‖ < radius →
    AnalyticAt ℂ unit s ∧ unit s ≠ 0
  agrees : ∀ s : ℂ, 3/2 < s.re → euler s = (s-1)^a.rank * unit s
  value : unit 1 = a.lead

/-- With an invariant top differential, the finite multiplier is the
product of local ratios to Néron generators. Complex measures use two
times area in each coordinate. Real masses include all components. -/
structure PeriodData (a : Data) (n g pairs : ℕ) where
  discRoot : ℝ
  finiteFactor : ℝ
  realMass : ℝ
  complexMass : ℝ
  shape : ℝ
  unstable : ℝ
  discPos : 0 < discRoot
  disc : ℕ
  root : discRoot^2 = (disc : ℝ)^g
  tate : a.period * discRoot = finiteFactor * realMass * complexMass
  hodge : finiteFactor * realMass * complexMass =
    (2:ℝ)^(g*pairs) * Real.exp (- (n:ℝ)*unstable) * shape

/-- Poincaré pullback by an integral polarization, index on free groups. -/
structure Comparison (a : Data) (n index : ℕ) (det : ℝ) : Prop where
  degPos : 0 < n
  indexPos : 0 < index
  detPos : 0 < det
  normalize : (2*(n:ℝ))^a.rank * det = index * a.reg

/-- Arithmetic completion, centered at one, for a rational elliptic curve. -/
structure EllipticRH (Λ : ℂ → ℂ) : Prop where
  entire : ∀ s, AnalyticAt ℂ Λ s
  zeros : ∀ s, Λ s = 0 → s.re = 1
  reflection : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s, Λ s = w * Λ (2-s)

/-- The input function is evaluated in arithmetic coordinates.
The simple poles for complex multiplication occur only in degrees divisible by four. -/
def SymmetricRH (cm : Prop) [Decidable cm] (Λ : ℕ → ℂ → ℂ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ s : ℂ,
    if cm ∧ 4 ∣ m ∧ (s = (m:ℂ)/2 ∨ s = (m:ℂ)/2+1) then
      ∃ u : ℂ → ℂ, AnalyticAt ℂ u s ∧ u s ≠ 0 ∧
        ∀ᶠ z in nhdsWithin s {s}ᶜ, Λ m z * (z-s) = u z
    else AnalyticAt ℂ (Λ m) s ∧ (Λ m s = 0 → s.re = ((m:ℝ)+1)/2)

def DedekindERH (ζ : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → ζ z = 0 → z.re = 1/2

/-- Effective truncated inequality for a fixed presentation. The arguments
are the log canonical height, normalized discriminant, truncated counting
function and big height. The excluded set contains the boundary. -/
structure Truncated {X : Type*} (k d t b : X → ℝ) (degree : X → ℕ)
    (boundary : Set X) (D : ℕ) (ε : ℚ) where
  exceptional : Set X
  proper : exceptional ≠ Set.univ
  includes : boundary ⊆ exceptional
  constant : ℝ
  positive : 0 < ε
  estimate : ∀ x, degree x ≤ D → x ∉ exceptional →
    k x ≤ d x + t x + ε * b x + constant

/-- On the marked projective line the finite exceptional points away
from the boundary have been absorbed in C. -/
def EffectiveABC (height disc radical ε C : ℝ) : Prop :=
  height ≤ disc + radical + ε * height + C

/-- A common algebraic subgroup, possibly disconnected. -/
def SmallSubgroup {G : Type*} [AddCommGroup G] (algebraic : AddSubgroup G → Prop)
    (q : G → ℝ) (c H : ℝ) : Prop :=
  ∃ S : AddSubgroup G, algebraic S ∧ S ≠ ⊤ ∧ ∀ P, q P ≤ c*H → P ∈ S

def EllipticLower {G : Type*} (nontorsion : G → Prop) (q : G → ℝ)
    (c hj δ hu : ℝ) : Prop :=
  ∀ P, nontorsion P → c * max 1 (max hj (max δ hu)) ≤ q P

theorem periodIdentity {a : Data} {n g pairs : ℕ} (p : PeriodData a n g pairs) :
    a.period = (2:ℝ)^(g*pairs) * Real.exp (-(n:ℝ)*p.unstable) * p.shape / p.discRoot :=
  (eq_div_iff p.discPos.ne').mpr (p.tate.trans p.hodge)

theorem ellipticNormalization {a : Data} {det : ℝ} (p : Comparison a 1 1 det) :
    a.reg = 2^a.rank * det := by
  simpa using p.normalize.symm

theorem denseLower {G : Type*} [AddCommGroup G] {alg : AddSubgroup G → Prop}
    {q : G → ℝ} {c H : ℝ} {P : G} (small : SmallSubgroup alg q c H)
    (dense : ∀ S, alg S → P ∈ S → S = ⊤) : c*H < q P := by
  obtain ⟨S,h,hne,hq⟩ := small
  exact lt_of_not_ge fun hle => hne (dense S h (hq P hle))

#print axioms periodIdentity
#print axioms ellipticNormalization
#print axioms denseLower

end EffectiveMordellWeilBSD
