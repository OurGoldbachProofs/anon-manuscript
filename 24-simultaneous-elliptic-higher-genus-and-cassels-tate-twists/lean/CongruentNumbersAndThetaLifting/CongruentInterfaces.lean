module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

/-- The parameters are t = rn and d = sn for cosine s/r. -/
def curve (t d : ℚ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, 2*d, 0, -(t^2-d^2), 0⟩

def OnCubic (t d x y : ℚ) : Prop :=
  y^2 = x * (x^2 + 2*d*x - (t^2-d^2))

structure Triangle (t d : ℚ) where
  a : ℚ
  b : ℚ
  c : ℚ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  area : a*b = 2*t
  cosine : a^2 + b^2 - 4*d = c^2

def Congruent (n : ℕ) : Prop := Nonempty (Triangle n 0)

/-- Count x in ℤ with coefficient u. The cutoff is an upper bound on |x|. -/
def countLine (m u : ℕ) : ℕ → ℕ
  | 0 => if m = 0 then 1 else 0
  | i+1 => countLine m u i + if u*(i+1)^2 = m then 2 else 0

def countPlane (m u v : ℕ) : ℕ → ℕ
  | 0 => countLine m u (Nat.sqrt m)
  | i+1 => countPlane m u v i +
      if v*(i+1)^2 ≤ m then 2*countLine (m-v*(i+1)^2) u (Nat.sqrt m) else 0

def countSpace (m u v w : ℕ) : ℕ → ℕ
  | 0 => countPlane m u v (Nat.sqrt m)
  | i+1 => countSpace m u v w i +
      if w*(i+1)^2 ≤ m then 2*countPlane (m-w*(i+1)^2) u v (Nat.sqrt m) else 0

def ternary (m u v w : ℕ) : ℕ := countSpace m u v w (Nat.sqrt m)
def countA (n : ℕ) : ℕ := ternary n 1 2 32
def countB (n : ℕ) : ℕ := ternary n 1 2 8
def countC (n : ℕ) : ℕ := ternary n 2 8 64
def countD (n : ℕ) : ℕ := ternary n 2 8 16

def counts (n : ℕ) : ℕ × ℕ :=
  if n % 2 = 1 then (countA n, countB n) else (countC n, countD n)

def Criterion (n : ℕ) : Prop := 2*(counts n).1 = (counts n).2

/-- Arithmetic and analytic data for one curve. The value is central. -/
structure StrongBSD (t d : ℚ) where
  rank : ℕ
  orderAtOne : ℕ
  valueAtOne : ℝ
  rootNumber : ℤ
  Sha : Type
  shaGroup : AddCommGroup Sha
  finiteSha : Finite Sha
  rankSpec : 0 < rank ↔ ∃ P : (curve t d).Point, ¬IsOfFinAddOrder P
  rankOrder : rank = orderAtOne
  vanishing : valueAtOne = 0 ↔ 0 < orderAtOne
  parity : rootNumber = (-1)^rank

/-- The period factor includes the normalization for the parity of n. -/
structure TunnellIdentity (n : ℕ) (L : ℝ) where
  factor : ℝ
  positive : 0 < factor
  waldspurger : L = factor * (2*(counts n).1 - ((counts n).2 : ℝ))^2

def rightSign (n : ℕ) : ℤ := if n % 8 ∈ [5,6,7] then -1 else 1

/-- Normalized prime weights for a specified Frobenius class. The
predicate includes all exclusions and any central splitting conditions.
The endpoint estimates are the analytic input under Dedekind ERH. -/
structure DedekindWindow (P : ℕ → Prop) (X H : ℕ) (E : ℝ) where
  weight : ℕ → ℝ
  support : ∀ q, weight q ≠ 0 → q.Prime ∧ P q
  left : ∑ q ∈ Finset.range (X+1), weight q ≤ (X:ℝ)+E
  right : (X:ℝ)+H-E ≤ ∑ q ∈ Finset.range (X+H+1), weight q

def heightQ (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- Independent directions with a uniform multiplicative x-height bound. Only the
existence of a bounded independent direction is needed downstream. -/
structure EffectiveGenerators (t d : ℚ) (rank bound : ℕ) where
  basis : Fin rank → (curve t d).Point
  infiniteOrder : ∀ i, ¬IsOfFinAddOrder (basis i)
  ceiling : ∀ i, heightQ ((basis i).xRep 0) ≤ bound


end CongruentNumbersAndThetaLifting
