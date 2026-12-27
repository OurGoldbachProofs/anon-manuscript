module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

def cubic (b : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, b⟩

abbrev pt (b : ℚ) := (cubic b).Point
abbrev E (n : ℕ) := pt (-432 * (n : ℚ)^2)
abbrev Ed (n : ℕ) := pt (16 * (n : ℚ)^2)

def CubeFree (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → n.factorization p < 3

def SumCubes (n : ℕ) : Prop := ∃ x y : ℚ, x^3 + y^3 = n

def localAway (p : ℕ) : ℤ := if p % 3 = 2 then -1 else 1

def localThree (n : ℕ) : ℤ :=
  if n % 9 ∈ ([1,3,6,8] : List ℕ) then -1 else 1

def sign (n : ℕ) : ℤ := -localThree n * ∏ p ∈ n.primeFactors, localAway p

def H (x : ℚ) : ℕ := max x.num.natAbs x.den

def xHeight {b : ℚ} : pt b → ℕ
  | .zero => 1
  | .some X _ _ => H X

structure StrongBSD where
  rank : ℕ → ℕ
  ordOne : ℕ → ℕ
  central : ℕ → ℂ
  root : ℕ → ℤ
  Sha : ℕ → Type
  group : ∀ n, AddCommGroup (Sha n)
  finite : ∀ n, Finite (Sha n)
  value : ∀ n, CubeFree n → (central n = 0 ↔ 0 < ordOne n)
  localProduct : ∀ n, CubeFree n → root n = sign n
  functional : ∀ n, CubeFree n → root n = (-1 : ℤ) ^ ordOne n
  bsd : ∀ n, CubeFree n → ordOne n = rank n
  mordellWeil : ∀ n, CubeFree n →
    (0 < rank n ↔ ∃ P : E n, ¬IsOfFinAddOrder P)

attribute [instance] StrongBSD.group StrongBSD.finite

structure EffectiveGenerators (D : StrongBSD) where
  ceiling : ℕ → ℕ
  small : ∀ n, CubeFree n → 0 < D.rank n →
    ∃ P : E n, ¬IsOfFinAddOrder P ∧ xHeight P ≤ ceiling n

def Splits (p q : ℕ) : Prop := ∃ a : ℕ, a^3 % q = p % q

/-- A one-prime window for complete splitting in the cyclotomic and cubic fields. -/
structure DedekindWindow where
  inertBound : ℕ → ℕ
  inert : ∀ L, ∃ p : ℕ, Nat.Prime p ∧ L < p ∧ p ≤ inertBound L ∧ p % 9 = 8
  upper : Finset ℕ → ℕ → ℕ
  supply : ∀ (S : Finset ℕ) (L : ℕ), (∀ p ∈ S, Nat.Prime p) →
    ∃ q : ℕ, Nat.Prime q ∧ L < q ∧ q ≤ upper S L ∧ q % 9 = 1 ∧
      ∀ p ∈ S, Splits p q ∧ Splits q p

/-- Arithmetic identification of a finite descent space and its pairing. -/
structure DescentData3 (V A : Type) [AddCommGroup V] [AddCommGroup A] (r : ℕ) where
  kummer : V →+ A
  image : ∀ a, (∃ v, kummer v = a) ↔ (3 : ℕ) • a = 0
  size : Nat.card kummer.ker = 3 ^ r
  ct : V →+ (V →+ ZMod 3)
  alternating : ∀ v, ct v v = 0
  vanishes : ∀ v a, kummer v = (3 : ℕ) • a → ct v = 0

abbrev Vector3 (d : ℕ) := Fin d → ZMod 3
abbrev Space (t r : ℕ) := Vector3 t × Vector3 t × Vector3 r
abbrev Form (V : Type) [AddCommGroup V] := V →+ (V →+ ZMod 3)


def param (S T : Finset ℕ) (q : ℕ) := (∏ p ∈ S, p) * (∏ p ∈ T, p) * q

def Compatible (S T : Finset ℕ) : Prop :=
  Disjoint S T ∧ (∀ p ∈ S, Nat.Prime p ∧ p%9 = 8) ∧
  (∀ l ∈ T, Nat.Prime l ∧ l%9 = 1 ∧ ∀ p ∈ S ∪ T, p ≠ l → Splits p l)

def Admissible (S T : Finset ℕ) (q : ℕ) : Prop :=
  Nat.Prime q ∧ q%9 = 2 ∧ q ∉ S ∪ T ∧ ∀ l ∈ T, ¬Splits q l

def Alternates {V : Type} [AddCommGroup V] (B : Form V) := ∀ v, B v v = 0

/-- Counting input for the central coordinates of a governing extension. -/
structure ArtinWindow (S T : Finset ℕ) (t r : ℕ) where
  tag : ℕ → Form (Space t r)
  upper : ℕ → ℕ
  mass : ℕ → ℕ
  loss : ℕ → ℕ
  margin : ∀ L, loss L < mass L
  estimate : ∀ L B, Alternates B → ∀ good : Finset ℕ,
    (∀ q, q ∈ good ↔ L < q ∧ q ≤ upper L ∧ Admissible S T q ∧ tag q = B) →
    mass L ≤ good.card + loss L

/-- Arithmetic comparison, separate from prime supply. -/
structure Comparison (D : StrongBSD) {S T : Finset ℕ} {t r : ℕ}
    (W : ArtinWindow S T t r) where
  fixedPart : Form (Space t r)
  alternating : Alternates fixedPart
  descent : ∀ q, Admissible S T q →
    DescentData3 (Space t r) (D.Sha (param S T q)) (D.rank (param S T q))
  change : ∀ q h, (descent q h).ct = fixedPart + W.tag q

noncomputable def freq (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter P).card / (N : ℝ)

def eligible (n : ℕ) := CubeFree n ∧ 3 ≤ n ∧ ¬Nat.Prime n
def negative (n : ℕ) := eligible n ∧ sign n = -1

/-- Density of the ambient set and cancellation of its signed count. -/
structure SignStatistics (δ : ℝ) : Prop where
  positive : 0 < δ
  total : Filter.Tendsto (freq eligible) Filter.atTop (nhds δ)
  balance : Filter.Tendsto (fun N => freq eligible N - 2*freq negative N)
    Filter.atTop (nhds 0)

end CubicTwistsAndSumOfTwoCubes
