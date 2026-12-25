import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] {n m : ℕ}

/-- Input matrices and the two columns of coefficients of the squared forms. -/
structure Pencil (K : Type) (n m : ℕ) where
  G : Matrix (Fin n) (Fin n) K
  B : Matrix (Fin m) (Fin n) K
  α : Fin n → K
  β : Fin n → K

namespace Pencil
variable (A : Pencil K n m)

def D (t : Fin n → K) (h : Fin m → K) :=
  A.B * Matrix.diagonal t + Matrix.diagonal h * A.B

def M (t : Fin n → K) :=
  Matrix.diagonal t * A.G + (Matrix.diagonal t * A.G).transpose + Matrix.diagonal t

/-- Append the one row defining H, so rank C = d + 1 for n > 0. -/
def C (t : Fin n → K) (h : Fin m → K) : Matrix (Option (Fin m)) (Fin n) K :=
  Matrix.of fun j i => match j with
    | none => 1
    | some l => A.D t h l i

/-- The bordered matrix has rank 2 rank C plus the rank on ker C.
    This avoids a choice of basis varying with the frequency. -/
def inStratum (d r : ℕ) (p : (Fin n → K) × (Fin m → K)) : Prop :=
  let c := A.C p.1 p.2
  c.rank = d + 1 ∧ (Matrix.fromBlocks (A.M p.1) c.transpose c 0).rank = 2 * (d + 1) + r ∧
  ∃ u x y : Fin n → K, (∀ i, u i ^ 2 = p.1 i) ∧ (∑ i, x i) = 0 ∧ (∑ i, y i) = 0 ∧
    (A.D p.1 p.2).mulVec x = A.B.mulVec (fun i => A.α i * u i) ∧
    (A.D p.1 p.2).mulVec y = A.B.mulVec (fun i => A.β i * u i) ∧
    ∀ j, A.B.mulVec x j ≠ 0 ∨ A.B.mulVec y j ≠ 0

noncomputable def count (d r : ℕ) := Nat.card {p // A.inStratum d r p}

end Pencil

/-- Finite-field frequency estimate (11) for one field and one size bound.
    A uniform proof can supply the same constant in all characteristic-two fields. -/
def PointCount (K : Type) [Field K] [Fintype K] [CharP K 2] (size C : ℕ) : Prop :=
  ∀ {n m : ℕ}, 0 < n → n + m ≤ size → ∀ (A : Pencil K n m) (d r : ℕ),
    d + r + 1 ≤ n → A.count d r ≤ C * Fintype.card K ^ (2*d + r + 1)

/-- Standalone community problem. -/
def UniformPointCount : Prop :=
  ∀ size : ℕ, ∃ C : ℕ, ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    PointCount K size C

end TwistCompatibility.Upstream.Frequency

/- The orthogonality task uses these graph definitions verbatim. -/
namespace TwistCompatibility.Upstream.Graph

abbrev V (K : Type*) := Fin 2 → K

section
variable {K : Type*} [CommRing K]

def pair (a b : V K) : K := a 0 * b 1 + a 1 * b 0

def quadric (s e : K) (v u : V K) : K :=
  pair v u + e * v 0 * v 1 + (u 0 + u 1 + s * (v 0 + v 1) + e * v 1)^2

end

/-- The same symplectic change of basis acts on both columns at each place.
The output is required to be a multiple of the given vector. -/
structure Data (K : Type*) [Field K] (k : ℕ) where
  e : Fin k → K
  s : Fin k → K
  W : Matrix (Fin k) (Fin k) K
  C : Fin k → V K ≃ₗ[K] V K
  line : V K
  symp : ∀ i a b, pair (C i a) (C i b) = pair a b
  reciprocity : ∀ i j, W i j + W j i = e i * e j + (if i = j then e i else 0)

variable {K : Type*} [Field K] {k : ℕ}

def row (l : Fin k → K) (v : Fin k → V K) : V K := ∑ i, l i • v i

namespace Data
variable (D : Data K k)

/-- The two columns vanish off the support. The quadratic constraints and
the nonzero-row condition are imposed only on the support. -/
def OnSupport (S : Finset (Fin k)) (v : Fin k → V K) : Prop :=
  (∀ i, i ∉ S → v i = 0) ∧ ∀ i ∈ S,
    quadric (D.s i) (D.e i) (D.C i (v i)) (D.C i (row (D.W i) v)) = 0 ∧
      (D.e i = 0 → row (D.W i) v ≠ 0)

/-- Counting space for the two independent copies after imposing the
vanishing of the sum of the two output vectors. -/
abbrev Copies (S : Finset (Fin k)) :=
  {p : (Fin k → V K) × (Fin k → V K) //
    D.OnSupport S p.1 ∧ D.OnSupport S p.2 ∧ row D.e p.1 + row D.e p.2 = 0}

end Data
end TwistCompatibility.Upstream.Graph

namespace TwistCompatibility.Upstream.Frequency
variable {K : Type} [Field K] [Fintype K] {n m k : ℕ}

/-- Orthogonality is used without absolute values until incompatible
frequencies have been removed. This is the resulting sum of (10). -/
noncomputable def budget (A : Pencil K n m) :=
  ∑ d : Fin (n+1), ∑ r : Fin (n+1),
    if d.val + r.val + 1 ≤ n then
      A.count d r * (2^m * Fintype.card K ^ (2*m + 2*(n-1-d.val)-r.val))
    else 0

/-- Step 3. On each support one must put the two copies into block form
and bound their orthogonality expansion by the sum of (10).
There is no frequency count or power saving built into this input. -/
def FourierEstimate (D : Graph.Data K k) : Prop :=
  ∀ S : Finset (Fin k), (∃ i ∈ S, D.e i ≠ 0) →
    ∃ n m : ℕ, 0 < n ∧ n + m = 2*S.card ∧
      ∃ A : Pencil K n m, Nat.card (D.Copies S) * Fintype.card K ^ (2*S.card) ≤ budget A

def UniformFourier : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] {k : ℕ} (D : Graph.Data K k),
    (∀ i, D.e i ^ 2 = D.e i) → (∀ i, D.e i = 0 → D.s i = 0) →
    (∀ i j, D.e i = 0 → D.e j = 0 → D.W i j = 0) → FourierEstimate D

end TwistCompatibility.Upstream.Frequency
