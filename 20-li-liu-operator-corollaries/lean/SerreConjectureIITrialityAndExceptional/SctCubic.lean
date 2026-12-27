import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Tits

variable {K : Type} [Field K]
variable {A : Type} [Ring A] [Algebra K A]

structure Cubic (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : A → K
  tr : A →ₗ[K] K
  adj : A → A
  degree : tr 1 = 3
  central : ∀ x y, tr (x*y) = tr (y*x)
  reg : ∀ x, (∀ y, tr (x*y) = 0) → x = 0
  rev : ∀ x y, adj (x*y) = adj y * adj x
  mulL : ∀ x, adj x * x = N x • (1 : A)
  mulR : ∀ x, x * adj x = N x • (1 : A)
  mult : ∀ x y, N (x*y) = N x * N y
  normAdj : ∀ x, N (adj x) = (N x)^2
  hom : ∀ (r : K) x, N (r • x) = r^3 * N x
  normal : adj 1 = 1
  mixed : ∀ (r : K) x p,
    adj (r • adj x - p) =
    (r^2 * N x) • x + adj p + r • (x*p*x) - (r * tr (x*p)) • x

abbrev J (A : Type) := A × A × A

variable (C : Cubic K A)

def norm (t : K) (X : J A) : K :=
  C.N X.1 + t * C.N X.2.1 + t⁻¹ * C.N X.2.2 - C.tr (X.1 * X.2.1 * X.2.2)

def sharp (t : K) (X : J A) : J A :=
  (C.adj X.1 - X.2.1 * X.2.2, t⁻¹ • C.adj X.2.2 - X.1 * X.2.1, t • C.adj X.2.1 - X.2.2 * X.1)

def trace (X Y : J A) : K :=
  C.tr (X.1 * Y.1) + C.tr (X.2.1 * Y.2.2) + C.tr (X.2.2 * Y.2.1)

def cross (t : K) (X Y : J A) : J A := sharp C t (X+Y) - sharp C t X - sharp C t Y

def U (t : K) (X Y : J A) : J A := trace C X Y • X - cross C t (sharp C t X) Y

end SerreConjectureIITrialityAndExceptional.Tits
