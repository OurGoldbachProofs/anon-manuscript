import TwistCompatibility.Elliptic.Phase

noncomputable section
namespace TwistCompatibility.Elliptic
open TwistCompatibility.Upstream.Graph

structure Ports (K : Type) [Field K] (n : ℕ) where
  E : (Fin n → K) →ₗ[K] V K
  F : (Fin n → K) →ₗ[K] V K
  h : (Fin n → K) →ₗ[K] V K
  c : (Fin n → K) →ₗ[K] V K

namespace Ports
variable {K : Type} [Field K] {k n : ℕ} (P : Ports K n) (D : Data K k) (f : Fin k → K)

/-- Symplectic pairing in coordinates (E,F,h,c), with a = E+h and b = F. -/
def Isotropic : Prop :=
  ∀ p q, pair (P.E p) (P.E q) + pair (P.E p) (P.h q) + pair (P.h p) (P.E q) +
    pair (P.F p) (P.c q) + pair (P.c p) (P.F q) = 0

def inject : Prop := ∀ p, P.E p = 0 → P.F p = 0 → p = 0

def regular : Prop := n = 2 ∧ P.inject ∧ P.E ≠ 0 ∧ P.F ≠ 0 ∧ P.E + P.F ≠ 0

def vertical : Prop := n = 1 ∧ P.E = 0 ∧ P.F = 0 ∧ P.h = 0 ∧ Function.Injective P.c

def upper : Prop := (∃ i, f i ≠ 0) ∧ ∀ i, D.e i = 0 → f i = 0

def Ready : Prop := P.Isotropic ∧ (P.regular ∨ (P.vertical ∧ upper D f))

def shift (b : K) : Ports K n := { P with F := P.F + b • P.c }

def adjusted (a b : K) : Ports K n := { P with F := P.F + a • P.h + b • P.c }

def input (p : Fin n → K) (v : Fin k → V K) (i : Fin k) :=
  row (D.W i) v + D.e i • P.h p + f i • P.c p

def site (p : Fin n → K) (v : Fin k → V K) (i : Fin k) (t : K) :=
  D.C i (P.input D f p v i) = (A (D.s i) (D.e i) t).mulVec (D.C i (v i))

def output (p : Fin n → K) (v : Fin k → V K) :=
  row D.e v = P.E p ∧ row f v = P.F p

def Good (z : Fin k → K) :=
  ∀ p v, P.output D f p v → (∀ i, P.site D f p v i (z i)) → v = 0 ∧ p = 0

def Avoid := ∃ z, P.Good D f z

def Normal (D : Data K k) :=
  (∀ i, D.s i = 0) ∧ (∀ i j, D.e i = 0 → D.e j = 0 → D.W i j = 0)

end Ports
end TwistCompatibility.Elliptic
