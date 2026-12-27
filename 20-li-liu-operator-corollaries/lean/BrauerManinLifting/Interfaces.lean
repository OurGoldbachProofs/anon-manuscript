import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BrauerManinLifting.Window
noncomputable section
def height (N X : ℕ) := Real.log (2 * (N:ℝ) * X)

def primes (N : ℕ) (C : ℕ → Prop) (x : ℕ) := by
  classical
  exact (Finset.range (x+1)).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ C q)

def interval (N : ℕ) (C : ℕ → Prop) (X : ℕ) :=
  primes N C (2*X) \ primes N C X

def theta (N : ℕ) (C : ℕ → Prop) (x : ℕ) := ∑ q ∈ primes N C x, Real.log (q : ℝ)

/-- Normalized endpoint estimate after deleting prime powers and exclusions. -/
def Endpoints (N n X : ℕ) (δ : ℝ) (C : ℕ → Prop) :=
  ∀ t : ℕ, t = X ∨ t = 2*X →
    |theta N C t / δ - (t:ℝ)| ≤ 100 * n * √(X:ℝ) * height N X ^ 2

end
end BrauerManinLifting.Window


namespace BrauerManinLifting

/-- A single arithmetic model. The topology is the product topology for
weak approximation. The evaluation uses the proper unramified group. -/
structure Model (A B : Type) [TopologicalSpace A] [Zero B] where
  diagonal : Set A
  total : A → B

def Cut {A B : Type} [TopologicalSpace A] [Zero B] (M : Model A B) : Set A :=
  {a | M.total a = 0}

/-- A separate input for each identified compactification. -/
def Density {A B : Type} [TopologicalSpace A] [Zero B] (M : Model A B) : Prop :=
  closure M.diagonal = Cut M

/-- CTSSD, applied to the indicated smooth Châtelet model. -/
structure CTSSD {A B : Type} [TopologicalSpace A] [Zero B]
    (d : ℚ) (P : Polynomial ℚ) (M : Model A B) : Prop where
  degree : P.natDegree = 3 ∨ P.natDegree = 4
  separable : P.Separable
  nonsquare : ¬ IsSquare d
  approximation : Density M
  points : M.diagonal.Nonempty ↔ ∃ x y z : ℚ, y^2 - d*z^2 = P.eval x

/-- Sansuc for a given norm torsor, using the smooth proper model
and the open norm equation for existence. -/
structure Sansuc {A B : Type} [TopologicalSpace A] [Zero B]
    (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (c : ℚ) (M : Model A B) : Prop where
  nonzero : c ≠ 0
  approximation : Density M
  points : M.diagonal.Nonempty ↔ ∃ x : L, Algebra.norm ℚ x = c

/-- Local images of exterior squares, indexed by the active places. -/
noncomputable def localWedges {K G I : Type} [Field K] [AddCommGroup G] [Module K G]
    (D : I → Submodule K G) : Submodule K (⋀[K]^2 G) :=
  ⨆ i, LinearMap.range (exteriorPower.map 2 (D i).subtype)

/-- Tate's identification for the specified elementary abelian extension.
The input groups are respectively the knot and the approximation defect. -/
structure Tate {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Module (ZMod p) G]
    (D : I → Submodule (ZMod p) G) (H W : Type) [AddCommGroup H] [AddCommGroup W] where
  knot : H ≃+ ((⋀[ZMod p]^2 G) ⧸ localWedges D)
  defect : W ≃+ ↥(localWedges D)

/-- The analytic input concerns one conjugation-stable Frobenius test.
The discriminant support and any exclusions must divide a power of N. -/
structure GrenieMolteni (G : Type) [Group G] [Fintype G]
    (C : Finset G) (test : ℕ → Prop) (N X : ℕ) : Prop where
  large : 2 ≤ X
  normal : ∀ g h : G, h ∈ C → g*h*g⁻¹ ∈ C
  occupied : C.Nonempty
  estimate : Window.Endpoints N (Fintype.card G) X
    ((C.card : ℝ) / Fintype.card G) test

end BrauerManinLifting
