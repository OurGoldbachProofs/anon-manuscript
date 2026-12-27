import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EquivariantIwasawaTwists.Window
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
end EquivariantIwasawaTwists.Window

namespace EquivariantIwasawaTwists
noncomputable section

/-- Order data on a specified complex point representation, with the image
of the chosen idempotent already taken. No leading coefficients are assumed. -/
structure ArtinOrders (G V ι : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (points : Representation ℂ G V) (degree : ι → ℕ)
    (simple : (i : ι) → Representation ℂ G (Fin (degree i) → ℂ)) where
  order : ι → ℕ
  formula : ∀ i, order i = Module.finrank ℂ ((simple i).IntertwiningMap points)

/-- A single localized instance. The ambient space must accommodate both
lattices in rational first cohomology. M models localized second cohomology. -/
structure KatoAt (p : ℕ) {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime]
    (V M : Type) [AddCommGroup V] [Module (Localization.AtPrime P) V]
    [AddCommGroup M] [Module (Localization.AtPrime P) M] where
  prime : p.Prime
  odd : 3 ≤ p
  codim : P.height = 1
  away : (2 : R) ∉ P
  first : Submodule (Localization.AtPrime P) V
  zeta : Submodule (Localization.AtPrime P) V
  contained : zeta ≤ first
  index : Module.length (Localization.AtPrime P)
    (first ⧸ zeta.comap first.subtype) = Module.length (Localization.AtPrime P) M

/-- Ordinary control with finite base Selmer group. All entries are valuations. -/
structure EulerData where
  constantTerm : ℕ
  sha : ℕ
  components : ℕ
  reduction : ℕ
  torsion : ℕ
  relation : constantTerm + 2*torsion = sha + components + 2*reduction

/-- The two families index ramified places upstairs, away from p. -/
structure KidaData (p : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] where
  prime : p.Prime
  odd : 3 ≤ p
  layers : ℕ
  degree : ℕ
  power : degree = p^layers
  splitIndex : ι → ℕ
  goodIndex : κ → ℕ
  splitPositive : ∀ i, 0 < splitIndex i
  goodPositive : ∀ i, 0 < goodIndex i
  baseLambda : ℕ
  topLambda : ℕ
  baseMu : ℕ
  topMu : ℕ
  vanishing : baseMu = 0 ∧ topMu = 0
  equality : topLambda = degree*baseLambda +
    (∑ i, (splitIndex i - 1)) + 2*(∑ j, (goodIndex j - 1))

end
end EquivariantIwasawaTwists
