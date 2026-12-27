import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Window


/-- The place 0 denotes infinity. Finite places are indexed by rational primes. -/
abbrev Local := ℕ →₀ AddCircle (1 : ℚ)

abbrev Invariants := BrauerGroup.{0,0} ℚ → Local

def total (v : Local) : AddCircle (1 : ℚ) := v.sum (fun _ u => u)

def br {F : Type} [Field F] (A : CSA.{0,0} F) : BrauerGroup.{0,0} F :=
  Quotient.mk (Brauer.CSA_Setoid F) A

def ground (F : Type) [Field F] : CSA.{0,0} F := { toAlgCat := AlgCat.of F F }

/-- Index via a division representative in the matrix-equivalence class. -/
def HasIndex {F : Type} [Field F] (c : BrauerGroup.{0,0} F) (n : ℕ) : Prop :=
  ∃ D : CSA.{0,0} F, br D = c ∧ (∀ x : D, x ≠ 0 → IsUnit x) ∧ Module.finrank F D = n^2

/-- Normalized local invariants respect tensor products and detect global splitting. -/
def Comparison (inv : Invariants) : Prop :=
  (∀ A B C : CSA.{0,0} ℚ, Nonempty (C ≃ₐ[ℚ] TensorProduct ℚ A B) →
    inv (br C) = inv (br A) + inv (br B)) ∧
  (∀ c, inv c = 0 ↔ c = br (ground ℚ))

def Reciprocity (inv : Invariants) : Prop := ∀ c, total (inv c) = 0

def Existence (inv : Invariants) : Prop :=
  ∀ v : Local, (∀ p, p ≠ 0 → ¬ p.Prime → v p = 0) →
    2 • v 0 = 0 → total v = 0 → ∃ c, inv c = v

/-- The global-field index theorem in divisibility form. -/
def GlobalIndex (inv : Invariants) : Prop :=
  ∀ c, ∃ d : ℕ, HasIndex c d ∧ ∀ n : ℕ, d ∣ n ↔ n • inv c = 0

/-- A Grassmann chart for right ideals of dimension d in a degree d algebra. -/
def IdealChart {F K : Type} [Field F] [Field K] [Algebra F K] {d : ℕ}
    {B : CSA.{0,0} F} (e : Module.Basis (Fin (d*d)) F B) (pivot : Fin d ↪ Fin (d*d))
    (u : Fin d × Fin (d*d) → K) : Prop :=
  (∀ i j, u (i, pivot j) = if i = j then 1 else 0) ∧
  let row : Fin d → TensorProduct F K B :=
    fun i => ∑ j, TensorProduct.tmul F (u (i,j)) (e j)
  ∀ i (t : TensorProduct F K B), row i * t ∈ Submodule.span K (Set.range row)

/-- A generic point of that chart generates its function field. -/
def SBField {F : Type} [Field F] (B : CSA.{0,0} F) (E : Type) [Field E] [Algebra F E] : Prop :=
  ∃ (d : ℕ) (e : Module.Basis (Fin (d*d)) F B) (pivot : Fin d ↪ Fin (d*d))
    (u : Fin d × Fin (d*d) → E), IdealChart e pivot u ∧
    IntermediateField.adjoin F (Set.range u) = ⊤ ∧
    ∀ P : MvPolynomial (Fin d × Fin (d*d)) F, MvPolynomial.aeval u P = 0 →
      ∀ (K : Type) [Field K] [Algebra F K] (v : Fin d × Fin (d*d) → K),
        IdealChart e pivot v → MvPolynomial.aeval v P = 0

def ExtendedIndex {F : Type} [Field F] (D : CSA.{0,0} F)
    (E : Type) [Field E] [Algebra F E] (n : ℕ) : Prop :=
  ∃ C : CSA.{0,0} E, Nonempty (C ≃ₐ[E] TensorProduct F E D) ∧ HasIndex (br C) n

/-- Schofield–van den Bergh index reduction, with the infinite gcd specified by divisors. -/
def IndexReduction {F : Type} [Field F] (B : CSA.{0,0} F) (E : Type) [Field E] [Algebra F E] :
    Prop :=
  SBField B E → ∀ (D : CSA.{0,0} F) (t : ℕ → CSA.{0,0} F) (f : ℕ → ℕ),
    t 0 = D → (∀ r, Nonempty (t (r+1) ≃ₐ[F] TensorProduct F (t r) B)) →
    (∀ r, HasIndex (br (t r)) (f r)) →
    ∃ d : ℕ, ExtendedIndex D E d ∧ ∀ n, n ∣ d ↔ ∀ r, n ∣ f r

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
end CentralSimpleAlgebrasAndCubics
end
