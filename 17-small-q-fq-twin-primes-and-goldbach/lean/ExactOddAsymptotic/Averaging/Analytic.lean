import Mathlib.Algebra.Polynomial.FieldDivision
import ExactOddAsymptotic.Averaging.Pencil
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Analytic

open Polynomial

variable {k : Type*} [Field k]

def monics (k : Type*) [Field k] (n : ℕ) : Set k[X] :=
  {f | f.Monic ∧ f.natDegree = n}

def factor (p f : k[X]) : Prop := p.Monic ∧ Irreducible p ∧ p ∣ f

def smooth (n : ℕ) (θ : ℝ) (f : k[X]) : Prop :=
  ∀ p, factor p f → (p.natDegree : ℝ) ≤ θ*n

def rough (n : ℕ) (κ : ℝ) (f : k[X]) : Prop :=
  ∀ p, factor p f → κ*n < (p.natDegree : ℝ)

def sameTop (h : ℕ) (f g : k[X]) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ h → i ≤ f.natDegree →
    f.coeff (f.natDegree - i) = g.coeff (g.natDegree - i)

def exactClass (b m anchor : k[X]) (d h : ℕ) : Set k[X] :=
  {f | f ∈ monics k (2*b.natDegree+d) ∧ m^5 ∣ f-anchor ∧ sameTop h f anchor ∧
       ∃ y, f = Pencil.wr b y}

/-- Bounded top and bottom prescriptions, in the primitive formulation. -/
def SmoothInput (k : Type*) [Field k] [Fintype k] [CharP k 5] : Prop :=
  ∀ (θ ε : ℝ), 0 < θ → 0 < ε → ∃ c κ₀ : ℝ, 0 < c ∧ 0 < κ₀ ∧
  ∀ κ : ℝ, 0 < κ → κ < κ₀ → ∀ bound : ℕ, ∃ N : ℕ, ∀ n ≥ N,
  ∀ (b m a : k[X]) (d h : ℕ), b.Monic → b.natDegree ≤ 2*n →
    Squarefree b → rough n κ b → m.Monic → m.natDegree + h ≤ bound →
    ε*n ≤ (d : ℝ) → d ≤ 2*n → d % 5 ≠ 4 →
    (exactClass b m a d h).Nonempty →
    c*κ^2*(exactClass b m a d h).ncard ≤
      (({f | f ∈ exactClass b m a d h ∧ smooth n θ f ∧ IsCoprime f b} : Set k[X]).ncard : ℝ)

/-- Character bound on one prime slot with leading conditions.
The top relation is read on padded coefficient lists. -/
def HayesInput (k : Type*) [Field k] [Fintype k] : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
  ∀ (g : k[X]) (h : ℕ) (χ : k[X] → ℂ), g.Monic →
    (∀ f, f.Monic → (χ f = 0 ↔ ¬IsCoprime f g)) →
    (∀ f r, f.Monic → r.Monic → χ (f*r) = χ f * χ r) →
    (∀ f r, f.Monic → r.Monic → g ∣ f-r →
      (∀ i : ℕ, 1 ≤ i → i ≤ h →
        (if i ≤ f.natDegree then f.coeff (f.natDegree-i) else 0) =
        (if i ≤ r.natDegree then r.coeff (r.natDegree-i) else 0)) → χ f = χ r) →
    (∃ f, f.Monic ∧ IsCoprime f g ∧ χ f ≠ 1) →
    ∀ (d : ℕ) (s : Finset k[X]), 0 < d →
      (∀ p, p ∈ s ↔ p ∈ monics k d ∧ Irreducible p) →
      Complex.normSq (∑ p ∈ s, χ p) ≤
        (C₀*(1+(g.natDegree : ℝ)+h))^2 * (Fintype.card k : ℝ)^d

def WeilInput (K : Type*) [Field K] [Fintype K] [CharP K 5] : Prop :=
  ∀ (χ : K → ℝ), χ 0 = 0 → (∀ x y, χ (x*y) = χ x * χ y) →
    (∀ x, x ≠ 0 → χ x ^ 2 = 1) → (∃ x, χ x = -1) →
    ∀ s : Finset K, s.Nonempty →
      (∑ x : K, χ (∏ a ∈ s, (x-a)))^2 ≤
        ((s.card : ℝ)-1)^2 * Fintype.card K

noncomputable def mobius (f : k[X]) : ℝ := by
  classical
  exact if Squarefree f then (-1)^({p | factor p f} : Set k[X]).ncard else 0

/-- The plain Möbius specialization, with the exact two binomial coefficients. -/
def SawinInput (k : Type*) [Field k] [Fintype k] : Prop :=
  ∀ (n m : ℕ) (g a : k[X]) (ap units residues : Finset k[X]),
    2 ≤ m → m ≤ n → g ∈ monics k m → Squarefree g → IsCoprime a g →
    (∀ f, f ∈ ap ↔ f ∈ monics k n ∧ g ∣ f-a) →
    (∀ f, f ∈ units ↔ f ∈ monics k n ∧ IsCoprime f g) →
    (∀ f, f ∈ residues ↔ f.natDegree < m ∧ IsCoprime f g) →
    |(∑ f ∈ ap, mobius f) - (∑ f ∈ units, mobius f) / (residues.card : ℝ)| ≤
      2 * ((Nat.choose (n+m-2) (2*m-2) : ℝ) +
        Nat.choose (n+m-2) (2*m-3) * Real.sqrt (Fintype.card k)) *
        Real.sqrt ((Fintype.card k : ℝ)^(n-m))

noncomputable def marked (j : ℕ) (f : k[X]) (s : Finset k[X]) : ℝ := by
  classical
  exact ∑ d ∈ s, if d.natDegree = j ∧ d ∣ f then mobius (f / d) else 0

/-- Progression estimate for a marked factor, restricted to the range used. -/
def MarkedInput (k : Type*) [Field k] [Fintype k] : Prop :=
  ∀ (n m j : ℕ) (g a : k[X]) (ap units residues divisors : Finset k[X]),
    2 ≤ m → m ≤ n → j < m → g ∈ monics k m → Squarefree g → IsCoprime a g →
    (∀ f, f ∈ ap ↔ f ∈ monics k n ∧ g ∣ f-a) →
    (∀ f, f ∈ units ↔ f ∈ monics k n ∧ IsCoprime f g) →
    (∀ f, f ∈ residues ↔ f.natDegree < m ∧ IsCoprime f g) →
    (∀ d, d ∈ divisors ↔ d ∈ monics k j) →
    |(∑ f ∈ ap, marked j f divisors) -
       (∑ f ∈ units, marked j f divisors) / (residues.card : ℝ)| ≤
      2 * ((Nat.choose m j : ℝ) * Nat.choose (n+m-2) (2*m-2) +
        Nat.choose (m-1) j * (Nat.choose (n+m-2) (2*m-3) : ℝ) *
        Real.sqrt (Fintype.card k)) * Real.sqrt ((Fintype.card k : ℝ)^(n-m))

end ExactOddAsymptotic.Averaging.Analytic
