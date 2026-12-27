module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

/-- The radial slits for the germ sqrt(A(1/z)) at infinity. -/
def slits (A : Polynomial ℤ) : Set ℂ :=
  {w | ∃ a : ℂ, Polynomial.aeval a A = 0 ∧ ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ w = t • a⁻¹}

/-- Dubinin's inequality, with an upper bound n on the arm count. -/
def Dubinin (cap : Set ℂ → ℝ) : Prop :=
  ∀ (A : Polynomial ℤ) (n : ℕ) (R : ℝ), A.coeff 0 = 1 → 0 < n → A.natDegree ≤ n →
    0 < R → (∀ a : ℂ, Polynomial.aeval a A = 0 → ‖a⁻¹‖ ≤ R) →
      0 ≤ cap (slits A) ∧ 4 * cap (slits A) ^ n ≤ R ^ n

def moments {R : Type*} [CommRing R] (N : ℕ) (f : PowerSeries R) :
    Matrix (Fin (N+1)) (Fin (N+1)) R :=
  fun i j => PowerSeries.coeff (i.val + j.val) f

/-- Archimedean determinant estimate for polynomial radicals at infinity. -/
def PolyaRadical (cap : Set ℂ → ℝ) : Prop :=
  ∀ (A : Polynomial ℤ) (f : PowerSeries ℤ), A.coeff 0 = 1 →
    f^2 = (A : PowerSeries ℤ) → ∀ b : ℝ, 0 < b → cap (slits A) < b →
      ∃ r : ℕ, ∀ N ≥ r, |((moments N f).det : ℝ)| ≤ b^(N^2)

/-- The same archimedean estimate for a fixed positive radical exponent. -/
def PolyaPower (p : ℕ) (cap : Set ℂ → ℝ) : Prop :=
  ∀ (A : Polynomial ℤ) (f : PowerSeries ℤ), A.coeff 0 = 1 →
    f^p = (A : PowerSeries ℤ) → ∀ b : ℝ, 0 < b → cap (slits A) < b →
      ∃ r : ℕ, ∀ N ≥ r, |((moments N f).det : ℝ)| ≤ b^(N^2)

def measure (P : Polynomial ℤ) : ℝ := P.mapMahlerMeasure (algebraMap ℤ ℂ)

def LehmerGap (c : ℝ) : Prop := 1 < c ∧ ∀ P : Polynomial ℤ, 1 < measure P → c ≤ measure P

/-- One inequality including the unselected denominator tail. -/
def NetGain (f : PowerSeries ℚ) : Prop :=
  ∃ (S : Finset ℕ) (ε : ℝ) (r : ℕ), (∀ p ∈ S, Nat.Prime p) ∧ 0 < ε ∧
    ∀ N ≥ r, let d := (moments N f).det
      d ≠ 0 → ε * (N : ℝ)^2 ≤ -Real.log |(d : ℝ)| +
        (∑ p ∈ S, (padicValRat p d : ℝ) * Real.log p) -
        ∑ p ∈ d.den.primeFactors \ S, (d.den.factorization p : ℝ) * Real.log p

/-- An arithmetic target with its nonvanishing obligation. -/
def GapInput (c : ℝ) (F : Polynomial ℤ → PowerSeries ℚ) : Prop :=
  ∀ P : Polynomial ℤ, 1 < measure P → measure P < c →
    (∀ r : ℕ, ∃ N ≥ r, (moments N (F P)).det ≠ 0) ∧ NetGain (F P)



end LehmerHedgehogAndHankelSystems

