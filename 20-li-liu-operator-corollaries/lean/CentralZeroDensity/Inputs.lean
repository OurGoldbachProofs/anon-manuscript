module

public import Mathlib

@[expose] public section

namespace CentralZeroDensity.Inputs
noncomputable section

def PrimitiveGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

def phase (x : ℝ) := Complex.exp (2*Real.pi*Complex.I*x)

def centre (q a : ℕ) : ℂ :=
  (∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q),
    phase (a * (b:ℝ) / q)) / (q.totient : ℂ)

/-- The inclusive integer interval is fixed for every numerator. -/
def gridSum (l r q a : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc l r, ((ArithmeticFunction.vonMangoldt n : ℂ) *
    phase (n * ((a:ℝ)/q)) - centre q a) * phase (n*β)

def Grid (X C : ℝ) : Prop :=
  ∀ l r q : ℕ, X/4 ≤ l → (r:ℝ) ≤ 2*X → 1 ≤ q → (q:ℝ) ≤ X →
  ∀ Δ : ℝ, 1/X ≤ Δ → Δ ≤ 1/2 →
    ∑ a ∈ Finset.range q, (∫ β in -Δ..Δ,
      ‖gridSum l r q a β‖^2 + ‖deriv (gridSum l r q a) β / (X:ℂ)‖^2) ≤ C*q*X*Δ

def GridTask : Prop :=
  PrimitiveGRH → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 8 ≤ X → Grid X (C*Real.log (3*X)^8)

def ShortArc (D : ℝ → ℂ) (X H C : ℝ) : Prop :=
  ∀ t : ℝ, IntervalIntegrable (fun x => ‖D x‖^2) MeasureTheory.volume t (t+1/H) ∧
    (∫ x in t..t+1/H, ‖D x‖^2) ≤ C*X/Real.sqrt H

/-- Fourier large sieve in dual form, using circular distance. -/
def Sampling (C : ℝ) : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (s : Finset ℝ) (c : ℝ → ℂ) (m n : ℕ),
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ j : ℤ, δ ≤ |x-y-j|) →
    ∑ k ∈ Finset.Ico m (m+n), ‖∑ x ∈ s, c x * phase (k*x)‖^2 ≤
      C*(n+1/δ)*∑ x ∈ s, ‖c x‖^2

abbrev Circle1 := AddCircle (1:ℝ)

def Fourth (F : Circle1 → ℂ) (M : ℝ) : Prop :=
  ∀ z : Circle1, MeasureTheory.Integrable (fun x => ‖F (x+z)‖^4) AddCircle.haarAddCircle ∧
    (∫ x, ‖F (x+z)‖^4 ∂AddCircle.haarAddCircle) ≤ M

def crossEnergy (F G : Circle1 → ℂ) (z : Circle1) :=
  ∫ x, ‖F (x+z)‖^2 * ‖G x‖^2 ∂AddCircle.haarAddCircle

/-- E is the unnormalised squared error. B pays all model and mixed terms.
The kernel is positive with its actual mass, not mass one. -/
structure Transfer (F G : Circle1 → ℂ) (K : Circle1 → ℝ) (E B C h : ℝ) : Prop where
  positive : ∀ z, 0 ≤ K z
  integrable : MeasureTheory.Integrable K AddCircle.haarAddCircle
  mass : (∫ z, K z ∂AddCircle.haarAddCircle) = h
  inner : ∀ z, MeasureTheory.Integrable
    (fun x => ‖F (x+z)‖^2 * ‖G x‖^2) AddCircle.haarAddCircle
  outer : MeasureTheory.Integrable (fun z => K z * crossEnergy F G z) AddCircle.haarAddCircle
  bessel : E ≤ C*(∫ z, K z * crossEnergy F G z ∂AddCircle.haarAddCircle) + B

theorem weighted_fourth {F G : Circle1 → ℂ} {K : Circle1 → ℝ} {E B C h M : ℝ}
    (hc : 0 ≤ C) (f : Fourth F M) (g : Fourth G M) (t : Transfer F G K E B C h) :
    E ≤ C*(h*M)+B := by
  have g0 := g 0
  simp only [add_zero] at g0
  have hpoint (z : Circle1) : crossEnergy F G z ≤ M := by
    have fi := f z
    unfold crossEnergy
    refine (MeasureTheory.integral_mono (t.inner z) ((fi.1.add g0.1).div_const 2)
      (fun x => ?_)).trans ?_
    · simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (‖F (x+z)‖^2 - ‖G x‖^2)]
    · simp only [Pi.add_apply]
      rw [MeasureTheory.integral_div, MeasureTheory.integral_add fi.1 g0.1]
      linarith only [fi.2,g0.2]
  have hout := MeasureTheory.integral_mono t.outer (t.integrable.mul_const M)
    (fun z => mul_le_mul_of_nonneg_left (hpoint z) (t.positive z))
  rw [MeasureTheory.integral_mul_const, t.mass] at hout
  exact t.bessel.trans (add_le_add_left (mul_le_mul_of_nonneg_left hout hc) _)

#print axioms weighted_fourth

end
end CentralZeroDensity.Inputs
