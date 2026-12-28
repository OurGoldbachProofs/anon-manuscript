module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace KneserPoulsenHigherLiftSystems

/- The two analytic inputs are equalities of real numbers. The measure in the
first input records wall power before truncation, including time and inverse
edge length. The second input is a perpendicular slicing identity. -/

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {ι : Type} [Fintype ι] {d : ℕ}

def event (meet : Bool) (f : ι → Prop) : Prop :=
  if meet then ∀ i, f i else ∃ i, f i

def liftedMass (k : ℕ) (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (s : ℝ) : ℝ :=
  MeasureTheory.volume.real {z : Space d × Space k |
    event meet fun i => ‖z.1 - p i‖ ^ 2 + ‖z.2‖ ^ 2 ≤ w i + s}

def baseMass (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (s : ℝ) : ℝ :=
  MeasureTheory.volume.real {x : Space d |
    event meet fun i => ‖x - p i‖ ^ 2 ≤ w i + s}

def oriented (meet : Bool) (a b : ℝ) : ℝ := if meet then b - a else a - b

def liftGain (k : ℕ) (meet : Bool) (p q : ι → Space d) (w : ι → ℝ) (s : ℝ) : ℝ :=
  oriented meet (liftedMass k meet p w s) (liftedMass k meet q w s)

def baseGain (meet : Bool) (p q : ι → Space d) (w : ι → ℝ) (s : ℝ) : ℝ :=
  oriented meet (baseMass meet p w s) (baseMass meet q w s)

/-- Realizability of every interior squared-distance table within a dimension budget. -/
def Fits (n : ℕ) (p q : ι → Space d) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 →
    ∃ (m : ℕ) (_ : m ≤ n) (z : ι → Space m), ∀ i j,
      ‖z i - z j‖ ^ 2 = (1 - t) * ‖p i - p j‖ ^ 2 + t * ‖q i - q j‖ ^ 2

/-- Integrated Csikós formula in ordered-pair convention. -/
def FirstVariation (k : ℕ) (meet : Bool) (p q : ι → Space d) (w : ι → ℝ) : Prop :=
  Fits (d + k) p q →
    ∃ ν : ι → ι → MeasureTheory.Measure ℝ,
      (∀ i j s, ν i j (Set.Iic s) ≠ ⊤) ∧
      ∀ s, liftGain k meet p q w s =
        ∑ i, ∑ j, (‖p i - p j‖ ^ 2 - ‖q i - q j‖ ^ 2) *
          (ν i j).real (Set.Iic s) / 4

/-- Fubini in two extra coordinates, with a common lower cutoff below zero. -/
def TwoSlice (meet : Bool) (p : ι → Space d) (w : ι → ℝ) (b : ℝ) : Prop :=
  Continuous (baseMass meet p w) ∧
    ∀ s, b < s → liftedMass 2 meet p w s =
      Real.pi * ∫ u in b..s, baseMass meet p w u

end KneserPoulsenHigherLiftSystems
