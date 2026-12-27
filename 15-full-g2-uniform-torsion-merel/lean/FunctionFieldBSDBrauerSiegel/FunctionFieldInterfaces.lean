module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

/-- The entries are reciprocal roots divided by the central scale. -/
structure Spectrum (d : ℕ) where
  z : Fin d → ℂ
  unit : ∀ i, ‖z i‖ = 1

variable {d : ℕ}

def central (S : Spectrum d) : ℕ := (Finset.univ.filter fun i => S.z i = 1).card

def moment (S : Spectrum d) (k : ℕ) : ℝ := ∑ i, (S.z i ^ k).re

def regularFactor (z : ℂ) : ℝ := if z = 1 then 1 else ‖1 - z‖

def special (S : Spectrum d) : ℝ := ∏ i, regularFactor (S.z i)

/-- The integral monic characteristic polynomial in the reciprocal variable. -/
def IntegralSpectrum (S : Spectrum d) (q : ℕ) : Prop :=
  ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℂ) =
    ∏ i, (Polynomial.X - Polynomial.C ((q : ℂ) * S.z i))

def TraceBudget (S : Spectrum d) (C x : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → |moment S k| ≤ C * x ^ k

def window (d : ℕ) (x : ℝ) := ⌊Real.log d / Real.log x⌋₊

def slopeCost (C x : ℝ) := 2 * C * x / (x - 1) ^ 2

def rankCap (d : ℕ) (C x : ℝ) :=
  let L := Real.log d / Real.log x
  d / L + (2 + 4 * slopeCost C x) * d / L ^ 2

def logCap (d r m : ℕ) (C x : ℝ) : ℝ :=
  (d : ℝ) * ((2 + Real.log m) + C * x ^ 2 / (x - 1) ^ 2) / m + r * Real.log m

/-- Arithmetic inputs in degree units. H is the inverse Euler characteristic factor,
    D is the denominator evaluated at the centre, T and U are the two torsion orders. -/
structure BSDData (S : Spectrum d) where
  rank : ℕ
  H : ℝ
  D : ℝ
  T : ℕ
  U : ℕ
  tau : ℕ
  sha : ℕ
  R : ℝ
  hH : 0 < H
  hD : 0 < D
  hT : 0 < T
  hU : 0 < U
  htau : 0 < tau
  hsha : 0 < sha
  hR : 0 < R
  order : rank = central S
  leading : sha * R * tau = H * T * U / D * special S
  integralPairing : ∃ a : ℕ, 0 < a ∧ R * tau = a

/-- A is q raised to the Artin--Tate exponent. The determinant is absolute. -/
structure SurfaceData (S : Spectrum d) where
  rho : ℕ
  A : ℝ
  tors : ℕ
  brauer : ℕ
  disc : ℕ
  hA : 0 < A
  htors : 0 < tors
  hbrauer : 0 < brauer
  hdisc : 0 < disc
  order : rho = central S
  leading : (brauer : ℝ) * disc = A * tors ^ 2 * special S

theorem regularPositive (z : ℂ) : 0 < regularFactor z := by
  unfold regularFactor
  split
  · exact zero_lt_one
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ‹z ≠ 1›))

theorem specialPositive (S : Spectrum d) : 0 < special S :=
  Finset.prod_pos fun _ _ => regularPositive _

theorem centralBound (S : Spectrum d) : central S ≤ d := by
  simpa [central] using (Finset.card_filter_le (Finset.univ : Finset (Fin d)) fun i => S.z i = 1)

theorem centralSum (S : Spectrum d) :
    (∑ i, if S.z i = 1 then (1 : ℝ) else 0) = central S := by
  rw [Finset.sum_boole]
  rfl

theorem emptyProduct : special (d := 0) ⟨Fin.elim0, fun i => Fin.elim0 i⟩ = 1 := by
  simp [special]

#print axioms regularPositive
#print axioms specialPositive
#print axioms centralBound
#print axioms centralSum
#print axioms emptyProduct

end FunctionFieldBSDBrauerSiegel
