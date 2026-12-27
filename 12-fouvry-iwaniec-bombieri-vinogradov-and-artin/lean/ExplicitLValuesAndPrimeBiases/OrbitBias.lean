import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExplicitLValuesAndPrimeBiases.OrbitBias

def atom (s : ℚ) (j : ℕ) : ℚ :=
  1 / 8 + s * (if j % 5 = 0 then 2 else -(1 / 2))

def total (f : ℕ → ℚ) : ℚ := f 0 + f 1 + f 2 + f 3 + f 4

def count (s : ℚ) : ℚ := total (fun j => if 0 < atom s j then 1 else 0)

def energy (s : ℚ) : ℚ := total (fun j => (atom s j - 1 / 8) ^ 2)

theorem orbitCertificate :
    total (atom 1) = 5 / 8 ∧ total (atom (-1)) = 5 / 8 ∧
    energy 1 = 5 ∧ energy (-1) = 5 ∧ count 1 = 1 ∧ count (-1) = 4 := by
  decide +kernel

theorem failureOfMomentRule :
    ¬ ∃ f : ℚ → ℚ → ℚ, ∀ s : ℚ, f (total (atom s)) (energy s) = count s := by
  rintro ⟨f, hf⟩
  obtain ⟨a,b,c,d,e,g⟩ := orbitCertificate
  have h := hf 1
  have k := hf (-1)
  rw [a, c, e] at h
  rw [b, d, g, h] at k
  norm_num at k

def squareCode (q : Bool) (j : ℕ) : ℕ :=
  if j < 4 then 2 * (j % 2) else if q then 2 else 0

def roots (q : Bool) (z : ℕ) : ℕ :=
  ((List.range 8).filter fun j => squareCode q j == z).length

theorem twoGroups :
    roots true 0 = 2 ∧ roots true 2 = 6 ∧ roots false 0 = 6 ∧ roots false 2 = 2 := by
  decide +kernel

noncomputable def halfRace (a b : ℕ) (central : ℝ) : ℝ :=
  ((b : ℝ) - a) / 2 + central

theorem centreRaces (r : ℝ) :
    halfRace (roots true 0) (roots true 2) (-4 * r) = 2 - 4 * r ∧
    halfRace (roots false 0) (roots false 2) (-4 * r) = -2 - 4 * r := by
  obtain ⟨a,b,c,d⟩ := twoGroups
  rw [a,b,c,d]
  unfold halfRace
  constructor <;> push_cast <;> ring

theorem quaternionSwitch (r : ℝ) (hr : 1 ≤ r) :
    halfRace (roots true 0) (roots true 2) (-4 * r) < 0 := by
  rw [(centreRaces r).1]
  linarith

theorem traceSquare (t : ℝ) :
    2 * Real.cos (2 * t) = (4 * Real.cos t ^ 2 - 1) - 1 := by
  rw [Real.cos_two_mul]
  ring

theorem primeExtraction (allPowers square error r : ℝ)
    (ha : allPowers = -2 * r + error) (hs : square = -1) :
    allPowers - square = (1 - 2 * r) + error := by
  linarith

theorem rankSwitch (r : ℕ) (hr : 1 ≤ r) :
    (0 : ℝ) < 1 - 2 * (0 : ℝ) ∧ 1 - 2 * (r : ℝ) < 0 := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  constructor <;> linarith

theorem sameFrequency (m t : ℝ) (hm : 1 < m) :
    2 * m / (1 / 4 + t ^ 2) < 2 * m ^ 2 / (1 / 4 + t ^ 2) := by
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith only [hm]

theorem repeatedOrdinates (m t : ℝ) :
    2 * m ^ 2 / (1 / 4 + t ^ 2) = m * (2 * m / (1 / 4 + t ^ 2)) := by
  ring

end ExplicitLValuesAndPrimeBiases.OrbitBias
