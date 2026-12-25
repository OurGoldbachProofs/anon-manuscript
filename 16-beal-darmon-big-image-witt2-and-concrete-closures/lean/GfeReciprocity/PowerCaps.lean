import GfeReciprocity.PowerSumCert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerSumCert

/-- Rational endpoints computed with no transcendental operations. -/
def lower (x : ℚ) (n : ℕ) : ℚ :=
  let t := (x - 1) / (x + 1)
  ∑ k ∈ Finset.range n, 2 * (1 / (2 * (k : ℚ) + 1)) * t ^ (2 * k + 1)

def upper (x : ℚ) (n : ℕ) : ℚ :=
  let t := (x - 1) / (x + 1)
  lower x n + 2 / (2 * (n : ℚ) + 1) * t ^ (2 * n + 1) / (1 - t * t)

theorem log_interval (x : ℚ) (hx : 1 ≤ x) (n : ℕ) :
    (lower x n : ℝ) ≤ Real.log x ∧ Real.log x ≤ (upper x n : ℝ) := by
  have h := ln_bounds x (by exact_mod_cast hx) n
  unfold upper lower
  dsimp only
  push_cast
  exact h

theorem certified_log (x : ℚ) (n : ℕ) {lo hi : ℚ} (hx : 1 ≤ x)
    (hlo : lo ≤ lower x n) (hhi : upper x n ≤ hi) :
    (lo : ℝ) ≤ Real.log x ∧ Real.log x ≤ (hi : ℝ) := by
  obtain ⟨hl, hu⟩ := log_interval x hx n
  exact ⟨le_trans (by exact_mod_cast hlo) hl, le_trans hu (by exact_mod_cast hhi)⟩

def lo2 : ℚ := 693147 / 1000000
def hi2 : ℚ := 693148 / 1000000
def hi3 : ℚ := 1098614 / 1000000

theorem log_two : (lo2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (hi2 : ℝ) := by
  simpa using certified_log 2 7 (lo := lo2) (hi := hi2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem log_scaled {a hi : ℚ} (k : ℕ) (ha : 1 ≤ a / 2 ^ k)
    (hc : upper (a / 2 ^ k) 7 + k * hi2 ≤ hi) : Real.log a ≤ (hi : ℝ) := by
  have hi' := (log_interval _ ha 7).2
  have ha' : 0 < (a : ℝ) := by
    have : 0 < a := by simpa using lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) ha
    exact_mod_cast this
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Real.log_div ha'.ne' (by positivity),
    Real.log_pow] at hi'
  have hc' : (upper (a / 2 ^ k) 7 : ℝ) + k * (hi2 : ℝ) ≤ hi := by exact_mod_cast hc
  linarith only [hc', hi', mul_le_mul_of_nonneg_left log_two.2 (Nat.cast_nonneg (α := ℝ) k)]

theorem log_three : Real.log 3 ≤ (hi3 : ℝ) := by
  simpa using log_scaled (a := 3) (hi := hi3) 1 (by decide +kernel) (by decide +kernel)

def ell : Fin 4 → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 11
  | 3 => 13

def hiEll : Fin 4 → ℚ
  | 0 => 1609440 / 1000000
  | 1 => 1945913 / 1000000
  | 2 => 2397899 / 1000000
  | 3 => 2564954 / 1000000

theorem log_ell (i : Fin 4) : Real.log (ell i) ≤ (hiEll i : ℝ) := by
  fin_cases i
  · simpa [ell] using log_scaled (a := 5) (hi := hiEll 0) 2 (by decide +kernel) (by decide +kernel)
  · simpa [ell] using log_scaled (a := 7) (hi := hiEll 1) 2 (by decide +kernel) (by decide +kernel)
  · simpa [ell] using log_scaled (a := 11) (hi := hiEll 2) 3 (by decide +kernel) (by decide +kernel)
  · simpa [ell] using log_scaled (a := 13) (hi := hiEll 3) 3 (by decide +kernel) (by decide +kernel)


/-- Row index in [5,7,11,13]. Column v is one less than the bucket number
in the paper. In particular v = 3 means valuation zero or at least four. -/
def L (i v : Fin 4) (cube : Bool) : ℕ :=
  let row (a b c d : ℕ) :=
    match v with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
  match i, cube with
  | 0, false => row 72 60 48 36
  | 1, false => row 80 65 51 36
  | 2, false => row 90 72 54 36
  | 3, false => row 94 75 55 36
  | 0, true => row 109 92 75 57
  | 1, true => row 120 99 78 57
  | 2, true => row 135 109 83 57
  | 3, true => row 140 113 85 57

def xRate (cube : Bool) := (if cube then g else G) - 1 / 12
def dRate := b' + c - 1 / 6
def xLoss (v : Fin 4) : ℚ := (3 - (v.val : ℚ)) / 8
def dLoss (v : Fin 4) : ℚ := if v.val < 3 then 257 / 1000 else 0
def xExtra (cube : Bool) : ℚ := if cube then g else 0

def xUpper (i v : Fin 4) (cube : Bool) : ℚ :=
  368 / 1000 + (1 / 4 + 5 / 36) * hi3 - 31891 / 100000 +
    1 / 6 * hi2 + xLoss v * hiEll i + xExtra cube * hi2

def dUpper (i v : Fin 4) : ℚ :=
  313 / 1000 + (1 / 4 + 7 / 78) * hi3 - 25604 / 100000 -
    306 / 1000 * lo2 + b' * hi2 + dLoss v * hiEll i

theorem check_table (i v : Fin 4) (cube : Bool) :
    xUpper i v cube ≤ xRate cube * (L i v cube * lo2) ∧
    (cube = true → dUpper i v ≤ dRate * (L i v cube * lo2)) := by
  fin_cases i <;> fin_cases v <;> cases cube <;> decide +kernel

/-- Equations (15) and (16), with their distinct log 2 adjustments. -/
def Xbound (M : ℕ) (i v : Fin 4) (cube : Bool) : Prop :=
  (xRate cube : ℝ) * Real.log M <
    368 / 1000 + (1 / 4 + 5 / 36) * Real.log 3 - 31891 / 100000 +
    1 / 6 * Real.log 2 + xLoss v * Real.log (ell i) + xExtra cube * Real.log 2

def Dbound (M : ℕ) (i v : Fin 4) : Prop :=
  (dRate : ℝ) * Real.log M <
    313 / 1000 + (1 / 4 + 7 / 78) * Real.log 3 - 25604 / 100000 -
    306 / 1000 * Real.log 2 + b' * Real.log 2 + dLoss v * Real.log (ell i)

/-- The only analytic inputs here are the displayed real inequalities.
A binary cutoff for all 32 entries follows by verified rational arithmetic. -/
theorem binary_caps {M : ℕ} (hM : 0 < M) (i v : Fin 4) (cube : Bool)
    (h : Xbound M i v cube ∨ cube = true ∧ Dbound M i v) :
    M < 2 ^ L i v cube := by
  obtain ⟨hx, hd⟩ := check_table i v cube
  obtain ⟨hlo, hhi⟩ := log_two
  have he := log_ell i
  have ht := log_three
  rcases h with h | ⟨hc, h⟩
  · have r : 0 < xRate cube := by cases cube <;> decide +kernel
    apply cap_of_rate hM _ r hlo _ hx
    refine h.trans_le ?_
    unfold xUpper
    push_cast
    have hx₁ : 0 ≤ (xLoss v : ℝ) := by
      have hq : 0 ≤ xLoss v := by fin_cases v <;> decide +kernel
      exact_mod_cast hq
    have hx₂ : 0 ≤ (xExtra cube : ℝ) := by
      have hq : 0 ≤ xExtra cube := by cases cube <;> decide +kernel
      exact_mod_cast hq
    gcongr
  · apply cap_of_rate hM _ (by decide +kernel : 0 < dRate) hlo _ (hd hc)
    refine h.trans_le ?_
    unfold dUpper
    push_cast
    have hd₁ : 0 ≤ (b' : ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ b')
    have hd₂ : 0 ≤ (dLoss v : ℝ) := by
      have hq : 0 ≤ dLoss v := by fin_cases v <;> decide +kernel
      exact_mod_cast hq
    gcongr

#print axioms check_table
#print axioms binary_caps
#print axioms log_interval
#print axioms certified_log
#print axioms log_two
#print axioms log_scaled
#print axioms log_three
#print axioms log_ell
end PowerSumCert
