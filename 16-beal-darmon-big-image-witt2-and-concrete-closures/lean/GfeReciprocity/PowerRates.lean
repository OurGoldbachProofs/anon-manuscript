import GfeReciprocity.PowerCaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace PowerSumCert

/-- Rational data for the isolated gain formula. Use an upper bound s
for the flag charge. The coordinates are contact, derivative, weight, charge. -/
structure Row where
  c : ℚ
  d : ℚ
  w : ℚ
  s : ℚ

def s₀ : ℚ := 71921 / 1000000
def s₁ : ℚ := 621227 / 1000000
def Row.z₁ (x : Row) := min 2 (x.d / x.w)
def Row.z₂ (x : Row) := x.c / x.w
def Row.x₁ (x : Row) := x.d / x.w
def Row.x₂ (x : Row) := min 4 ((2 * x.c - x.d) / x.w)

/-- D, including the two low short-flag orders. In this latter case the
two-layer integral is d/2 over [1,2] and the one-layer integral is unchanged. -/
def dArg (x : Row) := if x.d ≤ 0 then x.z₂ else x.z₁ * x.z₂
def dFirst (x : Row) :=
  if x.d ≤ 0 then x.d / 2 else x.w - x.w * x.z₁ / 2

noncomputable def dGain (x : Row) : ℝ :=
  10 / 13 * ((x.w : ℝ) * (Real.log (dArg x) - Real.log 10 / 2 - x.s)
    + dFirst x + x.w - (x.c : ℝ) / 5)

def dCert (x : Row) : ℚ :=
  10 / 13 * (x.w * (lower (dArg x) 24 - upper 10 24 / 2 - x.s)
    + dFirst x + x.w - x.c / 5)

theorem dCert_le (x : Row) (hw : 0 < x.w) (ha : 1 ≤ dArg x) :
    (dCert x : ℝ) ≤ dGain x := by
  have h₁ := (log_interval _ ha 24).1
  have h₂ : Real.log 10 ≤ (upper 10 24 : ℝ) := by
    simpa using (log_interval 10 (by decide +kernel) 24).2
  have hw' : 0 < (x.w : ℝ) := by exact_mod_cast hw
  unfold dCert dGain
  push_cast
  gcongr

/-- X black-box expression after evaluating the isolated integral. -/
def xArg (x : Row) := x.x₁ * x.x₂ / 4
noncomputable def xGain (x : Row) : ℝ :=
  2 / 3 * ((x.w : ℝ) * (Real.log (xArg x) - x.s)
    + x.w + (2 * x.c - x.d) / (x.x₂ : ℝ) - (x.c : ℝ) / 2)
def xCert (x : Row) : ℚ :=
  2 / 3 * (x.w * (lower (xArg x) 12 - x.s)
    + x.w + (2 * x.c - x.d) / x.x₂ - x.c / 2)

theorem xCert_le (x : Row) (hw : 0 < x.w) (ha : 1 ≤ xArg x) :
    (xCert x : ℝ) ≤ xGain x := by
  have h₁ := (log_interval _ ha 12).1
  have hw' : 0 < (x.w : ℝ) := by exact_mod_cast hw
  unfold xCert xGain
  push_cast
  gcongr

/-- Correct mass of the short D flags, then the long flags. -/
def Drow : Fin 12 → Row
  | 0 => ⟨1, 1, 50 / 100, s₀⟩
  | 1 => ⟨1 / 2, -1 / 2, 147 / 1000, s₀⟩
  | 2 => ⟨1, 0, 294 / 1000, s₀⟩
  | 3 => ⟨3 / 2, 1 / 2, 47 / 100, s₀⟩
  | 4 => ⟨2, 1, 77 / 100, s₀⟩
  | 5 => ⟨5 / 2, 3 / 2, 1050 / 1000, s₀⟩
  | 6 => ⟨3, 2, 1329 / 1000, s₀⟩
  | 7 => ⟨7 / 2, 5 / 2, 1603 / 1000, s₀⟩
  | 8 => ⟨1, 1, 34 / 100, s₁⟩
  | 9 => ⟨3 / 2, 1 / 2, 36 / 100, s₁⟩
  | 10 => ⟨2, 1, 58 / 100, s₁⟩
  | 11 => ⟨5 / 2, 3 / 2, 798 / 1000, s₁⟩

def Dtarget : Fin 12 → ℚ
  | 0 => 29349 / 100000
  | 1 => -1561 / 10000
  | 2 => 72 / 1000
  | 3 => 3 * (9989 / 100000)
  | 4 => 4 * b
  | 5 => 5 * (1309 / 10000)
  | 6 => 6 * (13557 / 100000)
  | 7 => 7 * (13836 / 100000)
  | 8 => 107545 / 1000000
  | 9 => 3 * (4202 / 100000)
  | 10 => 4 * c
  | 11 => 5 * (5326 / 100000)

theorem d_breakpoints (i : Fin 12) :
    let x := Drow i
    0 < x.w ∧ 2 * x.w ≤ x.c ∧ (0 < x.d → 1 ≤ x.z₁ ∧ x.z₁ ≤ 2) ∧
    2 ≤ x.z₂ ∧ x.z₂ ≤ 5 ∧ 1 ≤ dArg x ∧ Dtarget i < dCert x := by
  dsimp only
  fin_cases i <;> decide +kernel

theorem d_rates (i : Fin 12) : (Dtarget i : ℝ) < dGain (Drow i) := by
  obtain ⟨hw, -, -, -, -, ha, h⟩ := d_breakpoints i
  exact lt_of_lt_of_le (by exact_mod_cast h) (dCert_le _ hw ha)

/-- K is 1 for the unit increment, then the respective orders 3 to 6. -/
def orderX : Fin 5 → ℚ
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 6

def Xrow (i : Fin 5) (long : Bool) : Row :=
  let k := orderX i
  let w : ℚ := match i with
    | 0 => if long then 37 / 100 else 48 / 100
    | 1 => if long then 104 / 100 else 136 / 100
    | 2 => if long then 142 / 100 else 187 / 100
    | _ => (if long then 36649 / 100000 else 48234 / 100000) *
        ((k * k - 1) / k + 1 / (2 * k))
  ⟨k, if i = 0 then 1 else k - 1, w, if long then s₁ else s₀⟩

def Xtarget : Fin 5 → ℚ
  | 0 => T
  | 1 => g
  | 2 => G
  | 3 => 11055 / 100000
  | 4 => 11177 / 100000

theorem x_breakpoints (i : Fin 5) (long : Bool) :
    let x := Xrow i long
    0 < x.w ∧ 2 * x.w ≤ x.c ∧ 1 ≤ x.x₁ ∧ x.x₁ ≤ x.x₂ ∧
      x.x₂ ≤ 4 ∧ 1 ≤ xArg x := by
  dsimp only
  fin_cases i <;> cases long <;> decide +kernel

theorem x_rates (i : Fin 5) :
    4 * (orderX i : ℝ) * Xtarget i < xGain (Xrow i false) + xGain (Xrow i true) := by
  have h (l : Bool) := xCert_le _ (x_breakpoints i l).1 (x_breakpoints i l).2.2.2.2.2
  have hc : 4 * orderX i * Xtarget i < xCert (Xrow i false) + xCert (Xrow i true) := by
    fin_cases i <;> decide +kernel
  exact lt_of_lt_of_le (by exact_mod_cast hc) (add_le_add (h false) (h true))

/-- Quantitative losses used when shifting the good-order test to 2 or 3. -/
theorem rate_margins :
    (∀ i : Fin 5, 3 ≤ i.val → Xtarget i < T ∧
      orderX i * Xtarget i ≤ 3 * G + (orderX i - 3) * T) ∧
    (∀ i : Fin 12, 5 ≤ i.val → i.val ≤ 7 →
      let k := (i.val : ℚ)
      Dtarget i < k * Dtarget 0 / 2 ∧ Dtarget i - 4 * b - (k - 4) * Dtarget 0 / 2 ≤ 41 / 1000 ∧
      Dtarget i - 7 / 78 ≤ 1 / 2 + Dtarget ⟨i.val - 3, by omega⟩) ∧
    Dtarget 11 < 5 * Dtarget 8 / 2 ∧ Dtarget 11 - 4 * c - Dtarget 8 / 2 ≤ 9 / 1000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel

#print axioms dCert_le
#print axioms xCert_le
#print axioms d_breakpoints
#print axioms d_rates
#print axioms x_breakpoints
#print axioms x_rates
#print axioms rate_margins
end PowerSumCert
