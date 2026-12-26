import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.SmallOddP.Prop28Audit

theorem cutoff {u v : ℚ} (hu : 1/3 ≤ u) (h : u < v) :
    ∃ d : ℚ, 1-u-v < d ∧ d < 1-2*u ∧ d < u ∧ 4*d < 1+u := by
  refine ⟨(2-3*u-v)/2, ?_⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem testCases :
    let u : ℚ := 7/20
    let v : ℚ := 47/100
    3 < 5*v+2*u ∧ 1-v = 1/20+12/25 ∧ 1-v = 3*(3/100)+44/100 ∧
    4*(1-u-v) > 1-v ∧ 1/20 < 1-u-v ∧ 3/100 < 1-u-v ∧
    1-u-v < 1/4 ∧ 1/4 < 1-2*u := by norm_num

/-- Uniform in the number of factors once the shortest has been selected. -/
theorem anyFactor {u v z δ : ℚ} (hz : 2*z ≤ 1-v)
    (hw : 3+δ ≤ 5*v+2*u) : 3*(z-(u+v)/3)/2 ≤ -δ/4 := by
  linarith

/-- Keep both short sieve lengths, including the degree lost from C. -/
theorem spectralWindow {u v z t e b : ℚ}
    (hu : u ≤ v) (hv : v ≤ 19/40) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hbt : b ≤ t)
    (hz : 1-u-v+t+e < z) (hz' : 2*z ≤ 1-v) :
    let d := 1-v+e+z
    let r := e+2*z
    let H := 1-u-v-b+t+e
    let i := H+z
    let j := d-(1-u-b)-t
    r ≤ d ∧ i < r ∧ j < r ∧ 0 < j ∧ i+j+1 = 2*d ∧ H < z := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem inversionBudget {i j h d b : ℤ} (ht : i+j+h ≤ 2*d) :
    (i-b) + j + (h-b) ≤ 2*(d-b) := by linarith

theorem collisionCost {H z g : ℚ} (hz : H < z) (hg : 0 ≤ g) :
    -g + max (H-z+g) 0 / 2 ≤ 0 := by
  have h : max (H-z+g) 0 ≤ g := max_le (by linarith) hg
  linarith

theorem breachMargins {u v a ε : ℚ}
    (hu : 3 < u+6*v) (hv : 9 + 6*ε < 14*u+8*v)
    (ha : (1-u)/2 ≤ a) (hb : a ≤ 1-u-(u+v)/3+ε) (hm : a < 1-u) :
    let t := 1-u-v
    let A := a+4*t-(1-u)
    A < 4*t ∧ A < 2*(a+t)-(1-v) ∧ A < 1-v+t-a := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem oldWitness {s : ℚ} (hs : 0 < s) :
    min (4*s) (min (2*(s+s)-6*s) (max (6*s+s-s) 0)) = -2*s := by
  have h : 2*(s+s)-6*s ≤ max (6*s+s-s) 0 := le_trans (by linarith) (le_max_right _ _)
  rw [min_eq_left h, min_eq_right (by linarith)]
  linarith

end ExactOddAsymptotic.SmallOddP.Prop28Audit
