import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace ProductGoursat

-- For j fixed rows, two 2-by-j blocks have ranks at most two.
def orbitExp : Fin 5 → ℤ := ![0,0,2,5,9]

theorem signed (j : Fin 5) (hj : j ≠ 0) :
    let v : ℤ := j.val
    let w := v*(v-1)/2
    w + orbitExp j - v^2 ≤ -1 ∧ v*(4-v)+w+1 ≤ 4*v := by
  fin_cases j <;> norm_num [orbitExp] at *

theorem smallBand :
    (1:ℚ)-7/30 = 23/30 ∧ (1:ℚ)/2+8/30 = 23/30 ∧
    (1:ℚ)-7*3/86 < 23/30 ∧ (1:ℚ)/2+3*4/45 = 23/30 ∧
    23/30 < (1:ℚ)-1/86 ∧ (7:ℚ)/43 < 1/6 := by norm_num

theorem overlap (r : ℚ) (hr : 0 < r) :
    (8/(r+4) < 1/6 ↔ 44 < r) ∧
    (2-(r+8)/(7*r+4))*(1/2+2/r) = 1-(r-44)/(14*r+8) ∧
    1/2 + 3*((r+8)/(7*r+4)) = 1-(r-44)/(14*r+8) := by
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> intro h <;> linarith
  constructor <;> field_simp <;> ring

end ProductGoursat

#print axioms ProductGoursat.signed
#print axioms ProductGoursat.smallBand
#print axioms ProductGoursat.overlap
