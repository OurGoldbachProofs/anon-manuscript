import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ReciprocalPacking

def phase (b c x y z : ℝ) : ℝ := b*x*(y-z)+c*(y^2-z^2)

def polar (b c x y z u v w : ℝ) : ℝ :=
  b*(x*(v-w)+u*(y-z))+2*c*(y*v-z*w)

theorem difference (b c x y z u v w : ℝ) :
    phase b c (x+u) (y+v) (z+w) - phase b c x y z - phase b c u v w =
    polar b c x y z u v w := by
  unfold phase polar
  ring

theorem symm (b c x y z u v w : ℝ) :
    polar b c x y z u v w = polar b c u v w x y z := by
  unfold polar
  ring

theorem diagonal (b c x y z : ℝ) :
    polar b c x y z x y z = 2*(y-z)*(b*x+c*(y+z)) := by
  unfold polar
  ring

theorem recover {b c x y z v w : ℝ} (hc : c ≠ 0)
    (hd : y-z=v-w) (hs : b*x+c*(y+z)=b*x+c*(v+w)) :
    y=v ∧ z=w := by
  have he := mul_left_cancel₀ hc (add_left_cancel hs)
  constructor <;> linarith

/-- The two integral pairings agree on a sufficiently small box. -/
theorem integral_swap {i j : ℤ} {t : ℝ}
    (hi : |t-(i:ℝ)| < 1/2) (hj : |t-(j:ℝ)| < 1/2) : i = j := by
  rw [abs_lt] at hi hj
  have h₁ : i < j+1 := by exact_mod_cast (show (i:ℝ) < (j:ℝ)+1 by linarith)
  have h₂ : j < i+1 := by exact_mod_cast (show (j:ℝ) < (i:ℝ)+1 by linarith)
  omega

theorem test_own_vector {b c x y z t H K Y : ℝ} {m : ℤ}
    (hK : 0 < K) (hY : 0 < Y) (hH : H*K=Y)
    (he : |t*polar b c x y z x y z - (m:ℝ)| ≤ H/(Y*K)) :
    |2*t*((y-z)*(b*x+c*(y+z))) - (m:ℝ)| ≤ 1/K^2 := by
  rw [diagonal] at he
  have h : H/(Y*K) = 1/K^2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [← hH]
    ring
  rw [h] at he
  rw [show 2*t*((y-z)*(b*x+c*(y+z))) = t*(2*(y-z)*(b*x+c*(y+z))) by ring]
  exact he

end ReciprocalPacking

#print axioms ReciprocalPacking.difference
#print axioms ReciprocalPacking.symm
#print axioms ReciprocalPacking.diagonal
#print axioms ReciprocalPacking.recover
#print axioms ReciprocalPacking.integral_swap
#print axioms ReciprocalPacking.test_own_vector
