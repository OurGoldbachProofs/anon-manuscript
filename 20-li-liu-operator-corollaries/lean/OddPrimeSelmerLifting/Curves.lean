import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

variable {K : Type} [CommRing K]

def curve (d a b x y : K) := y^2 = x^3 + d*(a*x+b)^2

def xNum (d a b x : K) := 3*x^3 + 4*d*(a^2*x^2 + 3*a*b*x + 3*b^2)
def yNum (d a b x : K) := x^3 - 4*d*b*(a*x+2*b)

/-- Polynomial identity for the rational isogeny in Cohen--Pazuki coordinates.
The two target coordinates have denominators 3x² and x³. -/
theorem isogeny_identity {d a b x y : K} (h : curve d a b x y) :
    81*y^2*(yNum d a b x)^2 =
      3*(xNum d a b x)^3 -
      3*d*x^2*(3*a*xNum d a b x + (27*b-4*a^3*d)*x^2)^2 := by
  rw [h]
  unfold xNum yNum
  ring

theorem cubic_identity {D p x y : K} (h : y^2 = x^3 + D*p^2) :
    y^2*(x^3-8*D*p^2)^2 = (x^3+4*D*p^2)^3-27*D*p^2*x^6 := by
  rw [h]
  ring

theorem kummer_norm {d a b x y z : K} (h : curve d a b x y) (hz : z^2 = d) :
    (y-z*(a*x+b))*(y+z*(a*x+b)) = x^3 := by
  rw [mul_comm, ← sq_sub_sq, mul_pow, hz, h]
  ring

theorem cubic_kernel (D p z : K) (h : z^2 = D) :
    (p*z)^2 = (0:K)^3 + D*p^2 := by
  rw [mul_pow,h]
  ring

theorem quadratic_base_change {d a b x y m z : K} (h : curve d a b x y) (hz : z^2 = m) :
    curve (d*m) a (b*m) (m*x) (m*z*y) := by
  unfold curve
  rw [mul_pow, mul_pow, hz, h]
  ring

theorem dual_twist (d a b m : K) :
    -3*(d*m) = (-3*d)*m ∧ 27*(b*m)-4*a^3*(d*m) = (27*b-4*a^3*d)*m := by
  constructor <;> ring

/-- Over the cyclotomic field the two kernel characters coincide. -/
theorem cyclotomic_kernel (d z w : K) (h : z^2 = d) (hw : w^2 = -3) :
    (w*z)^2 = -3*d := by
  rw [mul_pow,hw,h]

theorem torsion_block {D p z : K} (hz : z^2 = D) :
    curve D 0 p 0 (p*z) := by
  simpa [curve] using cubic_kernel D p z hz

end OddPrimeSelmerLifting
