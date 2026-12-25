import Poisson.OnLeft
import Poisson.OnRight
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Poisson.Hankel
open Poisson.Packet

/-- Two disjoint groups of square rows.  The mixed cubic monomials
cancel because these are products of the same random variables. -/
theorem commute (w x a b c d : ℝ) (hw : w^2 = 1) :
   (a-w*b)*x*c+(c-w*d)*w*x*b = x*(a*c-b*d) := by
  linear_combination -x*b*d*hw

theorem squareRow (a b z y w : ℝ) (hw : w^2 = 1) :
    a^2+b^2-2*w*a*b-2*z*(a-w*b)*y+z^2*y^2 = (a-w*b-z*y)^2 := by
  linear_combination -b^2*hw

theorem signSplit (a b w : ℝ) (hw : w^2 = 1) :
    (a-w*b)^2 = (1+w)/2*(a-b)^2+(1-w)/2*(a+b)^2 := by
  linear_combination b^2*hw

theorem intervalRow (u v : ℝ) (hu : 0 < u) (h : 1 < u*v) :
    u*min (1/u) v = 1 ∧ u^2*(1/u) = u := by
  rw [min_eq_left ((div_le_iff₀ hu).mpr (by linarith only [h,mul_comm v u]))]
  constructor <;> field_simp

theorem correction (L M P residual e z : ℝ)
    (h : 0 ≤ P-residual-2*z*L+z^2*M)
    (he : e ≤ 2*z*L-z^2*M) : residual ≤ P-e := by
  linarith only [h,he]

theorem dirichlet (f df g dg : ℝ) :
    (df*g+f*dg)^2 = f^2*dg^2 + df*(df*g^2+2*f*g*dg) := by ring

#print axioms commute
#print axioms squareRow
#print axioms signSplit
#print axioms intervalRow
#print axioms correction
#print axioms dirichlet

def box (ks : List ℕ) (v : P) (lo : Bool) : ℚ :=
  ((ks.zip v).map fun (k,x) =>
    x*((k:ℚ)+(if (decide (x < 0)) == lo then 1 else 0))/10^26).sum

def L := (54:ℚ)/125*(box leftRoots leftLinear true-box rightRoots rightLinear false)
def M := ((60/100:ℚ)^2-(41/100:ℚ)^2)/2*
    (rightCost*box leftRoots leftSquare false+leftCost*box rightRoots rightSquare false)
def saving : ℚ := 16/10^7
def x : ℚ := 41894628/10^8
def b : ℚ := 2*x/(1+2*x)-1/10^10

theorem rangeCheck :
    left.a < left.b ∧ left.b < left.c ∧ left.c < right.a ∧ right.a < right.b ∧
    right.b < right.c ∧ right.c < 41/100 ∧
    1-left.c-right.c = 41/100 ∧ 1-left.a-right.a = 60/100 ∧
    60/100+right.c ≤ 1 ∧ 2*right.c < 1 ∧ 0 < leftCost ∧ 0 < rightCost := by
  decide +kernel

theorem packetGain :
    59669/10^11 < L ∧ 0 < M ∧ M < 21984/10^11 ∧
    saving < 5*L-(5/2)^2*M := by decide +kernel

theorem improved :
    0 < b ∧ b < 2*x/(1+2*x) ∧ x < 41894634272455/10^14 ∧
    b*Poisson.Mixed.B < Poisson.Mixed.G ∧
    Poisson.Mixed.G < b*(Poisson.Mixed.B+10^16*saving/2) := by
  decide +kernel

#print axioms rangeCheck
#print axioms packetGain
#print axioms improved
end Poisson.Hankel
