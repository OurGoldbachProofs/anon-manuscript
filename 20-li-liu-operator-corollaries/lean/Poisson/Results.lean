import Poisson.Hankel
import Poisson.WideLeft
import Poisson.WideRight
import Poisson.ShortBand
import Poisson.ShortLeft
import Poisson.ShortRight
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Poisson.Hankel

/-- Differentiating t times a reciprocal profile preserves the integral of
    the squared derivative, since the difference is a boundary term. -/
theorem reverseRow (t r d : ℝ) (ht : 0 < t) :
    (r-d/t)^2 - d^2/t^2 = r^2-2*r*d/t := by field_simp; ring

theorem twoCopies (P signed z L M e : ℝ)
    (h : 0 ≤ 2*P-2*signed-4*z*L+2*z^2*M)
    (he : e ≤ 2*z*L-z^2*M) : signed ≤ P-e :=
  correction L M P signed e z (by linarith only [h]) he

#print axioms reverseRow
#print axioms twoCopies
end Poisson.Hankel

namespace Poisson.Wide
open Poisson.Packet
def L := (54:ℚ)/125*(Hankel.box leftRoots leftLinear true-Hankel.box rightRoots rightLinear false)
def M := ((60/100:ℚ)^2-(41/100:ℚ)^2)/2*
    (rightCost*Hankel.box leftRoots leftSquare false+leftCost*Hankel.box rightRoots rightSquare false)
def x : ℚ := 41894594/10^8
def b := 2*x/(1+2*x)-1/10^10
def saving : ℚ := 16/10^7
theorem charge : 60154/10^11 < L ∧ 0 < M ∧ M < 22022/10^11 ∧
    saving < 5*L-(5/2)^2*M := by decide +kernel
theorem improved :
    0 < b ∧ b < 2*x/(1+2*x) ∧ x < Hankel.x ∧
    b*Optimized.B < Optimized.G ∧
    Optimized.G < b*(Optimized.B+10^16*saving/2) := by decide +kernel
#print axioms charge
#print axioms improved
end Poisson.Wide

namespace Poisson.Short
def xl := h-left.c-right.c
def xh := h-left.a-right.a
def L := (7:ℚ)/10*(Hankel.box leftRoots leftLinear true-Hankel.box rightRoots rightLinear false)
def M := (xh^2-xl^2)/2*
    (rightCost*Hankel.box leftRoots leftSquare false+leftCost*Hankel.box rightRoots rightSquare false)
def saving : ℚ := 11/10^9
theorem support : h-1 < left.a ∧ left.a < left.b ∧ left.b < left.c ∧
    left.c < right.a ∧ right.a < right.b ∧ right.b < right.c ∧
    right.c < xl ∧ xl < xh ∧ xh+right.c ≤ 1 ∧ 2*right.c < h ∧
    0 < leftCost ∧ 0 < rightCost := by decide +kernel
theorem charge : 3597/10^11 < L ∧ 0 < M ∧ M < 10802/10^11 ∧
    saving < 2/3*L-M/9 := by decide +kernel
theorem improved : 0 < exactBase+b/2*(gain*(dropRoot:ℚ)/10^26+10^26*saving) ∧
    x < 145905/100000 := by decide +kernel
#print axioms support
#print axioms charge
#print axioms improved
end Poisson.Short
