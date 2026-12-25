import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.Events

/-- The simultaneous skew correction decreases this choice of three squared residuals. -/
theorem rotatePacket (x a b c w : ℝ) :
    (2*x*b-2*w*a)^2 + (2*x*c-2*w*b)^2 + (2*x*a-2*w*c)^2 =
    (x*(b+c)-2*w*a)^2 + (x*(c+a)-2*w*b)^2 + (x*(a+b)-2*w*c)^2 +
    x^2*((b-c)^2+(c-a)^2+(a-b)^2) := by ring

/-- The two signed state blocks together encode exactly the packet square. -/
theorem statePacket (u v w : ℝ) (hw : w^2=1) :
    (1+w)/2*(u-v)^2 + (1-w)/2*(u+v)^2 = (u-w*v)^2 := by
  linear_combination -v^2 * hw

/-- The missing coordinate is recovered in the same span on each state. -/
theorem undoPacket (x a b c w : ℝ) :
    ((x*(c+a)-2*w*b)+(x*(a+b)-2*w*c)-(x*(b+c)-2*w*a))/2
      +w*(b+c-a) = x*a := by ring
#print axioms rotatePacket
#print axioms statePacket
#print axioms undoPacket
end Poisson.Events
