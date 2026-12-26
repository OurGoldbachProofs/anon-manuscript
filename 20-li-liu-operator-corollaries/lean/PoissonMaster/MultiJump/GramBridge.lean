import PoissonMaster.MultiJump.Events

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace PoissonMaster.MultiJump.Events

def affordable (t fee : ℕ) : Bool :=
  decide ((t:ℚ)/(2*(scale:ℚ)^2) < (fee:ℚ)*10^14)

theorem four {cs fee : ℕ} {d : ℤ} {g h i j : List ℕ} {a b c e u : Row}
    (A : coeff 1 g = a) (B : coeff (-1) h = b) (C : coeff 1 i = c)
    (E : coeff (-1) j = e) (U : coeff 0 [cs] = u)
    (bound : affordable (2*(residual a c u d + residual b e u d)+unknown a b u) fee = true) :
    gramTest cs d [g,h,i,j] fee = true := by
  subst a b c e u
  exact bound

theorem two {cs fee : ℕ} {d : ℤ} {g h : List ℕ} {a c u : Row}
    (A : coeff 0 g = a) (C : coeff 0 h = c) (U : coeff 0 [cs] = u)
    (bound : affordable (2*residual a c u d) fee = true) :
    gramTest cs d [g,h] fee = true := by
  subst a c u
  exact bound

end PoissonMaster.MultiJump.Events
