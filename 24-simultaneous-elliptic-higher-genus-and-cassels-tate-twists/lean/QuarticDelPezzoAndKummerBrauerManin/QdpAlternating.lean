module
public import QuarticDelPezzoAndKummerBrauerManin.QdpSigned

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

abbrev Plane := Bit × Bit
def symplectic (x y : Plane) : Bit := x.1*y.2 - x.2*y.1

theorem alternating (x : Plane) : symplectic x x = 0 := by
  unfold symplectic
  ring

theorem perfect (x : Plane) (h : ∀ y, symplectic x y = 0) : x = 0 := by
  apply Prod.ext
  · simpa [symplectic] using h (0,1)
  · simpa [symplectic] using h (1,0)

theorem missed_direction :
    (∀ t : Bit, symplectic (1,0) (t,0) = 0) ∧ symplectic (1,0) (0,1) ≠ 0 := by
  simp [symplectic]

def det4 (x y : ZMod 4 × ZMod 4) := x.1 * y.2 - x.2 * y.1

theorem invisible_two_part (x y : ZMod 4 × ZMod 4) : det4 (x+x) (y+y) = 0 := by
  have h : (4 : ZMod 4) = 0 := by decide
  change (x.1+x.1)*(y.2+y.2) - (x.2+x.2)*(y.1+y.1) = 0
  linear_combination (x.1*y.2-x.2*y.1)*h

theorem perfect_four (x : ZMod 4 × ZMod 4) (h : ∀ y, det4 x y = 0) : x = 0 := by
  apply Prod.ext
  · simpa [det4] using h (0,1)
  · simpa [det4] using h (1,0)

end Qdp
