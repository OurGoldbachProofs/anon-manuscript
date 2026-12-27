import QuadraticFormsAndSpinorGenera.Ternary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Ternary

variable {R : Type*} [CommRing R]

/-- In the chosen bases of the two lattices the ambient orientation has
opposite signs. A proper ambient rotation has transition determinant -1. -/
def Transition (R : Type*) [CommRing R] : Prop :=
  ∃ a b c d e f g h i : R,
    (a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g) = -1) ∧
    ∀ x y z : R, L (a*x+b*y+c*z) (d*x+e*y+f*z) (g*x+h*y+i*z) = K x y z

theorem transition_identity {r : R} (hr : 2*r = 1) : Transition R := by
  refine ⟨r,r,-1,r,-r,-1,0,0,2,?_,?_⟩
  · linear_combination -(2*r+1) * hr
  · intro x y z
    unfold L K
    linear_combination (2*r+1)*(x^2+y^2)*hr

theorem transition_pair {r : R} (hr : 3*r = 1) : Transition R := by
  refine ⟨0,0,-9*r,-2*r,-r,-r,r,-r,2*r,?_,?_⟩
  · linear_combination -(9*r^2+3*r+1) * hr
  · intro x y z
    unfold L K
    linear_combination (3*r+1)*(x^2+y^2+16*z^2)*hr

theorem everywhere [IsLocalRing R] : Transition R := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show (3:R) + (-2) = 1 by ring) with h|h
  · obtain ⟨r,hr⟩ := h.exists_right_inv
    exact transition_pair hr
  · obtain ⟨r,hr⟩ := h.exists_right_inv
    exact transition_identity (r := -r) (by linear_combination hr)

theorem local_square [IsLocalRing R] (m : R) : ∃ x y z : R, L x y z = m^2 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,_,hu⟩ := everywhere (R := R)
  exact ⟨_,_,_, (hu m 0 0).trans (companion_square m)⟩

/-- A vector in the common space has ambient coordinates (X,Y,Z).
The companion point is (a,b,4c). The first reflection negates its
first coordinate. The second reflection has normal (1,1,1). -/
theorem reflection_pair (a b c r : R) (hr : 3*r = 1) :
    let x := -9*r*c
    let y := -2*r*a-r*b-r*c
    let z := r*a-r*b+2*r*c
    let t := 2*r*(-a+b+4*c)
    (x+y+z = -a-t) ∧ (x-y = b-t) ∧ (2*z = 4*c-t) := by
  dsimp
  constructor
  · linear_combination -a * hr
  constructor
  · linear_combination b * hr
  · linear_combination 4*c * hr

theorem real_square (m : ℝ) : ∃ x y z : ℝ, L x y z = m ^ 2 := local_square m

theorem padic_square (p : ℕ) [Fact p.Prime] (m : ℤ_[p]) :
    ∃ x y z : ℤ_[p], L x y z = m^2 := local_square m

end Ternary
end QuadraticFormsAndSpinorGenera
