import CentralSimpleAlgebrasAndCubics.EisenWildCharacter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Eisen

/-! For `s = 1 + 2*w` and `θ = s * ∛(2/3)`, the radicand is `d = -2*s`.
The norm polynomial below is the determinant of multiplication in the basis
`1, θ, θ²`. Modulo nine a unit norm depends on only three ternary residues. -/

namespace Wild

def d : E := -2*(1+2*w)

lemma radicand : 3*d = (1+2*w)^3 * 2 := by
  apply QuadraticAlgebra.ext <;> decide

def N (x y z : E) := x^3 + d*y^3 + d^2*z^3 - 3*d*(x*y*z)

def mult (x y z : E) : Matrix (Fin 3) (Fin 3) E :=
  !![x,d*z,d*y; y,x,d*z; z,y,x]

lemma determinant (x y z : E) : (mult x y z).det = N x y z := by
  simp [Matrix.det_fin_three,mult,N]
  ring

lemma ramified_N (x y z : E) : ramified (N x y z) = ramified x ^ 3 := by
  have h : ramified d = 0 := by rw [ramified_apply]; decide
  simp [N,h]

lemma S_add (x y : E) : S (x+y) = S x + S y := by simp [S]; ring
lemma B_add (x y : E) : B (x+y) = B x + B y := by simp [B]
lemma S_sub (x y : E) : S (x-y) = S x - S y := by simp [S]; ring
lemma B_sub (x y : E) : B (x-y) = B x - B y := by simp [B]

lemma nine_zero : (9:ZMod 9) = 0 := rfl

lemma S_cube (x : E) : S (x^3) = (S x)^3 := by
  rw [pow_succ,sq,S_mul,S_mul,B_mul]
  linear_combination ((B x)^3 - S x*(B x)^2) * nine_zero

lemma B_cube (x : E) : 3*B (x^3) = 0 := by
  rw [pow_succ,sq,B_mul,S_mul,B_mul]
  linear_combination (-3*S x*(B x)^2+(S x)^2*B x+2*(B x)^3) * nine_zero

def sNorm (a b c : ZMod 9) := a^3 - 6*b^3 - 12*c^3
def bNorm (a b c : ZMod 9) := -4*b^3 + 12*a*b*c

lemma S_N (x y z : E) : S (N x y z) = sNorm (S x) (S y) (S z) := by
  rw [N,S_sub,S_add,S_add,S_cube,S_mul,S_mul,S_mul,
    show S d = -6 from rfl, show B d = -4 from rfl,
    show S (d^2) = -12 from rfl, show B (d^2) = 0 from rfl,
    show S (3*d) = -18 from rfl, show B (3*d) = -12 from rfl,S_cube,S_cube,sNorm]
  linear_combination 4 * B_cube y +
    (2*S (x*y*z)-4*B (x*y*z)) * nine_zero

lemma B_N (x y z : E) (hx : ramified x ≠ 0) : B (N x y z) = bNorm (S x) (S y) (S z) := by
  have h : B (x^3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (cubeImaginary _ hx)
  rw [N,B_sub,B_add,B_add,h,B_mul,B_mul,B_mul,
    show S d = -6 from rfl, show B d = -4 from rfl,
    show S (d^2) = -12 from rfl, show B (d^2) = 0 from rfl,
    show S (3*d) = -18 from rfl, show B (3*d) = -12 from rfl,S_cube,S_cube,bNorm]
  rw [S_mul (x*y) z,S_mul x y]
  linear_combination 2 * B_cube y - 4 * B_cube z +
    (-2*B (x*y*z)-4*B x*B y*S z-4*B (x*y)*B z) * nine_zero

end Wild

end Eisen
end CentralSimpleAlgebrasAndCubics
