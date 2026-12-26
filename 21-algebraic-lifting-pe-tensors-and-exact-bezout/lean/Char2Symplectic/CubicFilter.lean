import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Filter
open Matrix

variable {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]

def circuit (A B C : Matrix I I R) :=
  fromBlocks (1 : Matrix I I R) (fromCols B (0 : Matrix I I R))
    (fromRows (0 : Matrix I I R) A) (fromBlocks 1 C 0 1)

theorem eliminate (A B C : Matrix I I R) :
    (circuit A B C).det = (1 + A * B * C).det := by
  rw [circuit,det_fromBlocks_one₁₁,fromRows_mul_fromCols]
  simp only [zero_mul,mul_zero]
  have e : (fromBlocks 1 C (0 : Matrix I I R) 1) - fromBlocks 0 0 (A*B) 0 =
      fromBlocks 1 C (-(A*B)) 1 := by
    ext i j
    cases i <;> cases j <;> simp
  rw [e,det_fromBlocks_one₁₁,neg_mul,sub_neg_eq_add]

def edge (u v : R) : Matrix (Fin 2) (Fin 2) R := !![0,u;v,0]

theorem cubicTrace (u v a b x y : R) :
    let S := !![a,x;y,b]
    trace (edge 1 1 * S * (edge u v * S) * (edge v u * S)) =
      u*v*(x^3+y^3)+(u^2+u*v+v^2)*a*b*(x+y) := by
  dsimp only
  simp [edge,trace_fin_two]
  ring

theorem edgeDet (u v : R) : (edge u v).det = -(u*v) := by
  simp [edge,det_fin_two]

theorem quadratic (t : R) (P : Matrix (Fin 2) (Fin 2) R) :
    (1 + t • P).det = 1 + t * P.trace + t^2 * P.det := by
  simp [trace_fin_two,det_fin_two]
  ring

variable [CharP R 2]

/-- A cyclic three-layer filter. The identity holds over a polynomial
ring as well as for scalar specializations of the indeterminate. -/
theorem filterThree (t u v a b x y : R)
    (hu : u*v = 1) (hs : u+v = 1) (hz : x^3 = y^3) :
    let S := !![a,x;y,b]
    (circuit (t • (edge 1 1 * S)) (t • (edge u v * S)) (t • (edge v u * S))).det =
      1 + t^6 * S.det^3 := by
  let S := !![a,x;y,b]
  have z : u^2 + u*v + v^2 = 0 := by
    calc
      _ = (u+v)^2 - u*v := by ring
      _ = 0 := by rw [hs,hu,one_pow,sub_self]
  have tr : trace (edge 1 1 * S * (edge u v * S) * (edge v u * S)) = 0 := by
    rw [show _ = _ from cubicTrace u v a b x y,z,hz,CharTwo.add_self_eq_zero]
    simp
  have neg : -(1:R) = 1 := by rw [← zero_sub,CharTwo.sub_eq_add,zero_add]
  dsimp only
  rw [eliminate]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [quadratic,tr]
  simp only [det_mul,edgeDet,one_mul,mul_comm v u,hu,neg]
  ring

end Char2Symplectic.Filter
