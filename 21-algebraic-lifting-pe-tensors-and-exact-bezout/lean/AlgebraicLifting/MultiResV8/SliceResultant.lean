import AlgebraicLifting.MultiResV8.Hyperdet

/-! Eliminating the two first derivatives in one block, then taking the binary gradient resultant. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8.Cayley
open Matrix
variable {R : Type} [CommRing R]

open Macaulay MvPolynomial

def lines (M : Mat R) (i : Fin 2) : Form 2 R := C (M i 0) * X 0 + C (M i 1) * X 1

theorem lines_homogeneous (M : Mat R) (i : Fin 2) : (lines M i).IsHomogeneous 1 :=
  ((isHomogeneous_X _ _).C_mul _).add ((isHomogeneous_X _ _).C_mul _)

def resultant (g : Fin 2 → Form 2 R) := macaulayResN (fun _ => 1) (fun _ => Nat.one_pos) g

theorem linear_resultant (M : Mat R) : resultant (lines M) = M.det := by
  rw [resultant,macaulay_binary _ (lines_homogeneous M)]
  have e (f g : Polynomial R) : (Polynomial.sylvester f g 1 1).det =
      g.coeff 0 * f.coeff 1 - f.coeff 0 * g.coeff 1 := by
    rw [det_fin_two]
    rfl
  rw [e]
  have h (i : Fin 2) : binaryChart (lines M i) =
      Polynomial.C (M i 0) * Polynomial.X + Polynomial.C (M i 1) := by
    simp [binaryChart,lines]
  rw [h,h,det_fin_two]
  simp [Polynomial.coeff_X]
  ring

def symbolic (T : Tensor R) : Mat (Form 2 R) :=
  Matrix.of fun i j => C (T 0 i j) * X 0 + C (T 1 i j) * X 1

theorem eval_symbolic (T : Tensor R) (x : Vec R) (i j : Fin 2) :
    eval x (symbolic T i j) = pencil T x i j := by
  simp [symbolic,pencil,mul_comm]

theorem lines_dy (T : Tensor R) (x z : Vec R) (i : Fin 2) :
    eval x (eval (fun j => C (z j)) (lines (symbolic T) i)) = dy T x z i := by
  simp [lines,eval_symbolic,dy,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

def slice (T : Tensor R) := resultant (lines (symbolic T))

theorem slice_formula (T : Tensor R) :
    slice T = C (T 0).det * X 0 ^ 2 + C (pair (T 0) (T 1)) * X 0 * X 1 +
      C (T 1).det * X 1 ^ 2 := by
  rw [slice,linear_resultant]
  simp [det_fin_two,pair_formula,symbolic]
  ring

theorem slice_eval (T : Tensor R) (x : Vec R) : eval x (slice T) = (pencil T x).det := by
  simp [slice_formula,det_pencil]

theorem slice_gradient (T : Tensor R) (i : Fin 2) :
    pderiv i (slice T) = lines (gradient T) i := by
  rw [slice_formula]
  fin_cases i <;> simp [pderiv_X,lines,gradient,map_ofNat] <;> ring

theorem iterated_resultant (T : Tensor R) :
    resultant (fun i => pderiv i (resultant (lines (symbolic T)))) = -Det T := by
  change resultant (fun i => pderiv i (slice T)) = -Det T
  simp only [slice_gradient,linear_resultant,gradient_det]

end AlgebraicLifting.MultiResV8.Cayley
