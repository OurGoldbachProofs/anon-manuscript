import Char2Symplectic.CycleSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Matrix
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

def updatePair (U : Matrix I (Fin 2) K) (V : Matrix (Fin 2) I K) (x y : K) :=
  U * (diagonal ![x,y] * V)

def responsePair (A : Matrix I I K) (U : Matrix I (Fin 2) K) (V : Matrix (Fin 2) I K) :=
  V * A⁻¹ * U

theorem twoUpdates (A : Matrix I I K) (U : Matrix I (Fin 2) K) (V : Matrix (Fin 2) I K)
    (h : A.det ≠ 0) (x y : K) :
    let Q := responsePair A U V
    (A + updatePair U V x y).det =
      A.det * (1 + x * Q 0 0 + y * Q 1 1 + x*y*Q.det) := by
  dsimp only [updatePair,responsePair]
  rw [det_add_mul _ _ (isUnit_iff_ne_zero.mpr h),Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc V,det_fin_two,det_fin_two]
  simp only [Matrix.add_apply,one_apply_eq,one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), diagonal_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Desnanot-Jacobi for the two rank-one directions.  The left side
uses only four ordinary determinant evaluations. -/
theorem crossJacobi [CharP K 2] (A : Matrix I I K) (U : Matrix I (Fin 2) K)
    (V : Matrix (Fin 2) I K) (h : A.det ≠ 0) :
    let D := fun x y => (A + updatePair U V x y).det
    let G := V * A.adjugate * U
    D 1 0 * D 0 1 + D 0 0 * D 1 1 = G 0 1 * G 1 0 := by
  dsimp only
  rw [twoUpdates _ _ _ h,twoUpdates _ _ _ h,twoUpdates _ _ _ h,twoUpdates _ _ _ h]
  have ha : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ h,one_smul]
  rw [ha,Matrix.mul_smul,Matrix.smul_mul]
  simp only [responsePair, Matrix.smul_apply, smul_eq_mul,det_fin_two,CharTwo.sub_eq_add]
  ring_nf
  simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]

theorem separatedCross [CharP K 2] (A : Matrix I I K) (U : Matrix I (Fin 2) K)
    (V : Matrix (Fin 2) I K) (h : A.det ≠ 0) (a b l k x y u v : K)
    (hs : ∀ s t : K, (A + updatePair U V s t).det =
      (a+s*l)*(b+t*k)*u + (a+x+s*(l+1))*(b+y+t*(k+1))*v) :
    let G := V * A.adjugate * U
    G 0 1 * G 1 0 = (a+x*l)*(b+y*k)*u*v := by
  have he := crossJacobi A U V h
  dsimp only at he ⊢
  rw [← he,hs,hs,hs,hs]
  have hf := mixedDiscriminant a b l k x y u v
  dsimp only at hf
  rw [← hf]
  ring_nf
  have h4 : (4 : K) = 0 := by
    rw [show (4:K) = 2+2 by norm_num,CharTwo.two_eq_zero,add_zero]
  have h8 : (8 : K) = 0 := by rw [show (8:K) = 4+4 by norm_num,h4,add_zero]
  simp [h4,h8,CharTwo.two_eq_zero]

end Char2Symplectic.Network
