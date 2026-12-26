import AlgebraicLifting.Resultants.Restriction

/-! The two small Sylvester determinants used for conics on a line. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open Polynomial Matrix
variable {R : Type*} [CommRing R]

def conicLinearTest (p q : R[X]) : R :=
  p.coeff 2 * q.coeff 0 ^ 2 - p.coeff 1 * q.coeff 0 * q.coeff 1 + p.coeff 0 * q.coeff 1 ^ 2

def conicConicTest (p q : R[X]) : R :=
  (p.coeff 2 * q.coeff 0 - p.coeff 0 * q.coeff 2) ^ 2 -
    (p.coeff 2 * q.coeff 1 - p.coeff 1 * q.coeff 2) *
    (p.coeff 1 * q.coeff 0 - p.coeff 0 * q.coeff 1)

theorem binary_conic_linear (p q : R[X]) : sylvesterRes 2 1 p q = conicLinearTest p q := by
  have he : sylvesterMatrix 2 1 p q =
      !![q.coeff 0,0,p.coeff 0; q.coeff 1,q.coeff 0,p.coeff 1; 0,q.coeff 1,p.coeff 2] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [sylvesterRes,he,det_fin_three,conicLinearTest]
  simp
  ring

theorem binary_conic_conic (p q : R[X]) : sylvesterRes 2 2 p q = conicConicTest p q := by
  have he : sylvesterMatrix 2 2 p q =
      !![q.coeff 0,0,p.coeff 0,0;
         q.coeff 1,q.coeff 0,p.coeff 1,p.coeff 0;
         q.coeff 2,q.coeff 1,p.coeff 2,p.coeff 1;
         0,q.coeff 2,0,p.coeff 2] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [sylvesterRes,he,det_succ_row_zero,Fin.sum_univ_four,conicConicTest]
  simp [det_fin_three,Fin.succAbove]
  ring

end AlgebraicLifting.Resultants
