import Char2Symplectic.OddGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Critical
open Matrix

variable {K : Type} [Field K]

def copierData (K : Type) [Field K] : Matrix Six Six K :=
  !![1,0,1,1,1,1;
     0,1,1,-1,1,-1;
     1,1,1,0,1,1;
     1,-1,0,1,1,-1;
     1,1,1,1,1,0;
     1,-1,1,-1,0,1]

def copier (x y z : K) : Matrix Twelve Twelve K :=
  fromBlocks (update (-x) (-y) (-z)) 1 1 (-copierData K)

def copierCore (x y z : K) : Matrix Six Six K :=
  !![1-x,0,-x,-x,-x,-x;
     0,1+x,x,-x,x,-x;
     -y,-y,1-y,0,-y,-y;
     y,-y,0,1+y,y,-y;
     -z,-z,-z,-z,1-z,0;
     z,-z,z,-z,0,1+z]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem copierDet (x y z : K) :
    (copierCore x y z).det =
      (1+x)*(1+y)*(1+z)*((1-x)*(1-y)*(1-z)+2^3*x*y*z) := by
  unfold copierCore Six
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem copierEq (x y z : K) :
    1 + update (-x) (-y) (-z) * copierData K = copierCore x y z := by
  ext i j
  unfold Six at i j
  fin_cases i <;> fin_cases j <;>
    simp [update,copierData,copierCore,diagonal_mul] <;> ring

theorem copierSymmetric (x y z : K) : (copier x y z)ᵀ = copier x y z := by
  have e : (copierData K)ᵀ = copierData K := by
    ext i j
    unfold Six at i j
    fin_cases i <;> fin_cases j <;> rfl
  simp [copier,fromBlocks_transpose,e,update]

theorem copierGood (x y z : K) :
    (copier x y z).det ≠ 0 ↔ (copierCore x y z).det ≠ 0 := by
  let E : Matrix Twelve Twelve K := fromBlocks 0 1 1 0
  have e : E * E = 1 := by simp [E,fromBlocks_multiply]
  have d : E.det ≠ 0 := by
    intro hd
    have he := congrArg det e
    simp [hd] at he
  have em : (copier x y z).det ≠ 0 ↔ (copier x y z * E).det ≠ 0 := by
    rw [det_mul,mul_ne_zero_iff,and_iff_left d]
  rw [em]
  simp [copier,E,fromBlocks_multiply,det_fromBlocks_one₂₂,copierEq]

theorem exactCopy {x y z : K} (h₂ : (2 : K) ≠ 0)
    (hx : allowed (-1) x) (hy : allowed (-1) y) (hz : allowed (-1) z) :
    (copier x y z).det ≠ 0 ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 1 ∧ z = 1) := by
  have h : (-1 : K) ≠ 1 := by
    intro he
    exact h₂ (by calc (2 : K) = 1+1 := by ring
                      _ = -1 + 1 := by rw [he]
                      _ = 0 := by ring)
  rw [copierGood,copierDet]
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;> simp [h₂,h,one_add_one_eq_two]

end Char2Symplectic.Critical
