import AlgebraicLifting.MultiResV8.Cayley

/-! Evaluating the trilinear equation and all six derivatives. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8.Cayley
open Matrix
variable {R : Type} [CommRing R]

def form (T : Tensor R) (x y z : Vec R) : R := y ⬝ᵥ ((pencil T x) *ᵥ z)

def dx (T : Tensor R) (y z : Vec R) : Vec R := fun i => y ⬝ᵥ ((T i) *ᵥ z)
def dy (T : Tensor R) (x z : Vec R) : Vec R := pencil T x *ᵥ z
def dz (T : Tensor R) (x y : Vec R) : Vec R := y ᵥ* pencil T x

theorem expand (T : Tensor R) (x y z : Vec R) :
    form T x y z = x 0 * dx T y z 0 + x 1 * dx T y z 1 := by
  rw [form,pencil,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_smul]
  rfl

theorem pencil_change (T : Tensor R) (g h k : Mat R) (x : Vec R) :
    pencil (changeBasis T g h k) x = hᵀ * pencil T (g *ᵥ x) * k := by
  have e : pencil (mix T g) x = pencil T (g *ᵥ x) := by
    ext i j
    simp only [pencil,mix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  rw [← e]
  simp only [pencil,changeBasis,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem form_change (T : Tensor R) (g h k : Mat R) (x y z : Vec R) :
    form (changeBasis T g h k) x y z = form T (g *ᵥ x) (h *ᵥ y) (k *ᵥ z) := by
  rw [form,form,pencil_change,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

open MvPolynomial

def equation (T : Tensor R) : MvPolynomial (Fin 3 × Fin 2) R :=
  ∑ i, ∑ j, ∑ k, C (T i j k) * X (0,i) * X (1,j) * X (2,k)

def coordinates (x y z : Vec R) (i : Fin 3 × Fin 2) := ![x,y,z] i.1 i.2

theorem eval_equation (T : Tensor R) (x y z : Vec R) :
    eval (coordinates x y z) (equation T) = form T x y z := by
  simp [equation,coordinates,expand,dx,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem eval_dx (T : Tensor R) (x y z : Vec R) (i : Fin 2) :
    eval (coordinates x y z) (pderiv (0,i) (equation T)) = dx T y z i := by
  fin_cases i <;> simp [equation,coordinates,pderiv_X,dx,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two] <;> ring

theorem eval_dy (T : Tensor R) (x y z : Vec R) (i : Fin 2) :
    eval (coordinates x y z) (pderiv (1,i) (equation T)) = dy T x z i := by
  fin_cases i <;> simp [equation,coordinates,pderiv_X,dy,pencil,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two] <;> ring

theorem eval_dz (T : Tensor R) (x y z : Vec R) (i : Fin 2) :
    eval (coordinates x y z) (pderiv (2,i) (equation T)) = dz T x y i := by
  fin_cases i <;> simp [equation,coordinates,pderiv_X,dz,pencil,Matrix.vecMul,dotProduct,
    Fin.sum_univ_two] <;> ring

def Singular (T : Tensor R) : Prop :=
  ∃ x y z : Vec R, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ form T x y z = 0 ∧
    dx T y z = 0 ∧ dy T x z = 0 ∧ dz T x y = 0

theorem singular_iff (T : Tensor R) :
    Singular T ↔ ∃ x y z : Vec R, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      eval (coordinates x y z) (equation T) = 0 ∧
      ∀ i, eval (coordinates x y z) (pderiv i (equation T)) = 0 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hf,h₀,h₁,h₂⟩
    refine ⟨x,y,z,hx,hy,hz,(eval_equation ..).trans hf,?_⟩
    rintro ⟨i,j⟩
    fin_cases i
    · exact (eval_dx ..).trans (congrFun h₀ j)
    · exact (eval_dy ..).trans (congrFun h₁ j)
    exact (eval_dz ..).trans (congrFun h₂ j)
  rintro ⟨x,y,z,hx,hy,hz,hf,hd⟩
  exact ⟨x,y,z,hx,hy,hz,(eval_equation ..).symm.trans hf,
    funext fun j => (eval_dx ..).symm.trans (hd (0,j)),
    funext fun j => (eval_dy ..).symm.trans (hd (1,j)),
    funext fun j => (eval_dz ..).symm.trans (hd (2,j))⟩

end AlgebraicLifting.MultiResV8.Cayley
