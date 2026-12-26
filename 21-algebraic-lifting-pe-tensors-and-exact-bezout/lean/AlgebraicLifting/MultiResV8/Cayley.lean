import AlgebraicLifting.Macaulay.DegreeFormula

/-! The integral Cayley quartic as the discriminant of a pencil of two by two matrices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResV8.Cayley
open Matrix
variable {R : Type} [CommRing R]

abbrev Vec (R : Type) := Fin 2 → R
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
abbrev Tensor (R : Type) := Fin 2 → Mat R

def pencil (T : Tensor R) (x : Vec R) : Mat R := x 0 • T 0 + x 1 • T 1

def pair (M N : Mat R) : R := (M + N).det - M.det - N.det

theorem pair_formula (M N : Mat R) :
    pair M N = M 0 0 * N 1 1 + M 1 1 * N 0 0 - M 0 1 * N 1 0 - M 1 0 * N 0 1 := by
  simp only [pair,det_fin_two,Matrix.add_apply]
  ring

theorem det_pencil (T : Tensor R) (x : Vec R) :
    (pencil T x).det =
      (T 0).det * x 0 ^ 2 + pair (T 0) (T 1) * x 0 * x 1 + (T 1).det * x 1 ^ 2 := by
  simp only [pencil,pair_formula,det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def Det (T : Tensor R) : R := pair (T 0) (T 1) ^ 2 - 4 * (T 0).det * (T 1).det

theorem quartic (T : Tensor R) :
    Det T = T 0 0 0 ^ 2 * T 1 1 1 ^ 2 + T 0 0 1 ^ 2 * T 1 1 0 ^ 2 +
      T 0 1 0 ^ 2 * T 1 0 1 ^ 2 + T 0 1 1 ^ 2 * T 1 0 0 ^ 2 -
      2 * (T 0 0 0 * T 1 1 1 * (T 0 0 1 * T 1 1 0 + T 0 1 0 * T 1 0 1 + T 0 1 1 * T 1 0 0) +
        T 0 0 1 * T 1 1 0 * (T 0 1 0 * T 1 0 1 + T 0 1 1 * T 1 0 0) +
        T 0 1 0 * T 1 0 1 * T 0 1 1 * T 1 0 0) +
      4 * (T 0 0 0 * T 0 1 1 * T 1 0 1 * T 1 1 0 + T 1 1 1 * T 0 0 1 * T 0 1 0 * T 1 0 0) := by
  simp only [Det,pair_formula,det_fin_two]
  ring

def mix (T : Tensor R) (g : Mat R) : Tensor R := fun i => pencil T (fun j => g j i)

theorem pair_mix (T : Tensor R) (x y : Vec R) :
    pair (pencil T x) (pencil T y) =
      2 * (T 0).det * x 0 * y 0 + pair (T 0) (T 1) * (x 0 * y 1 + x 1 * y 0) +
      2 * (T 1).det * x 1 * y 1 := by
  simp only [pencil,pair_formula,det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem Det_mix (T : Tensor R) (g : Mat R) : Det (mix T g) = g.det ^ 2 * Det T := by
  simp only [Det,mix,pair_mix,det_pencil,det_fin_two g]
  ring

theorem pair_change (M N P Q : Mat R) : pair (P * M * Q) (P * N * Q) =
    P.det * pair M N * Q.det := by
  rw [pair,pair,← add_mul,← mul_add]
  simp only [det_mul]
  ring

/-- Substitution in the three vector variables by g, h and k, respectively. -/
def changeBasis (T : Tensor R) (g h k : Mat R) : Tensor R :=
  fun i => hᵀ * mix T g i * k

theorem Det_changeBasis (T : Tensor R) (g h k : Mat R) :
    Det (changeBasis T g h k) = (g.det * h.det * k.det) ^ 2 * Det T := by
  calc
    _ = (h.det * k.det) ^ 2 * Det (mix T g) := by
      simp only [changeBasis,Det,pair_change,det_mul,det_transpose]
      ring
    _ = _ := by rw [Det_mix]; ring

theorem sl_invariant (T : Tensor R) {g h k : Mat R}
    (hg : g.det = 1) (hh : h.det = 1) (hk : k.det = 1) :
    Det (changeBasis T g h k) = Det T := by simp [Det_changeBasis,hg,hh,hk]

open MvPolynomial
abbrev Index := Fin 2 × Fin 2 × Fin 2

def generic : Tensor (MvPolynomial Index ℤ) := fun i => Matrix.of fun j k => X (i,j,k)

def hyperdeterminant : MvPolynomial Index ℤ := Det generic

theorem specialize (T : Tensor R) :
    eval₂ (Int.castRingHom R) (fun i => T i.1 i.2.1 i.2.2) hyperdeterminant = Det T := by
  simp [hyperdeterminant,Det,det_fin_two,pair_formula,generic]

theorem homogeneous : hyperdeterminant.IsHomogeneous 4 := by
  have h (i j k : Fin 2) : (generic i j k).IsHomogeneous 1 := isHomogeneous_X _ _
  have hd (i : Fin 2) : (generic i).det.IsHomogeneous 2 := by
    rw [det_fin_two]
    exact ((h _ _ _).mul (h _ _ _)).sub ((h _ _ _).mul (h _ _ _))
  have hb : (pair (generic 0) (generic 1)).IsHomogeneous 2 := by
    rw [pair_formula]
    exact ((((h _ _ _).mul (h _ _ _)).add ((h _ _ _).mul (h _ _ _))).sub
      ((h _ _ _).mul (h _ _ _))).sub ((h _ _ _).mul (h _ _ _))
  unfold hyperdeterminant Det
  rw [mul_assoc (4 : MvPolynomial Index ℤ),← show C (4 : ℤ) = (4 : MvPolynomial Index ℤ) by simp]
  exact (hb.pow 2).sub (((hd 0).mul (hd 1)).C_mul _)

theorem nonzero : hyperdeterminant ≠ 0 := by
  let T : Tensor ℤ := ![!![1,0;0,0],!![0,0;0,1]]
  intro hz
  have e := specialize T
  rw [hz] at e
  norm_num [T,Det,pair_formula,det_fin_two] at e

theorem degree : hyperdeterminant.totalDegree = 4 :=
  homogeneous.totalDegree nonzero

end AlgebraicLifting.MultiResV8.Cayley
