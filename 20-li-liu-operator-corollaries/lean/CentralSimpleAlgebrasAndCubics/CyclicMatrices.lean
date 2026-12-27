import CentralSimpleAlgebrasAndCubics.CyclicChange
import CentralSimpleAlgebrasAndCubics.CyclicWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

variable {F : Type*} [Field F]

abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K

def shift (a : F) : Mat F := !![0,0,a; 1,0,0; 0,1,0]

def clock (s ω : F) : Mat F := !![s,0,0; 0,ω*s,0; 0,0,ω^2*s]

theorem shift_cube (a : F) : shift a ^ 3 = algebraMap F _ a := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

variable {a b ω s : F}

theorem clock_cube (hw : ω ^ 3 = 1) (s : F) : clock s ω ^ 3 = algebraMap F _ (s^3) := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination s^3 * hw
  · linear_combination (ω^3 + 1) * s^3 * hw

theorem clock_shift (hw : ω ^ 3 = 1) (a s : F) :
    clock s ω * shift a = ω • (shift a * clock s ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, clock, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination -s * a * hw
  · ring

theorem shift_clock (hw : ω ^ 3 = 1) (b s : F) :
    shift b * clock s (ω^2) = ω • (clock s (ω^2) * shift b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, clock, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination b * s * ω * hw
  · linear_combination -s * hw
  · linear_combination -s * ω^2 * hw

def matrix_of_cube_right (a : F) (hw : ω^3 = 1) (hs : s^3 = b) :
    Symbol a b ω →ₐ[F] Mat F :=
  realize (shift_cube a) ((clock_cube hw s).trans (congrArg _ hs)) (clock_shift hw a s)

def matrix_of_cube_left (b : F) (hw : ω^3 = 1) (hs : s^3 = a) :
    Symbol a b ω →ₐ[F] Mat F :=
  realize ((clock_cube (ω := ω^2) (by rw [← pow_mul, mul_comm, pow_mul, hw, one_pow]) s).trans
    (congrArg _ hs)) (shift_cube b) (shift_clock hw b s)

theorem nonzero (a b : F) (hw : ω^3 = 1) : Nontrivial (Symbol a b ω) := by
  let E := AlgebraicClosure F
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F E b) (show 0 < 3 by decide)
  have h : algebraMap F E ω ^ 3 = 1 := by rw [← map_pow, hw, map_one]
  let f := (matrix_of_cube_right (algebraMap F E a) h hs).toRingHom.comp
    (extend E a b ω).toRingHom
  exact domain_nontrivial f (map_zero f) (map_one f)

def basis (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    Module.Basis (Fin 3 × Fin 3) F (Symbol a b ω) := by
  let := nonzero a b hw.pow_eq_one
  exact Module.Basis.mk (independent ha hb hw) (span_top a b ω).ge

theorem dimension (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    Module.finrank F (Symbol a b ω) = 9 := by
  rw [Module.finrank_eq_card_basis (basis ha hb hw)]
  simp

theorem simple (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    IsSimpleRing (Symbol a b ω) := by
  let := nonzero a b hw.pow_eq_one
  exact simple_of_nonzero ha hb hw

theorem matrix_bijective (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3)
    (f : Symbol a b ω →ₐ[F] Mat F) : Function.Bijective f := by
  let := simple ha hb hw
  let := Module.Finite.of_basis (basis ha hb hw)
  have h : Module.finrank F (Symbol a b ω) = Module.finrank F (Mat F) := by
    rw [dimension ha hb hw, Module.finrank_matrix]
    simp
  exact ⟨f.toRingHom.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    h (f := f.toLinearMap)).mp f.toRingHom.injective⟩

def split_right (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) (hs : s^3 = b) :
    Symbol a b ω ≃ₐ[F] Mat F :=
  AlgEquiv.ofBijective (matrix_of_cube_right a hw.pow_eq_one hs) (matrix_bijective ha hb hw _)

def split_left (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) (hs : s^3 = a) :
    Symbol a b ω ≃ₐ[F] Mat F :=
  AlgEquiv.ofBijective (matrix_of_cube_left b hw.pow_eq_one hs) (matrix_bijective ha hb hw _)

end Cyclic
end CentralSimpleAlgebrasAndCubics
end
