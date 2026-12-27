import CentralSimpleAlgebrasAndCubics.AlbertCriterion
import CentralSimpleAlgebrasAndCubics.AlbertDescent
import CentralSimpleAlgebrasAndCubics.Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Albert

noncomputable section

abbrev Plane := RatFunc (RatFunc ℚ)

def x : Plane := RatFunc.C RatFunc.X
def y : Plane := RatFunc.X
abbrev Wall := Pair (-1) x y (x*y)

theorem x_ne : x ≠ 0 := by
  exact (map_ne_zero_iff _ RatFunc.C_injective).mpr RatFunc.X_ne_zero

theorem y_ne : y ≠ 0 := RatFunc.X_ne_zero

theorem anis_line : Anis ![(-1 : ℚ)] := by
  intro f hf i
  fin_cases i
  simpa [diag] using hf

theorem anis_triple : Anis ![(1 : ℚ),1,1] := by
  intro f hf i
  simp [diag, Fin.sum_univ_three] at hf
  fin_cases i <;> simp <;> nlinarith only [hf, sq_nonneg (f 0), sq_nonneg (f 1), sq_nonneg (f 2)]

theorem residue_even : Anis ![(-1 : RatFunc ℚ), RatFunc.X, RatFunc.X, RatFunc.X] := by
  intro f hf i
  have e := rational_descent anis_line anis_triple ![f 0] ![f 1, f 2, f 3]
  have h := e (by
    simp [diag, Fin.sum_univ_three]
    simp [diag, Fin.sum_univ_four] at hf
    linear_combination hf)
  fin_cases i
  · exact h.1 0
  · exact h.2 0
  · exact h.2 1
  · exact h.2 2

theorem residue_odd : Anis ![(-1 : RatFunc ℚ), -RatFunc.X] := by
  intro f hf i
  have e := rational_descent anis_line anis_line ![f 0] ![f 1]
  have h := e (by
    simp [diag]
    simp [diag, Fin.sum_univ_two] at hf
    linear_combination hf)
  fin_cases i
  · exact h.1 0
  · exact h.2 0

theorem wall_anisotropic : Anisotropic (-1) x y (x*y) := by
  intro f g h j k l hz
  have e := rational_descent residue_even residue_odd ![f,g,h,y*l] ![j,k]
  have ht := e (by
    simp [diag, Fin.sum_univ_two, Fin.sum_univ_four, y]
    unfold x y at hz
    linear_combination hz)
  exact ⟨ht.1 0,ht.1 1,ht.1 2,ht.2 0,ht.2 1,
    (mul_eq_zero.mp (show y*l = 0 from ht.1 3)).resolve_left y_ne⟩

theorem wall_domain : IsDomain Wall := by
  have h := biquaternion_simple (neg_ne_zero.mpr one_ne_zero) x_ne y_ne (mul_ne_zero x_ne y_ne)
  have hz : NoZeroDivisors Wall := regular_iff.mpr wall_anisotropic
  exact NoZeroDivisors.to_isDomain _

@[instance_reducible]
def wallDivision : DivisionRing Wall :=
  let _ := wall_domain
  divisionRingOfFiniteDimensional Plane Wall

theorem wall_units (z : Wall) (hz : z ≠ 0) : IsUnit z := by
  have := wall_domain
  exact FiniteDimensional.isUnit Plane hz

theorem wall_dimension : Module.finrank Plane Wall = 16 := by
  rw [Module.finrank_tensorProduct, QuaternionAlgebra.finrank_eq_four,
    QuaternionAlgebra.finrank_eq_four]

end

end Albert
end CentralSimpleAlgebrasAndCubics

