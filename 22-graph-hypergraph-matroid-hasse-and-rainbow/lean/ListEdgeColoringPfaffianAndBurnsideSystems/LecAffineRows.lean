import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewSpecialize
import ListEdgeColoringPfaffianAndBurnsideSystems.LecOffset
import ListEdgeColoringPfaffianAndBurnsideSystems.LecInterchange
import ListEdgeColoringPfaffianAndBurnsideSystems.LecFrobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Minus
variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

variable (p : ℕ)

noncomputable def shifted :=
  (affineShift (offset J p)).mapMatrix (Skew.graphMatrix J (ZMod p) (Complete.flags d))

theorem shifted_apply (i j : Anti.I m) :
    shifted J p i j = ∑ e, ∑ b : Bool, if ends J e b = i ∧ ends J e (!b) = j then
      Skew.eps b * (MvPolynomial.X e + MvPolynomial.C (offset J p e)) else 0 := by
  unfold shifted Skew.graphMatrix
  rw [Skew.map_incidence]
  simp only [Skew.incidence, Matrix.of_apply, Function.comp_apply, affineShift,
    MvPolynomial.eval₂Hom_X']

theorem swapped_row (i : Anti.I m) :
    MvPolynomial.commAlgEquiv (ZMod p) (Anti.I m) (Complete.Edge d)
      (Glynn.linear (shifted J p) i) =
    MvPolynomial.C (Anti.base p i) +
      ∑ e, MvPolynomial.C (direction J p e i) * MvPolynomial.X e := by
  rw [← offset_base J p i, map_sum, ← Finset.sum_add_distrib]
  simp only [Glynn.linear, shifted_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, direction, Finset.mul_sum, map_sum, map_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : ends J e b = i
  · rw [Fintype.sum_eq_single (ends J e (!b))]
    · cases b <;> simp [h, Skew.eps] <;> ring
    intro j hj
    simp [Ne.symm hj]
  simp [h]

end Minus

end Lec
