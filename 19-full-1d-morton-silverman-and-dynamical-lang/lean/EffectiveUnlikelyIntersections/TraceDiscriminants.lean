import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.TraceDiscriminants

section Lattices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def TraceRestriction (small large change : Matrix ι ι ℤ) : Prop :=
  small = change.transpose * large * change

theorem determinant_index {small large change : Matrix ι ι ℤ}
    (h : TraceRestriction small large change) :
    small.det.natAbs = change.det.natAbs^2 * large.det.natAbs := by
  unfold TraceRestriction at h
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Int.natAbs_mul, Int.natAbs_mul]
  ring

theorem integral_upper {small large change : Matrix ι ι ℤ}
    (h : TraceRestriction small large change) (full : change.det ≠ 0) :
    large.det.natAbs ≤ small.det.natAbs := by
  rw [determinant_index h]
  exact Nat.le_mul_of_pos_left _ (pow_pos (Int.natAbs_pos.mpr full) _)

theorem quotient_order {small large change : Matrix ι ι ℤ}
    (h : TraceRestriction small large change) :
    change.det.natAbs ∣ small.det.natAbs := by
  rw [determinant_index h, sq]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem proper_index {small large change : Matrix ι ι ℤ}
    (h : TraceRestriction small large change)
    (proper : 2 ≤ change.det.natAbs) :
    4 * large.det.natAbs ≤ small.det.natAbs := by
  rw [determinant_index h]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left proper 2)

end Lattices

def TateDimension (hom commutant : ℕ) : Prop :=
  hom = commutant

def DetectedMinor (n constraints ambient : ℕ) : Prop :=
  constraints + n ≤ ambient

theorem rank_stop {lower upper r s : ℕ} (tate : TateDimension r s)
    (algebraic : lower ≤ r) (linear : s ≤ upper) (meet : upper ≤ lower) :
    lower = r ∧ upper = s := by
  unfold TateDimension at tate
  omega

theorem matrix_stop {lower r s constraints ambient : ℕ}
    (tate : TateDimension r s) (algebraic : lower ≤ r)
    (linear : DetectedMinor s constraints ambient)
    (certificate : constraints + lower = ambient) :
    lower = r := by
  unfold DetectedMinor at linear
  exact (rank_stop tate algebraic (show s ≤ lower by omega) le_rfl).1

end EffectiveUnlikelyIntersections.TraceDiscriminants

#print axioms EffectiveUnlikelyIntersections.TraceDiscriminants.determinant_index
#print axioms EffectiveUnlikelyIntersections.TraceDiscriminants.integral_upper
#print axioms EffectiveUnlikelyIntersections.TraceDiscriminants.quotient_order
#print axioms EffectiveUnlikelyIntersections.TraceDiscriminants.proper_index
#print axioms EffectiveUnlikelyIntersections.TraceDiscriminants.rank_stop
#print axioms EffectiveUnlikelyIntersections.TraceDiscriminants.matrix_stop
