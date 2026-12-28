import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {A : Type*} [CommRing A]

/-- A split norm has a unipotent motion. The same shear on both columns
preserves the determinant. This tests the norm obstruction alone. -/
def splitTop (ι s a d : A) : A := a + s * (d - ι * a)

def splitBottom (ι s a d : A) : A := d + ι * s * (d - ι * a)

theorem split_shear_fixed (ι s a d : A) :
    splitBottom ι s a d - ι * splitTop ι s a d = d - ι * a := by
  unfold splitTop splitBottom
  ring

theorem split_shear_add (ι s t a d : A) :
    splitTop ι s (splitTop ι t a d) (splitBottom ι t a d) = splitTop ι (s + t) a d ∧
    splitBottom ι s (splitTop ι t a d) (splitBottom ι t a d) = splitBottom ι (s + t) a d := by
  constructor
  · change splitTop ι t a d + s * (splitBottom ι t a d - ι * splitTop ι t a d) = _
    rw [split_shear_fixed]
    unfold splitTop
    ring
  · change splitBottom ι t a d + ι * s * (splitBottom ι t a d - ι * splitTop ι t a d) = _
    rw [split_shear_fixed]
    unfold splitBottom
    ring

theorem split_shear_determinant (ι s a b c d : A) :
    splitTop ι s a d * splitBottom ι s b c -
      splitTop ι s b c * splitBottom ι s a d = a * c - b * d := by
  unfold splitTop splitBottom
  ring

theorem split_shear_affine {ι : A} (hι : ι ^ 2 = -1) (s a d : A) :
    splitBottom ι s a d ^ 2 + splitTop ι s a d ^ 2 =
      d ^ 2 + a ^ 2 + 2 * s * (d - ι * a) * (ι * d + a) := by
  unfold splitTop splitBottom
  calc
    _ = d ^ 2 + a ^ 2 + 2 * s * (d - ι * a) * (ι * d + a) +
        (ι ^ 2 + 1) * (s * (d - ι * a)) ^ 2 := by ring
    _ = _ := by rw [hι, neg_add_cancel, zero_mul, add_zero]

/-- Concrete orbit with nonconstant a,d and constant cube parameter one.
Its determinant completion uses b = -1 and c = ι. -/
theorem split_norm_counterexample {K : Type*} [Field K] {ι : K} (hι : ι ^ 2 = -1) :
    ∃ a d N : Polynomial K, a ≠ 0 ∧ d ≠ 0 ∧ N ≠ 0 ∧
      a.natDegree = 1 ∧ d.natDegree = 1 ∧ N.natDegree ≤ 1 ∧
      a * Polynomial.C ι - (-1) * d = 1 ∧ d ^ 2 + a ^ 2 * 1 ^ 3 = N := by
  have hi : ι ≠ 0 := by
    intro h
    rw [h, sq, mul_zero] at hι
    exact (neg_ne_zero.mpr one_ne_zero) hι.symm
  have hi2 : Polynomial.C ι ^ 2 = -1 := by rw [← map_pow, hι, map_neg, map_one]
  let X := (Polynomial.X : Polynomial K)
  have ha : (Polynomial.C ι * X).natDegree = 1 := by
    simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow 1 ι hi
  have hd : (X + 1).natDegree = 1 := by
    simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : K)
  have hn : (1 + 2 * X).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · rw [Polynomial.natDegree_one]
      exact Nat.zero_le _
    · exact Polynomial.natDegree_mul_le.trans (by simp [X])
  refine ⟨Polynomial.C ι * X, X + 1, 1 + 2 * X, ?_, ?_, ?_, ha, hd, hn, ?_, ?_⟩
  · intro h
    rw [h, Polynomial.natDegree_zero] at ha
    exact Nat.zero_ne_one ha
  · intro h
    rw [h, Polynomial.natDegree_zero] at hd
    exact Nat.zero_ne_one hd
  · intro h
    have hv := congrArg (Polynomial.eval (0 : K)) h
    simp [X] at hv
  · rw [mul_right_comm, ← sq, hi2]
    ring
  · rw [mul_pow, hi2]
    ring

end ZariskiCancellationCharZeroDimThree
