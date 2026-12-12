import Slots
import Mathlib.Algebra.Field.ZMod

open Polynomial
noncomputable section
namespace Slot
abbrev F := ZMod 3

def line (v : F × F) : F[X] := C v.1 * X + C v.2
def box : Finset F[X] := Finset.univ.image line
def testP : F[X] := -(X^4) + 1

theorem lineInjective : Function.Injective line := by
  intro x y h
  apply Prod.ext
  · simpa [line, coeff_add, coeff_C_mul] using congrArg (fun q : F[X] => q.coeff 1) h
  · simpa [line] using congrArg (fun q : F[X] => q.coeff 0) h

theorem memBox (q : F[X]) : q ∈ box ↔ q.natDegree < 2 := by
  simp only [box, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v,rfl⟩
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    exact max_lt (lt_of_le_of_lt (natDegree_mul_le) (by simp)) (by simp)
  · intro h
    refine ⟨(q.coeff 1, q.coeff 0), ?_⟩
    ext i
    match i with
    | 0 => simp [line]
    | 1 => simp [line]
    | k+2 => simp [line,
        coeff_eq_zero_of_natDegree_lt (show q.natDegree < k+2 by lia)]

theorem testDegree : testP.natDegree = 4 := by
  rw [testP, natDegree_add_eq_left_of_natDegree_lt] <;> simp

theorem testExact : derivative (X^5 + X : F[X]) = testP := by
  have he : (5 : F) = -1 := by decide
  simp [testP, derivative_pow, he]

theorem lineValue (a b : F) : resultant (line (a,b)) testP =
    if a = 0 then b^4 else a^4 * (1 - (-b/a)^4) := by
  rw [testDegree]
  by_cases h : a = 0
  · simp [line, h]
  rw [ite_eq_right h]
  have e : line (a,b) = C a * (X + C (b/a)) := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ _ h]
    rfl
  rw [e, natDegree_C_mul h, natDegree_X_add_C, resultant_C_mul_left,
    resultant_X_add_C_left _ _ _ testDegree.le]
  simp [testP, neg_div, sub_eq_neg_add]

theorem cartierCounterexample :
    testP = derivative (X^5 + X : F[X]) ∧ testP.natDegree < 3*2 ∧
    ∑ q ∈ box, resultant (q + 0) testP = (1 : F) := by
  refine ⟨testExact.symm, by rw [testDegree]; decide, ?_⟩
  rw [box, Finset.sum_image lineInjective.injOn, Fintype.sum_prod_type]
  trans ∑ a : F, ∑ b : F, if a = 0 then b^4 else a^4 * (1 - (-b/a)^4)
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [add_zero, lineValue]
  have hu : (Finset.univ : Finset F) = {0,1,2} := by decide
  simp only [hu, Finset.sum_insert (by decide : (0 : F) ∉ ({1,2} : Finset F)),
    Finset.sum_insert (by decide : (1 : F) ∉ ({2} : Finset F)), Finset.sum_singleton]
  norm_num
  decide +kernel

end Slot
