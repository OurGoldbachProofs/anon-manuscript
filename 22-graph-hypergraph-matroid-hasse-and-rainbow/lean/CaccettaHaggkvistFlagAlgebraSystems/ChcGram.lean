import CaccettaHaggkvistFlagAlgebraSystems.ChcScore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type}

/-- A one-row rational factor. The two free vertices are sampled independently. -/
theorem rank_one (s : Finset V) (v : V → ℤ) :
    0 ≤ ∑ z ∈ s, ∑ w ∈ s, v z * v w := by
  rw [show (∑ z ∈ s, ∑ w ∈ s, v z * v w) = (∑ z ∈ s, v z) ^ 2 by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm]
  exact sq_nonneg _

theorem gram_nonneg (s : Finset V) (A : V → V → Prop) (x y : V) :
    0 ≤ ∑ z ∈ s, ∑ w ∈ s, gram (mark A x y) (mark A x z) (mark A x w)
      (mark A y z) (mark A y w) := by
  unfold gram
  simp only [← Finset.mul_sum]
  apply mul_nonneg (mul_nonneg den_pos.le den_pos.le)
  cases mark A x y with
  | blank =>
    simpa using rank_one s (fun z => vec0 (mark A x z) (mark A y z))
  | arrow =>
    simp only [reduceCtorEq, ↓reduceIte, Finset.sum_add_distrib]
    exact add_nonneg (rank_one s (fun z => vec1 (mark A x z) (mark A y z)))
      (rank_one s (fun z => vec2 (mark A x z) (mark A y z)))
  | back => simp

end Chc
