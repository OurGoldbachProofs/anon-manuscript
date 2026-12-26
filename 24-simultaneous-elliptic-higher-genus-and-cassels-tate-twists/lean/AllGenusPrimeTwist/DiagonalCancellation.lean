import AllGenusPrimeTwist.Diagonal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AllGenusPrimeTwist.Frequency
open Matrix
variable {K ι : Type} [Field K] [CharP K 2] {n v : ℕ}

/-- Shared parameters detect precisely the sums on their fibers. -/
theorem grouped [Fintype ι] [DecidableEq ι] (p : Fin n → ι)
    (G : Matrix (Fin n) (Fin n) K) (t dt : ι → K)
    (Z dZ : Matrix (Fin n) (Fin v) K) (a : Fin v → K) :
    dotProduct a ((tangent G (t ∘ p) (dt ∘ p) Z dZ).mulVec a) =
      ∑ j, dt j * (∑ i with p i = j, Z.mulVec a i)^2 := by
  rw [diagonalCancellation, ← Finset.sum_fiberwise Finset.univ p]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CharTwo.sum_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.comp_apply,(Finset.mem_filter.mp hi).2]

theorem missed (h : K) : h * ((1 : K) + 1)^2 = 0 := by
  rw [CharTwo.add_self_eq_zero]; simp

theorem projected (n m c d r a : ℤ) :
    (2*d+r+c) + (2*m+2*(n-c-d-a)-(r-2*a)) - (n+m) = n+m-c := by ring

theorem gap (b c : ℤ) (hc : 0 ≤ c) : b-c < b+1 := by omega

end AllGenusPrimeTwist.Frequency
