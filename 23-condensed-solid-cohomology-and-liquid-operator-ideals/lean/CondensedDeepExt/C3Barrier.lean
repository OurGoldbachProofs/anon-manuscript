import CondensedDeepExt.C3Dual
import CondensedDeepExt.C3WitnessBound
import CondensedDeepExt.C3Fixed
import CondensedDeepExt.C3Normalize
import CondensedDeepExt.C3Flag
noncomputable section
open Finset Module CondensedDeep CondensedDeep.Grass CondensedDeep.Descent
open scoped Classical
namespace CondensedDeepExt.C3Mean
variable {q : ℕ} [Fact q.Prime]


open C3Witness C3Mobius

theorem functional (hq : 11 ≤ q) {c d : ℕ → ℕ → ℝ} (h : C3Flag.Transfers q 36 c d) :
    (∑ l ∈ range 37, ∑ t ∈ range (l+1), c l t * z q l t) = z q 36 36 := by
  have h₁ (l : ℕ) :
      (∑ t ∈ range (l+1), c l t * z q l t) =
      ∑ j ∈ range 32, μ q 31 j * ∑ t ∈ range (l+1), c l t * lawPair q j l t := by
    change (∑ t ∈ range (l+1), c l t * ∑ j ∈ range 32, μ q 31 j * lawPair q j l t) = _
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => mul_left_comm _ _ _
  rw [sum_congr rfl (fun l _ => h₁ l),sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← mul_sum,duality hq h]
  rfl

theorem signed_witness (hq : 11 ≤ q) : C3Obstruction.Witness q (z q) :=
  ⟨C3WitnessBound.bounds hq,fun _ _ h => functional hq h⟩

theorem no_certificate : ¬ C3Fixed.Certificate :=
  C3Obstruction.obstruction fun q hp hq =>
    let _ : Fact q.Prime := ⟨hp⟩
    ⟨_,signed_witness hq⟩

end CondensedDeepExt.C3Mean
