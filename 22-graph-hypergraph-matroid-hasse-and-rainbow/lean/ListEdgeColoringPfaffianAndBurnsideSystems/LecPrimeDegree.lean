import ListEdgeColoringPfaffianAndBurnsideSystems.LecAlternant
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPath
import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompletePaint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Cyclic
variable {p : ℕ} [Fact p.Prime]

theorem starter_unit (hp : Odd p) : (total p : ZMod p) ≠ 0 := by
  have hn := mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun i (_ : i ∈ (Finset.univ : Finset (Half p))) => half_ne i))
    (Path.path_sum_ne_zero (order hp))
  rw [← alternant_sum hp] at hn
  exact left_ne_zero_of_mul hn

theorem signed_nonzero (hp : Odd p) : Rounds.signed (ZMod p) ≠ 0 := by
  intro h
  apply starter_unit hp
  rw [← residue, h, Int.cast_zero]

end Cyclic

/-- The complete graph of odd prime degree, with all three thresholds. -/
theorem prime_degree {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (k : ℕ) :
    Complete.Thresholds p k := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [ZMod.card] using Complete.thresholds_of_signed (V := ZMod p)
    (by rwa [ZMod.card]) (Cyclic.signed_nonzero ho) k

end Lec
