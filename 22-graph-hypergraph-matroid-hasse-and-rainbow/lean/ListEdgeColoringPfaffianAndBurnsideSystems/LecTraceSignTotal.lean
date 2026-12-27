import ListEdgeColoringPfaffianAndBurnsideSystems.LecTraceSign
import ListEdgeColoringPfaffianAndBurnsideSystems.LecStarterResidue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers


variable {p : ℕ} [NeZero p]

/-- The two initial parameters give a square factor p², and the two independent
starters give the square of their signed sum. -/
theorem encode_sum (ho : Odd p) :
    (∑ D : Data p, weight (encode D).val) =
      ((p-1).factorial : ℤ) * (p : ℤ) ^ 2 * (Equiv.Perm.sign (reverseLayers p) : ℤ) *
        (Cyclic.total p) ^ 2 := by
  simp only [Fintype.sum_prod_type, weight_encode ho, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, card_fixedZero, ZMod.card, nsmul_eq_mul]
  unfold Cyclic.total
  ring

end Lec.Layers

