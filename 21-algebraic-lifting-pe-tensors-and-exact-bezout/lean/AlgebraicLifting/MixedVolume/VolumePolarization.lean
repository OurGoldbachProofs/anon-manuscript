import AlgebraicLifting.MixedVolume.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Polarization on the diagonal

On a repeated body, the polarization is the highest forward difference
of a pure power. The normalization includes dimension zero.
-/

noncomputable section
namespace AlgebraicLifting.MixedVolume
open scoped Pointwise
open MeasureTheory Finset
variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem alternating_card_power (s : Finset ι) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * (t.card : ℝ) ^ s.card) =
    (s.card.factorial : ℝ) := by
  rw [sum_powerset_apply_card (fun k : ℕ => (-1 : ℝ) ^ (s.card - k) * (k : ℝ) ^ s.card)]
  have h := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun r => r ^ s.card) s.card 0
  rw [fwdDiff_iter_eq_factorial, Pi.natCast_apply] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add]
  push_cast
  ring

theorem volume_dilate (Q : Set (ι → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • Q) = r ^ Fintype.card ι * volume.real Q := by
  rw [Measure.real, Measure.real, Measure.addHaar_smul_of_nonneg _ hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Module.finrank_fintype_fun_eq_card]

omit [Fintype ι] in
theorem repeated_sum (Q : Set (ι → ℝ)) (hc : Convex ℝ Q) (hne : Q.Nonempty)
    {α : Type} (s : Finset α) : ∑ _ ∈ s, Q = (s.card : ℝ) • Q := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, card_empty, Nat.cast_zero, Set.zero_smul_set hne]
  | @insert i s hi ih =>
    rw [sum_insert hi, ih, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      hc.add_smul (by positivity) (by positivity), one_smul, add_comm]

/-- The unmixed body has mixed volume equal to its normalized volume. -/
theorem mixedVolume_unmixed (Q : Set (ι → ℝ)) (hc : Convex ℝ Q) (hne : Q.Nonempty) :
    mixedVolume (fun _ => Q) = (Fintype.card ι).factorial * volume.real Q := by
  have h := alternating_card_power (univ : Finset ι)
  rw [card_univ] at h
  rw [mixedVolume, ← h, sum_mul]
  apply sum_congr rfl
  intro s _
  rw [repeated_sum Q hc hne, volume_dilate _ (Nat.cast_nonneg _), mul_assoc]

end AlgebraicLifting.MixedVolume
