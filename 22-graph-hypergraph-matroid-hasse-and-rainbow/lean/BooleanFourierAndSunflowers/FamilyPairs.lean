module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Family
open Finset


variable {α ι : Type*} [DecidableEq α]

def pairWeight (a b : ℕ) : ℚ := ((a + b).choose a : ℚ)⁻¹

theorem weightStep (a b : ℕ) (ha : 0 < a) :
    (a : ℚ) * pairWeight (a - 1) b = (a + b : ℚ) * pairWeight a b := by
  have hp : (0 : ℚ) < ((a - 1 + b).choose (a - 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : a - 1 ≤ a - 1 + b)
  have hq : (0 : ℚ) < ((a + b).choose a : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : a ≤ a + b)
  unfold pairWeight
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hp.ne' hq.ne']
  have h := Nat.add_one_mul_choose_eq (a - 1 + b) (a - 1)
  rw [show a - 1 + b + 1 = a + b by omega, show a - 1 + 1 = a by omega,
      mul_comm _ a] at h
  exact_mod_cast h.symm

/-- Expose the first element of a uniformly ordered ground set. -/
theorem firstElement {U A B : Finset α} (ha : A ⊆ U) (hb : B ⊆ U)
    (hd : Disjoint A B) (hp : 0 < #A) :
    (∑ x ∈ U, if x ∉ B then pairWeight #(A.erase x) #B else 0) =
      (#U : ℚ) * pairWeight #A #B := by
  have e (x : α) : (if x ∉ B then pairWeight #(A.erase x) #B else 0) =
      pairWeight #A #B + (if x ∈ A then pairWeight (#A - 1) #B - pairWeight #A #B else 0) -
      (if x ∈ B then pairWeight #A #B else 0) := by
    by_cases hx : x ∈ A
    · simp [hx, disjoint_left.mp hd hx, card_erase_of_mem hx]
    · by_cases hy : x ∈ B <;> simp [hx, hy]
  simp_rw [e]
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.mpr ha,
    inter_eq_right.mpr hb]
  simp only [sum_const, nsmul_eq_mul]
  linarith only [weightStep #A #B hp]

theorem bollobasOn (U : Finset α) (I : Finset ι) (A B : ι → Finset α)
    (ha : ∀ i ∈ I, A i ⊆ U) (hb : ∀ i ∈ I, B i ⊆ U)
    (h : ∀ i ∈ I, ∀ j ∈ I, Disjoint (A i) (B j) ↔ i = j) :
    ∑ i ∈ I, pairWeight #(A i) #(B i) ≤ 1 := by
  classical
  induction U using Finset.strongInductionOn generalizing I A B with
  | _ U ih =>
    rcases I.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · simp [h0]
    by_cases he : ∃ j ∈ I, A j = ∅
    · obtain ⟨j, hj, he⟩ := he
      have hs : I = {j} := by
        ext a
        exact ⟨fun h' => mem_singleton.mpr ((h j hj a h').mp (by simp [he])).symm,
          fun h' => mem_singleton.mp h' ▸ hj⟩
      simp [hs, he, pairWeight]
    have hp (j) (hj : j ∈ I) : 0 < #(A j) :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr fun hz => he ⟨j, hj, hz⟩)
    have hu : (0 : ℚ) < #U := by
      exact_mod_cast (hp i hi).trans_le (card_le_card (ha i hi))
    apply (mul_le_mul_iff_right₀ hu).mp
    rw [mul_sum, mul_one]
    have hstep (x) (hx : x ∈ U) :
        ∑ j ∈ I, (if x ∉ B j then pairWeight #((A j).erase x) #(B j) else 0) ≤ 1 := by
      rw [← sum_filter]
      refine ih (U.erase x) (erase_ssubset hx) _ (fun j => (A j).erase x) B ?_ ?_ ?_
      · exact fun j hj => erase_subset_erase _ (ha _ (mem_filter.mp hj).1)
      · exact fun j hj => subset_erase.mpr ⟨hb j (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
      · intro j hj k hk
        rw [← h j (mem_filter.mp hj).1 k (mem_filter.mp hk).1]
        refine ⟨fun hd => disjoint_right.mpr ?_, fun hd => hd.mono_left (erase_subset _ _)⟩
        intro y hy hya
        have hyx : y ≠ x := by rintro rfl; exact (mem_filter.mp hk).2 hy
        exact disjoint_right.mp hd hy (mem_erase.mpr ⟨hyx, hya⟩)
    have ht := sum_le_sum hstep
    rw [sum_comm] at ht
    simp only [sum_const, nsmul_eq_mul, mul_one] at ht
    apply le_trans _ ht
    exact sum_le_sum fun j hj =>
      (firstElement (ha j hj) (hb j hj) ((h j hj j hj).mpr rfl) (hp j hj)).ge

theorem bollobas (I : Finset ι) (A B : ι → Finset α)
    (h : ∀ i ∈ I, ∀ j ∈ I, Disjoint (A i) (B j) ↔ i = j) :
    ∑ i ∈ I, ((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹ ≤ 1 :=
  bollobasOn (I.biUnion fun i => A i ∪ B i) I A B
    (fun _ hi => subset_biUnion_of_mem _ hi |>.trans' subset_union_left)
    (fun _ hi => subset_biUnion_of_mem _ hi |>.trans' subset_union_right) h

end BooleanFourierAndSunflowers.Family
