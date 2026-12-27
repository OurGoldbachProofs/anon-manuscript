import LogRankSignedRectangleAndTensorSystems.LrsBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y]

-- Markov's inequality in integral form. No divisibility assumption on either side.
theorem lightRows (w : X → ℕ) (q n : ℕ)
    (h : 2 * q * (∑ x, w x) ≤ Fintype.card X * n) :
    ∃ A : Finset X, Fintype.card X ≤ 2 * A.card ∧ ∀ x ∈ A, q * w x ≤ n := by
  let A := Finset.univ.filter fun x => q * w x ≤ n
  let B := Finset.univ.filter fun x => ¬ q * w x ≤ n
  have hc : A.card + B.card = Fintype.card X :=
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => q * w x ≤ n)).trans
      Finset.card_univ
  refine ⟨A, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  by_contra hh
  have hb : Fintype.card X < 2 * B.card := by omega
  have hp : 0 < B.card := by omega
  have hs : B.card * (n + 1) ≤ q * (∑ x, w x) := by
    calc
      _ = ∑ _ ∈ B, (n + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ B, q * w x :=
        Finset.sum_le_sum fun x hx => Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, q * w x := Finset.sum_le_sum_of_subset (Finset.subset_univ B)
      _ = _ := (Finset.mul_sum _ _ _).symm
  linarith only [Nat.mul_le_mul_right n hb.le, hs, h, hp]

-- Delete the union of the exceptional coordinates of a family of light rows.
theorem residualColumns {I : Type} [Fintype I] (bad : I → Finset Y) {r : ℕ}
    (hi : Fintype.card I ≤ r) (h : ∀ i, 2 * r * (bad i).card ≤ Fintype.card Y) :
    ∃ B : Finset Y, Fintype.card Y ≤ 2 * B.card ∧ ∀ y ∈ B, ∀ i, y ∉ bad i := by
  classical
  let T := Finset.univ.biUnion bad
  have hb : 2 * T.card ≤ Fintype.card Y := by
    by_cases hr : r = 0
    · have hi0 : Fintype.card I = 0 := by omega
      have ht : T.card ≤ ∑ i, (bad i).card := Finset.card_biUnion_le
      have : IsEmpty I := Fintype.card_eq_zero_iff.mp hi0
      have ht0 : T.card ≤ 0 := by simpa using ht
      omega
    have ht : T.card ≤ ∑ i, (bad i).card := Finset.card_biUnion_le
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hs
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hr)
    linarith only [hs, Nat.mul_le_mul_left (2 * r) ht, Nat.mul_le_mul_right (Fintype.card Y) hi]
  refine ⟨Finset.univ \ T, ?_, ?_⟩
  · have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ] at hc
    omega
  · intro y hy i hyi
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hyi⟩)

end LogRankSignedRectangleAndTensorSystems
