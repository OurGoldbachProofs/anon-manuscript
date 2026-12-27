import LogRankSignedRectangleAndTensorSystems.LrsCMixed
import LogRankSignedRectangleAndTensorSystems.LrsCTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} [Fintype X] [Fintype Y]

-- This terminal extraction for the sparse case also applies to non-Boolean matrices.
theorem sparseZeroRectangle (M : Matrix X Y ℝ) {r : ℕ} (hr : M.rank ≤ r)
    (h : 4 * r * (∑ x, (errorSet M 0 x).card) ≤ Fintype.card X * Fintype.card Y) :
    ∃ A : Finset X, ∃ B : Finset Y,
      Fintype.card X ≤ 2 * A.card ∧ Fintype.card Y ≤ 2 * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, M x y = 0 := by
  obtain ⟨A, B, ha, hb, _, hz⟩ := sparseBasisRectangle M 0 hr h
  exact ⟨A, B, ha, hb, hz rfl⟩

-- No full-rank, square-shape or nonempty-input assumptions are needed.
theorem lovettExtraction (S : Matrix X Y ℝ) (hs : SignTable S) {r : ℕ} (hr : S.rank ≤ r)
    (c : ℝ) (h : 4 * r * (∑ x, (errorSet S c x).card) ≤ Fintype.card X * Fintype.card Y) :
    ∃ A : Finset X, ∃ B : Finset Y, ∃ t : ℝ, t ^ 2 = 1 ∧
      Fintype.card X ≤ 4 * A.card ∧ Fintype.card Y ≤ 2 * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, S x y = t := by
  obtain ⟨A, B, ha, hb, he, _⟩ := sparseBasisRectangle S c hr h
  by_cases hb0 : B.Nonempty
  · obtain ⟨z, hz⟩ := hb0
    let P := fun x => S x z = 1
    have hc := Finset.card_filter_add_card_filter_not (s := A) P
    by_cases hh : Fintype.card X ≤ 4 * (A.filter P).card
    · refine ⟨A.filter P, B, 1, one_pow _, hh, hb, ?_⟩
      intro x hx y hy
      obtain ⟨hxa, hxp⟩ := Finset.mem_filter.mp hx
      exact (he x hxa y hy z hz).trans hxp
    · refine ⟨A.filter (fun x => ¬ P x), B, -1, by norm_num, by omega, hb, ?_⟩
      intro x hx y hy
      obtain ⟨hxa, hxp⟩ := Finset.mem_filter.mp hx
      rw [he x hxa y hy z hz]
      have hz' : (S x z - 1) * (S x z + 1) = 0 := by linarith only [hs x z]
      rcases mul_eq_zero.mp hz' with e | e
      · exact False.elim (hxp (sub_eq_zero.mp e))
      · linarith only [e]
  · exact ⟨A, B, 1, one_pow _, by omega, hb,
      fun _ _ y hy => False.elim (hb0 ⟨y, hy⟩)⟩

theorem lovettArea (S : Matrix X Y ℝ) (hs : SignTable S) {r : ℕ} (hr : S.rank ≤ r)
    (c : ℝ) (h : 4 * r * (∑ x, (errorSet S c x).card) ≤ Fintype.card X * Fintype.card Y) :
    ∃ A : Finset X, ∃ B : Finset Y, ∃ t : ℝ, t ^ 2 = 1 ∧
      Fintype.card X * Fintype.card Y ≤ 8 * (A.card * B.card) ∧
      ∀ x ∈ A, ∀ y ∈ B, S x y = t := by
  obtain ⟨A, B, t, ht, ha, hb, hm⟩ := lovettExtraction S hs hr c h
  exact ⟨A, B, t, ht, by linarith only [Nat.mul_le_mul ha hb], hm⟩

end LogRankSignedRectangleAndTensorSystems
