import AlgebraicLifting.LogConcave.Alexandrov

/-! Normalization by the factorial, and the two-body sequence. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex Function
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q R X Y Z : Set (ι → ℝ)} {i j : ι}


def term (P Q : Set (ι → ℝ)) (k : ℕ) : ℝ :=
  mixedCoeff P Q k / (Fintype.card ι).factorial

theorem term_nonneg (p : Body P) (q : Body Q) (k : ℕ) : 0 ≤ term P Q k := by
  unfold term mixedCoeff
  split
  · exact div_nonneg (mixed_nonneg _ (pattern_body p q _)) (by positivity)
  simp

theorem term_zero (p : Body P) (Q : Set (ι → ℝ)) : term P Q 0 = volume.real P := by
  rw [term, coeff_zero p, mul_div_cancel_left₀ _ (by positivity)]

theorem reverse (P Q : Set (ι → ℝ)) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    term P Q k = term Q P (Fintype.card ι - k) := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (show k ≤ #(univ : Finset ι) by simpa)
  have he : pattern P Q s = pattern Q P sᶜ := by
    funext i
    by_cases hi : i ∈ s <;> simp [pattern, hi]
  unfold term
  rw [← hs, ← card_compl, mixedCoeff_card, mixedCoeff_card, he]

theorem term_last (P : Set (ι → ℝ)) (q : Body Q) :
    term P Q (Fintype.card ι) = volume.real Q := by
  rw [reverse P Q le_rfl, Nat.sub_self, term_zero q]

theorem normalize {a b c d : ℝ} (h : a*b ≤ c^2) :
    (a/d)*(b/d) ≤ (c/d)^2 := by
  rw [div_mul_div_comm, div_pow, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem first_step (p : Body P) (q : Body Q) (hm : 2 ≤ Fintype.card ι) :
    term P Q 0 * term P Q 2 ≤ term P Q 1 ^ 2 := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  unfold term
  rw [coeff_zero p]
  exact normalize (minkowski_second p q hm)

theorem last_step (p : Body P) (q : Body Q) (hm : 2 ≤ Fintype.card ι) :
    term P Q (Fintype.card ι - 2) * term P Q (Fintype.card ι) ≤
      term P Q (Fintype.card ι - 1) ^ 2 := by
  have h := first_step q p hm
  rw [reverse Q P (Nat.zero_le _), reverse Q P hm, reverse Q P (show 1 ≤ _ by omega),
    Nat.sub_zero, mul_comm] at h
  exact h

/-- The two extremal interior indices, in arbitrary dimension. -/
theorem endpoints (p : Body P) (q : Body Q) {k : ℕ} (hk : 1 ≤ k)
    (hl : k < Fintype.card ι) (he : k = 1 ∨ k+1 = Fintype.card ι) :
    term P Q (k-1) * term P Q (k+1) ≤ term P Q k ^ 2 := by
  rcases he with rfl|he
  · exact first_step p q hl
  convert last_step p q (by omega) using 2 <;> congr 1 <;> omega

/-- All interior indices for compact convex sets of dimensions two and three. -/
theorem through_three (p : Body P) (q : Body Q) (hm : Fintype.card ι ≤ 3)
    {k : ℕ} (hk : 1 ≤ k) (hl : k < Fintype.card ι) :
    term P Q (k-1) * term P Q (k+1) ≤ term P Q k ^ 2 :=
  endpoints p q hk hl (by omega)

end AlgebraicLifting.LogConcave
