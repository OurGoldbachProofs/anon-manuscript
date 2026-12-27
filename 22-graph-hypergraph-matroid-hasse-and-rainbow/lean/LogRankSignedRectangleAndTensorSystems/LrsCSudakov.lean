import LogRankSignedRectangleAndTensorSystems.LrsCMonochrome
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- Signed excess on four complementary blocks sums to zero. Either the original
-- block already has the desired direction, or a complementary block does.
theorem complementaryDeficit {a b c d δ : ℝ} (hz : a + b + c + d = 0)
    (hd : 0 ≤ δ) (ha : δ ≤ |a|) :
    a ≤ -δ / 3 ∨ b ≤ -δ / 3 ∨ c ≤ -δ / 3 ∨ d ≤ -δ / 3 := by
  rcases le_abs.mp ha with h|h
  · by_contra hh
    simp only [not_or, not_le] at hh
    linarith only [hz, h, hh.2.1, hh.2.2.1, hh.2.2.2]
  · exact Or.inl (by linarith only [h, hd])

-- A direct square-root potential replaces the dyadic count in the
-- density-decrement argument of Sudakov and Tomon.
theorem rootDecrement {x y ρ : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : y ≤ x - ρ * Real.sqrt x) :
    2 * Real.sqrt y + ρ ≤ 2 * Real.sqrt x := by
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hx)
  linarith only [h, Real.sq_sqrt hx.le, Real.sq_sqrt hy,
    sq_nonneg (Real.sqrt x - Real.sqrt y)]

theorem decrementDuration (p : ℕ → ℝ) {ρ : ℝ} {N : ℕ}
    (hp : ∀ i ≤ N, 0 ≤ p i) (h : ∀ i < N, 0 < p i ∧
      p (i + 1) ≤ p i - ρ * Real.sqrt (p i)) :
    2 * Real.sqrt (p N) + N * ρ ≤ 2 * Real.sqrt (p 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs := ih (fun i hi => hp i (by omega)) (fun i hi => h i (by omega))
    obtain ⟨hx, hy⟩ := h N (Nat.lt_succ_self _)
    have hr := rootDecrement hx (hp (N+1) le_rfl) hy
    rw [Nat.cast_succ]
    linarith only [hs, hr]

theorem densityStopping (p : ℕ → ℝ) {ρ τ : ℝ} {N : ℕ}
    (ht : 0 < τ) (hp : ∀ i ≤ N, 0 ≤ p i)
    (h : ∀ i < N, τ ≤ p i → p (i + 1) ≤ p i - ρ * Real.sqrt (p i))
    (hN : 2 * Real.sqrt (p 0) < N * ρ) :
    ∃ i ≤ N, p i < τ := by
  by_contra hf
  have hh : ∀ i ≤ N, τ ≤ p i := fun i hi =>
    le_of_not_gt fun hlt => hf ⟨i, hi, hlt⟩
  have ht' := decrementDuration p hp fun i hi =>
    ⟨ht.trans_le (hh i hi.le), h i hi (hh i hi.le)⟩
  linarith only [ht', hN, Real.sqrt_nonneg (p N)]

theorem halvingSideLength (n : ℕ → ℕ) {N : ℕ}
    (h : ∀ i < N, n i ≤ 2 * n (i + 1)) : n 0 ≤ 2 ^ N * n N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs := ih fun i hi => h i (by omega)
    rw [pow_succ, mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ (h N (Nat.lt_succ_self _)))

-- The terminal numerical budget and the rank hypothesis suffice for any
-- rectangular shape, including an empty side.
theorem decrementExtraction {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) {r : ℕ} (hr : M.rank ≤ r)
    (h : 8 * r * (∑ x, (errorSet M 0 x).card) ≤ Fintype.card X * Fintype.card Y) :
    ∃ A : Finset X, ∃ B : Finset Y,
      Fintype.card X ≤ 2 * A.card ∧ Fintype.card Y ≤ 2 * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, M x y = 0 := by
  apply sparseZeroRectangle M hr
  linarith only [h, Nat.zero_le (Fintype.card X * Fintype.card Y)]

end LogRankSignedRectangleAndTensorSystems
