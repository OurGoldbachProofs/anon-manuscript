import MortonSilverman1D.CommunityInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Finset

noncomputable def pairAvg {α : Type} (T : Finset α) (e : α → α → ℝ) : ℝ :=
  (∑ x ∈ T, ∑ y ∈ T, e x y) / (T.card * ((T.card : ℝ) - 1))

theorem twice_choose_two {n : ℕ} (hn : 1 ≤ n) :
    2 * (n.choose 2 : ℝ) = n * ((n : ℝ) - 1) := by
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn, ← Nat.cast_mul, Nat.choose_two_right]
  exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))

theorem powerset_pair_mean {α : Type} (T : Finset α) (e : α → α → ℝ)
    (diag : ∀ x, e x x = 0) {q : ℕ} (hq : 2 ≤ q) (hL : q ≤ T.card) :
    (∑ Q ∈ T.powersetCard q, ∑ x ∈ Q, ∑ y ∈ Q, e x y) /
      ((T.powersetCard q).card : ℝ) =
    ((q : ℝ) * (q - 1 : ℝ) / (T.card * ((T.card : ℝ) - 1))) *
      ∑ x ∈ T, ∑ y ∈ T, e x y := by
  classical
  have aux (Q : Finset α) (hs : Q ⊆ T) :
      (∑ x ∈ Q, ∑ y ∈ Q, e x y) =
      ∑ x ∈ T, ∑ y ∈ T, if ({x,y} : Finset α) ⊆ Q then e x y else 0 := by
    apply sum_subset_zero_on_sdiff hs
    · intro x hx
      exact sum_eq_zero fun y _ => ite_eq_right fun h =>
        (mem_sdiff.mp hx).2 (h (by simp))
    · intro x hx
      apply sum_subset_zero_on_sdiff hs
      · intro y hy
        exact ite_eq_right fun h => (mem_sdiff.mp hy).2 (h (by simp))
      · intro y hy
        simp [insert_subset_iff, hx, hy]
  have count (x : α) (hx : x ∈ T) (y : α) (hy : y ∈ T) :
      (∑ Q ∈ T.powersetCard q, if ({x,y} : Finset α) ⊆ Q then e x y else 0) =
        ((T.card - 2).choose (q - 2) : ℝ) * e x y := by
    by_cases h : x = y
    · simp [h, diag]
    have hc : ({x,y} : Finset α).card = 2 := by simp [h]
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      card_filter_powersetCard_subset _ _ _ (by simp [insert_subset_iff, hx, hy])
        (by rwa [hc]), hc]
  have total : (∑ Q ∈ T.powersetCard q, ∑ x ∈ Q, ∑ y ∈ Q, e x y) =
      ((T.card - 2).choose (q - 2) : ℝ) * ∑ x ∈ T, ∑ y ∈ T, e x y := by
    rw [sum_congr rfl (fun Q h => aux Q (mem_powersetCard.mp h).1), sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl (count x hx)
  have hc : (T.card.choose q : ℝ) * q.choose 2 =
      T.card.choose 2 * ((T.card - 2).choose (q - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := T.card) hq
  have h1 : (0 : ℝ) < T.card.choose q := by exact_mod_cast Nat.choose_pos hL
  have h2 : (0 : ℝ) < T.card.choose 2 := by exact_mod_cast Nat.choose_pos (hq.trans hL)
  rw [total, card_powersetCard, ← twice_choose_two (show 1 ≤ q by omega),
    ← twice_choose_two (show 1 ≤ T.card by omega)]
  field_simp
  linear_combination -hc * (∑ x ∈ T, ∑ y ∈ T, e x y)

theorem log_factorial_le (q : ℕ) :
    Real.log (Nat.factorial q) ≤ (q : ℝ) * Real.log q := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos q)
  exact_mod_cast Nat.factorial_le_pow q

noncomputable def iterationError (d k : ℕ) (A : ℝ) : ℝ :=
  (2 * ((d : ℝ) - 1) * k * A + 2 * Real.log ↑(d^k : ℕ)) / (↑(d^k : ℕ) - 1)

theorem lemma4_pair_collision_average {α : Type} {d k : ℕ} {A H b : ℝ}
    {T : Finset α} {canonical : α → ℝ} {e : α → α → ℝ}
    {good : ℕ → Prop} {basisVal : ℕ → ℕ → ℤ} {J : ℕ → Finset α → ℕ → ℝ}
    (core : BakerIterationDeterminantInput d A H canonical T e good basisVal J)
    (diag : ∀ x, e x x = 0) (hk : 1 ≤ k) (hq : 2 ≤ d^k) (hL : d^k ≤ T.card)
    (hb : 0 ≤ b) (hH : 1 ≤ H) (hs : ∀ x ∈ T, canonical x ≤ b * H) :
    pairAvg T e ≤ (2 * b + iterationError d k A) * H := by
  let q := d^k
  have hq' : 1 < (q : ℝ) := by exact_mod_cast show 1 < q from hq
  have hp : 0 < (q : ℝ) * (q - 1 : ℝ) := by
    exact mul_pos (by linarith) (by linarith)
  have hc : 0 < ((T.powersetCard q).card : ℝ) := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos hL
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (∑ Q ∈ T.powersetCard q, ∑ x ∈ Q, ∑ y ∈ Q, e x y) /
        ((T.powersetCard q).card : ℝ) := by
      rw [powerset_pair_mean T e diag hq hL, pairAvg]
      ring
    _ ≤ 2 * ((q : ℝ) * (q - 1 : ℝ) * b * H + q * ((d : ℝ) - 1) * k * A * H +
        Real.log (Nat.factorial q)) := by
      apply (div_le_iff₀ hc).2
      rw [mul_comm, ← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro Q hQ
      obtain ⟨sub, card⟩ := mem_powersetCard.mp hQ
      exact (core k hk b hb Q sub card fun x hx => hs x (sub hx)).2
    _ ≤ _ := by
      have hlog := (log_factorial_le q).trans (le_mul_of_one_le_right
        (mul_nonneg (Nat.cast_nonneg q) (Real.log_nonneg hq'.le)) hH)
      have hn : (q : ℝ) - 1 ≠ 0 := by linarith
      unfold iterationError
      simp only [← show q = d^k from rfl]
      rw [mul_assoc (q : ℝ) _ ((2 * b + _) * H), ← mul_assoc _ (_ + _), mul_add ((q : ℝ) - 1),
        mul_div_cancel₀ _ hn]
      linarith only [hlog]
