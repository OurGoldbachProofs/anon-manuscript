module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

/-- The Archimedean choice of the multiple works simultaneously for any
prescribed height threshold and any proposed positive gain. -/
lemma closeConsecutiveSquares {H c : ℝ} (hh : 0 < H) (hc : 0 < c) (B : ℝ) :
    ∃ n : ℕ, 1 < (n : ℝ) ∧ B ≤ (n : ℝ) ^ 2 * H ∧
      (n : ℝ) ^ 2 * H < ((n : ℝ) + 1) ^ 2 * H ∧
      ((n : ℝ) + 1) ^ 2 * H < (1 + c) * ((n : ℝ) ^ 2 * H) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (B / H) (3 / c)))
  obtain ⟨one, high, close⟩ := (show 1 < (n : ℝ) ∧ B / H < n ∧ 3 / c < n by
    simpa only [max_lt_iff] using hn)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans one
  refine ⟨n, one, ?_, ?_, ?_⟩
  · apply ((div_lt_iff₀ hh).mp high).le.trans
    exact mul_le_mul_of_nonneg_right (by nlinarith only [one]) hh.le
  · exact mul_lt_mul_of_pos_right (by nlinarith only [hn']) hh
  · rw [← mul_assoc]
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp close) hn'
    exact mul_lt_mul_of_pos_right (by linarith only [one, h]) hh

/-- Apply the square law to a positive-height point. No separation of
successive multiples by a fixed height ratio is possible in genus one. -/
theorem ellipticGapWall {G : Type*} [AddCommGroup G] (P : G) (h : G → ℝ)
    (positive : 0 < h P) (square : ∀ n : ℕ, h (n • P) = (n : ℝ) ^ 2 * h P)
    {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ n • P ≠ (n + 1) • P ∧ B ≤ h (n • P) ∧
      h (n • P) < h ((n + 1) • P) ∧ h ((n + 1) • P) < (1 + c) * h (n • P) := by
  obtain ⟨n, hn, hb, ht, hs⟩ := closeConsecutiveSquares positive hc B
  have ord : h (n • P) < h ((n + 1) • P) := by
    simpa only [square, Nat.cast_add, Nat.cast_one] using ht
  refine ⟨n, ?_, fun he => (ne_of_lt ord) (congrArg h he), ?_, ord, ?_⟩
  · exact_mod_cast zero_lt_one.trans hn
  · rwa [square]
  · simpa only [square, Nat.cast_add, Nat.cast_one] using hs

/-- A lower pairing bound already holds on arbitrarily high adjacent
points of a single positive ray, even with zero additive error. -/
theorem pairingDirectionWall {g : ℕ} (hg : 2 ≤ g) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ B ≤ x ^ 2 ∧ x ^ 2 < y ^ 2 ∧
      y ^ 2 < (1 + c) * x ^ 2 ∧ (x ^ 2 + y ^ 2) / (2 * g) ≤ x * y := by
  obtain ⟨n, hn, hb, ht, hs⟩ := closeConsecutiveSquares zero_lt_one hc B
  simp only [mul_one] at hb ht hs
  have pos := zero_lt_one.trans hn
  refine ⟨n, n + 1, pos, lt_add_one _, hb, ht, hs, ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have dg : (4 : ℝ) ≤ 2 * g := by linarith only [hg']
  apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 4) dg).trans
  nlinarith only [hn]


#print axioms closeConsecutiveSquares
#print axioms ellipticGapWall
#print axioms pairingDirectionWall

end EffectiveMordellLangAndChabauty
