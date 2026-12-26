module

public import GRHDeep.GapIndex
public import GRHPillars.PrimeEstimates

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open Finset Real

/-- Direct appeal to the sharp interval theorem. The factor 3 in the logarithm
absorbs the rounding of the interval length to an integer. -/
theorem primeGap_direct (hg : GRHPillars.PrimitiveGRH) (n : ℕ) :
    (primeGap n : ℝ) ≤
      10^19 * √(Nat.nth Nat.Prime n : ℝ) * log (3 * (Nat.nth Nat.Prime n : ℝ))^2 := by
  set p := Nat.nth Nat.Prime n
  have hp : 2 ≤ p := (nth_prime n).two_le
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs := one_le_sqrt.mpr (show (1 : ℝ) ≤ p by linarith)
  have hl := log_nonneg (show (1 : ℝ) ≤ p by linarith)
  have hlog : log (p : ℝ)^2 + 1 ≤ log (3 * (p : ℝ))^2 := by
    rw [log_mul (by norm_num) (by positivity)]
    nlinarith only [hl, log_three_gt_d9]
  have h0 : (4 : ℝ) ≤ 10^19 * √(p : ℝ) := by linarith only [hs]
  have he := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 10^19 * √(p : ℝ) by positivity)
  rcases lt_or_ge p 4 with h|h
  · have hb : (primeGap n : ℝ) ≤ p := by exact_mod_cast primeGap_le n
    have h4 : (p:ℝ) < 4 := by exact_mod_cast h
    linarith only [he, hb, h4, h0, show 0 ≤ 10^19 * √(p : ℝ) * log (p : ℝ)^2 by positivity]
  let B : ℝ := 10^19 * √(p : ℝ) * log (p : ℝ)^2
  obtain ⟨r, hr, hlo, hhi⟩ := GRHPillars.proved_prime_short_interval hg p ⌈B⌉₊ h (Nat.le_ceil B)
  have hb : primeGap n ≤ ⌈B⌉₊ := by
    have hn := (next_prime_le hr hlo).trans hhi
    change Nat.nth Nat.Prime (n + 1) - p ≤ ⌈B⌉₊
    omega
  have hi := Nat.ceil_lt_add_one (show 0 ≤ B by unfold B; positivity)
  have hc : (primeGap n : ℝ) < B + 1 := (Nat.cast_le.mpr hb).trans_lt hi
  unfold B at hc
  linarith only [hc, he, h0]

namespace Gap

/-- Integer layer decomposition of one squared gap up to a common upper cutoff. -/
theorem square_layers {d N : ℕ} (hd : d ≤ N) :
    (d : ℝ)^2 = ∑ h ∈ Icc 1 N, if (h : ℝ) ≤ d then 2 * (h : ℝ) - 1 else 0 := by
  have he : (Icc 1 N).filter (fun h : ℕ => (h : ℝ) ≤ d) = Icc 1 d := by
    ext h
    simp only [mem_filter, mem_Icc, Nat.cast_le]
    omega
  rw [← sum_filter, he]
  clear he hd N
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ d + 1), ← ih]
    push_cast
    ring

/-- Every last gap is counted in full, even if its right endpoint exceeds X. -/
theorem square_identity (X : ℝ) :
    (∑ n ∈ primeIndices X, (primeGap n : ℝ)^2) =
      ∑ h ∈ Icc 1 ⌊X⌋₊, ((longGaps X h).card : ℝ) * (2 * (h : ℝ) - 1) := by
  trans ∑ n ∈ primeIndices X, ∑ h ∈ Icc 1 ⌊X⌋₊,
      if (h : ℝ) ≤ primeGap n then 2 * (h : ℝ) - 1 else 0
  · exact sum_congr rfl fun n hn =>
      square_layers ((primeGap_le n).trans (Nat.le_floor (mem_primeIndices.mp hn)))
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem square_from_tail {X A : ℝ}
    (ht : ∀ H : ℝ, 1 ≤ H → ((longGaps X H).card : ℝ) * H^2 ≤ A) :
    (∑ n ∈ primeIndices X, (primeGap n : ℝ)^2) ≤ 2 * A * (harmonic ⌊X⌋₊ : ℝ) := by
  rw [square_identity, harmonic_eq_sum_Icc]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun h hh => ?_
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
  have h0 : (0 : ℝ) < h := zero_lt_one.trans_le h1
  calc
    _ ≤ ((longGaps X h).card : ℝ) * (2 * (h : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
    _ = 2 * (((longGaps X h).card : ℝ) * (h : ℝ)^2) * (h : ℝ)⁻¹ := by field_simp
    _ ≤ _ := by gcongr; exact ht h h1

theorem harmonic_bound {X : ℝ} (hX : 2 ≤ X) :
    (harmonic ⌊X⌋₊ : ℝ) ≤ log (3 * X) := by
  have hx : 0 < X := by linarith
  have hf : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr (by linarith)
  rw [log_mul (by norm_num) hx.ne']
  exact (harmonic_le_one_add_log _).trans
    (add_le_add (by linarith only [log_three_gt_d9]) (log_le_log (by positivity) (Nat.floor_le hx.le)))

end Gap

variable (tail : ∀ X H : ℝ, 2 ≤ X → 1 ≤ H →
  ((longGaps X H).card : ℝ) * H^2 ≤ 10^46 * X * log (3*X)^2)

include tail

/-- Taking a threshold equal to the gap under consideration recovers the pointwise bound. -/
theorem primeGap_le_of_tail (n : ℕ) :
    (primeGap n : ℝ) ≤
      10^23 * √(Nat.nth Nat.Prime n : ℝ) * log (3 * (Nat.nth Nat.Prime n : ℝ)) := by
  let X : ℝ := Nat.nth Nat.Prime n
  let H : ℝ := primeGap n
  have hx : 2 ≤ X := by unfold X; exact_mod_cast (nth_prime n).two_le
  have hx0 : 0 < X := by linarith
  have hl := log_pos (show 1 < 3 * X by linarith)
  have h1 : 1 ≤ H := by unfold H; exact_mod_cast primeGap_pos n
  have hm : n ∈ longGaps X H := mem_longGaps.mpr ⟨le_rfl, le_rfl⟩
  have hc : (1 : ℝ) ≤ (longGaps X H).card := by
    exact_mod_cast (card_pos.mpr ⟨n, hm⟩)
  change H ≤ 10^23 * √X * log (3 * X)
  apply le_of_sq_le_sq _ (by positivity)
  refine ((le_mul_of_one_le_left (sq_nonneg H) hc).trans (tail X H hx h1)).trans_eq ?_
  rw [mul_pow, mul_pow, sq_sqrt hx0.le, ← pow_mul]

/-- One extra logarithm is the cost of summing the reciprocal thresholds. -/
theorem primeGap_moment_of_tail (X : ℝ) (hX : 2 ≤ X) :
    (∑ n ∈ primeIndices X, (primeGap n : ℝ)^2) ≤ 2 * 10^46 * X * log (3*X)^3 := by
  refine (Gap.square_from_tail (fun H => tail X H hX)).trans ?_
  calc
    _ ≤ 2 * (10^46 * X * log (3*X)^2) * log (3*X) :=
      mul_le_mul_of_nonneg_left (Gap.harmonic_bound hX) (by positivity)
    _ = _ := by ring

end
end GRHDeep
