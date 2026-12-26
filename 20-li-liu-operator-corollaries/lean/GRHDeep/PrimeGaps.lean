module

public import GRHDeep.EmptyWindows
public import GRHDeep.GapMoments

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

namespace Gap
open Real
variable {X H : ℝ}

def strip (H : ℝ) (n : ℕ) :=
  Ioc (Nat.nth Nat.Prime n : ℝ) ((Nat.nth Nat.Prime n : ℝ) + H/4)

lemma strip_right {n : ℕ} (hn : n ∈ longGaps X H) (hp : 0 < H) {x : ℝ}
    (hx : x ∈ strip H n) : x + H/4 < Nat.nth Nat.Prime (n+1) := by
  have hd := (mem_longGaps.mp hn).2
  rw [primeGap_cast] at hd
  linarith [hx.2]

lemma strips_disjoint (X : ℝ) (hp : 0 < H) :
    (↑(longGaps X H) : Set ℕ).PairwiseDisjoint (strip H) := by
  have hsep {i j : ℕ} (hi : i ∈ longGaps X H) (hij : i < j) :
      Disjoint (strip H i) (strip H j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h : (Nat.nth Nat.Prime (i+1) : ℝ) ≤ Nat.nth Nat.Prime j :=
      Nat.cast_le.mpr ((Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hij)
    linarith [hy.1, strip_right hi hp hx]
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hsep hi h
  · exact (hsep hj h).symm

lemma strips_in_windows (hp : 0 < H) :
    (⋃ n ∈ longGaps X H, strip H n) ⊆ emptyWindows (H/4) (2*X) (H/4) := by
  apply Set.iUnion₂_subset
  intro n hn x hx
  obtain ⟨hl,hd⟩ := mem_longGaps.mp hn
  have he := hd.trans (Nat.cast_le.mpr (primeGap_le n))
  refine ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
  rintro ⟨p,hr,h₁,h₂⟩
  have h := next_prime_le hr (Nat.cast_lt.mp (hx.1.trans h₁))
  exact (not_lt_of_ge (Nat.cast_le.mpr h : (Nat.nth Nat.Prime (n+1) : ℝ) ≤ p))
    (h₂.trans_lt (strip_right hn hp hx))

lemma strips_measure (X : ℝ) (hp : 0 < H) :
    ((longGaps X H).card : ℝ) * (H/4) ≤
      volume.real (emptyWindows (H/4) (2*X) (H/4)) := by
  have hf : volume (emptyWindows (H/4) (2*X) (H/4)) ≠ ⊤ :=
    ne_of_lt ((measure_mono (show emptyWindows (H/4) (2*X) (H/4) ⊆ Icc (H/4) (2*X)
      from fun _ hx => hx.1)).trans_lt measure_Icc_lt_top)
  refine le_trans ?_ (measureReal_mono (strips_in_windows hp) hf)
  rw [measureReal_biUnion_finset (strips_disjoint X hp) (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_Ioc_lt_top.ne), ← nsmul_eq_mul, ← Finset.sum_const]
  apply le_of_eq
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [strip, volume_real_Ioc_of_le (by linarith), add_sub_cancel_left]

end Gap

open Real Local

/-- A tail estimate for the gaps starting at p ≤ X, with no cutoff on the next prime. -/
theorem prime_gap_tail (hg : PrimitiveGRH) (X H : ℝ) (hX : 2 ≤ X) (hH : 1 ≤ H) :
    ((longGaps X H).card : ℝ) * H^2 ≤ 10^46 * X * log (3*X)^2 := by
  have hx : 0 < X := by linarith
  have hp : 0 < H := by linarith
  have hl : 1 ≤ log (3*X) := one_le_log (by linarith)
  by_cases hb : H ≤ 16
  · have hc : (longGaps X H).card ≤ ⌊X⌋₊+1 :=
      (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans_eq
        (Finset.card_range _))
    have hcard : ((longGaps X H).card : ℝ) ≤ 2*X := by
      have he : ((longGaps X H).card : ℝ) ≤ (⌊X⌋₊:ℝ)+1 := by exact_mod_cast hc
      linarith [Nat.floor_le hx.le]
    have hu := mul_le_mul hcard (pow_le_pow_left₀ hp.le hb 2) (sq_nonneg _) (by positivity)
    have hs : 1 ≤ log (3*X)^2 := one_le_pow₀ hl
    linarith only [hu,hx,mul_le_mul_of_nonneg_left hs hx.le]
  by_cases he : (longGaps X H).Nonempty
  · obtain ⟨n,hn⟩ := he
    obtain ⟨hm,hd⟩ := mem_longGaps.mp hn
    have hu := hd.trans ((Nat.cast_le.mpr (primeGap_le n)).trans hm)
    have hy : H/4 ≤ 2*X := by linarith
    have hw := ((mul_le_mul_of_nonneg_right (Gap.strips_measure X hp)
      (sq_nonneg (H/4))).trans (empty_energy (by positivity) hy (by positivity))).trans
        (global_energy hg (H/4) (by linarith) _ hy)
    have hlog : log (3*(2*X)) ≤ 2*log (3*X) := by
      rw [show 3*(2*X) = 2*(3*X) by ring,log_mul (by norm_num) (by positivity)]
      linarith [log_two_lt_d9]
    have hh := pow_le_pow_left₀ (log_nonneg (by linarith : 1 ≤ 3*(2*X))) hlog 2
    apply le_of_mul_le_mul_right _ hp
    linarith only [hw,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H*X),
      show 0 ≤ H*X*log (3*X)^2 by positivity]
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero, zero_mul]
  positivity

theorem prime_gap (hg : PrimitiveGRH) (n : ℕ) :
    (primeGap n : ℝ) ≤
      10^23 * √(Nat.nth Nat.Prime n : ℝ) * log (3 * (Nat.nth Nat.Prime n : ℝ)) :=
  primeGap_le_of_tail (prime_gap_tail hg) n

theorem prime_gap_second_moment (hg : PrimitiveGRH) (X : ℝ) (hX : 2 ≤ X) :
    (∑ n ∈ primeIndices X, (primeGap n : ℝ)^2) ≤ 2 * 10^46 * X * log (3*X)^3 :=
  primeGap_moment_of_tail (prime_gap_tail hg) X hX

end
end GRHDeep
