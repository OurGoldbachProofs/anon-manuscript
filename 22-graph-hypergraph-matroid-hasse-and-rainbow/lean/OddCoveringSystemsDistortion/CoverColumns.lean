import Mathlib
import OddCoveringSystemsDistortion.CoverProcess

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- One arbitrary class for every divisor of the old period. -/
def tally (t : List Stage) (a : ℕ → ℕ) (x : ℕ) : ℚ :=
  ∑ m ∈ (sizeQ t).divisors, mark m (a m) x

def column (s : Stage) (t : List Stage) (i : ℕ) (a : ℕ → ℕ) (x : ℕ) : ℚ :=
  ∑ m ∈ (sizeQ t).divisors, mark (m * s.1 ^ i) (a m) x

def capR (s : Stage) (i : ℕ) : ℚ :=
  if i = 0 then 1 else 1 / (1 - s.2.2) * (1 / (s.1 : ℚ) ^ i)

variable {s : Stage} {t : List Stage} {L : List Class} {i j m n : ℕ}

theorem split_divisor (hv : Valid (s :: t)) (hd : m ∣ sizeQ (s :: t)) :
    ∃ i ≤ s.2.1, ∃ k ∈ (sizeQ t).divisors, k * s.1 ^ i = m := by
  obtain ⟨hp, _, _, _, hc, _⟩ := valid_cons.mp hv
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right m (s.1 ^ s.2.1))
  refine ⟨i,hi, Nat.gcd m (sizeQ t), Nat.mem_divisors.mpr
    ⟨Nat.gcd_dvd_right _ _, (sizeQ_pos (valid_tail hv)).ne'⟩, ?_⟩
  rw [← he]
  exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc.symm).mpr hd

theorem tally_nonneg (t : List Stage) (a : ℕ → ℕ) (x : ℕ) : 0 ≤ tally t a x :=
  Finset.sum_nonneg fun _ _ => (mark_bounds _ _ _).1

theorem column_nonneg (s : Stage) (t : List Stage) (i : ℕ) (a : ℕ → ℕ) (x : ℕ) :
    0 ≤ column s t i a x := Finset.sum_nonneg fun _ _ => (mark_bounds _ _ _).1

theorem tally_expand (hv : Valid (s :: t)) (a : ℕ → ℕ) (x : ℕ) :
    tally (s :: t) a x ≤ ∑ i ∈ Finset.range (s.2.1 + 1),
      column s t i (fun m => a (m * s.1 ^ i)) x := by
  let S := Finset.range (s.2.1 + 1) ×ˢ (sizeQ t).divisors
  let g := fun z : ℕ × ℕ => z.2 * s.1 ^ z.1
  have sub : (sizeQ (s :: t)).divisors ⊆ S.image g := by
    intro m hm
    obtain ⟨i,hi,k,hk,he⟩ := split_divisor hv (Nat.mem_divisors.mp hm).1
    exact Finset.mem_image.mpr ⟨(i,k), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi),hk⟩, he⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun m => mark m (a m) x) sub (fun _ _ _ => (mark_bounds _ _ _).1)).trans
  apply (Finset.sum_image_le_of_nonneg (fun _ _ => (mark_bounds _ _ _).1)).trans
  rw [Finset.sum_product]
  exact le_rfl

theorem divisor_coprime (hv : Valid (s :: t)) (hi : i ≤ s.2.1) :
    Nat.Coprime (s.1 ^ i) (sizeQ t) :=
  (valid_cons.mp hv).2.2.2.2.1.of_dvd_left (pow_dvd_pow _ hi)

theorem capR_nonneg (hv : Valid (s :: t)) (i : ℕ) : 0 ≤ capR s i := by
  have h : 0 < 1 - s.2.2 := by linarith [(valid_cons.mp hv).2.2.2.1]
  unfold capR
  split <;> positivity

theorem weighted_mark (L : List Class) (hv : Valid (s :: t)) (hi : i ≤ s.2.1)
    (a x : ℕ) : meanR (s.1 ^ s.2.1) (fun y =>
      weight L s t x y * mark (s.1 ^ i) a (x + sizeQ t * y)) ≤ capR s i := by
  by_cases hz : i = 0
  · subst i
    simp only [capR, ↓reduceIte]
    apply le_trans _ (weight_total L hv x).le
    exact mean_mono fun y _ => mul_le_of_le_one_right
      (weight_nonneg L hv x y) (mark_bounds _ _ _).2
  · rw [capR, ite_eq_right hz]
    apply le_trans (mean_mono (g := fun y =>
      1 / (1 - s.2.2) * mark (s.1 ^ i) a (x + sizeQ t * y))
      (fun y _ => mul_le_mul_of_nonneg_right (weight_le L hv x y) (mark_bounds _ _ _).1))
    rw [mean_mul]
    have h : 0 < 1 - s.2.2 := by linarith [(valid_cons.mp hv).2.2.2.1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Nat.cast_pow] using mean_mark (block_pos hv) (pow_dvd_pow _ hi)
      (divisor_coprime hv hi) a x

theorem mark_old_le (hm : m ∣ sizeQ t) (i a x y : ℕ) :
    mark (m * s.1 ^ i) a (x + sizeQ t * y) ≤ mark m a x := by
  exact (mark_down (Nat.dvd_mul_right m (s.1 ^ i))).trans_eq (mark_lift hm _ _ _)

theorem mark_prod_le (hm : m ∣ sizeQ t) (hn : n ∣ sizeQ t) (i j a b x y : ℕ) :
    mark (m * s.1 ^ i) a (x + sizeQ t * y) * mark (n * s.1 ^ j) b (x + sizeQ t * y) ≤
    (mark m a x * mark n b x) *
      mark (s.1 ^ max i j) (if j ≤ i then a else b) (x + sizeQ t * y) := by
  have h₁ := mark_old_le (s := s) hm i a x y
  have h₂ := mark_old_le (s := s) hn j b x y
  by_cases ha : Nat.ModEq m x a
  · rw [mark_eq_one ha, one_mul]
    by_cases hb : Nat.ModEq n x b
    · rw [mark_eq_one hb, one_mul]
      split
      · rename_i h
        rw [max_eq_left h]
        exact (mul_le_of_le_one_right (mark_bounds _ _ _).1 (mark_bounds _ _ _).2).trans
          (mark_down (Nat.dvd_mul_left _ _))
      · rename_i h
        rw [max_eq_right (le_of_not_ge h)]
        exact (mul_le_of_le_one_left (mark_bounds _ _ _).1 (mark_bounds _ _ _).2).trans
          (mark_down (Nat.dvd_mul_left _ _))
    · rw [mark_eq_zero hb] at h₂ ⊢
      rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mark_bounds _ _ _).1 h₂
  · rw [mark_eq_zero ha] at h₁ ⊢
    rw [zero_mul, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg h₁ (mark_bounds _ _ _).1

theorem pair_step (L : List Class) (hv : Valid (s :: t))
    (hi : i ≤ s.2.1) (hj : j ≤ s.2.1) (hm : m ∣ sizeQ t) (hn : n ∣ sizeQ t)
    (a b x : ℕ) :
    meanR (s.1 ^ s.2.1) (fun y => weight L s t x y *
      (mark (m * s.1 ^ i) a (x + sizeQ t * y) * mark (n * s.1 ^ j) b (x + sizeQ t * y))) ≤
    capR s (max i j) * (mark m a x * mark n b x) := by
  let u := mark m a x * mark n b x
  have hu : 0 ≤ u := mul_nonneg (mark_bounds _ _ _).1 (mark_bounds _ _ _).1
  let z := fun y => mark (s.1 ^ max i j) (if j ≤ i then a else b) (x + sizeQ t * y)
  apply le_trans (b := meanR (s.1 ^ s.2.1) (fun y => u * (weight L s t x y * z y)))
  · apply mean_mono
    intro y _
    rw [mul_left_comm u]
    exact mul_le_mul_of_nonneg_left (mark_prod_le hm hn i j a b x y) (weight_nonneg L hv _ _)
  · rw [mean_mul, mul_comm (capR _ _)]
    exact mul_le_mul_of_nonneg_left (weighted_mark L hv (max_le hi hj) _ x) hu

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.split_divisor
#print axioms OddCoveringSystemsDistortion.tally_nonneg
#print axioms OddCoveringSystemsDistortion.column_nonneg
#print axioms OddCoveringSystemsDistortion.tally_expand
#print axioms OddCoveringSystemsDistortion.divisor_coprime
#print axioms OddCoveringSystemsDistortion.capR_nonneg
#print axioms OddCoveringSystemsDistortion.weighted_mark
#print axioms OddCoveringSystemsDistortion.mark_old_le
#print axioms OddCoveringSystemsDistortion.mark_prod_le
#print axioms OddCoveringSystemsDistortion.pair_step
