import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

noncomputable def smoothMass (N k : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Nat.smoothNumbersUpTo N k, (n : ℝ) ^ (-s)

theorem smooth_cover (N k : ℕ) :
    Nat.smoothNumbersUpTo N (k+1) ⊆ Nat.smoothNumbersUpTo N k ∪
      (Nat.smoothNumbersUpTo N (k+1)).image (k * ·) := by
  intro n hn
  obtain ⟨hnN, hs⟩ := Nat.mem_smoothNumbersUpTo.mp hn
  rw [Finset.mem_union]
  by_cases hk : k ∣ n
  · obtain ⟨a, rfl⟩ := hk
    have hz := Nat.ne_zero_of_mem_smoothNumbers hs
    exact Or.inr (Finset.mem_image.mpr ⟨a, Nat.mem_smoothNumbersUpTo.mpr
      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (dvd_mul_left a k)).trans hnN,
        Nat.mem_smoothNumbers_of_dvd hs (dvd_mul_left a k)⟩, rfl⟩)
  · refine Or.inl (Nat.mem_smoothNumbersUpTo.mpr ⟨hnN, Nat.mem_smoothNumbers'.mpr ?_⟩)
    intro p hp hd
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp hs p hp hd))
      (fun e => hk (e ▸ hd))

theorem smooth_step (N k : ℕ) (hk : k.Prime) (s : ℝ) :
    smoothMass N (k+1) s * (1 - (k : ℝ) ^ (-s)) ≤ smoothMass N k s := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ) ^ (-s))
    (smooth_cover N k) (by intros; positivity)
  have t := Finset.sum_union_inter (s₁ := Nat.smoothNumbersUpTo N k)
    (s₂ := (Nat.smoothNumbersUpTo N (k+1)).image (k * ·)) (f := fun n : ℕ => (n : ℝ) ^ (-s))
  have hi : 0 ≤ ∑ n ∈ Nat.smoothNumbersUpTo N k ∩
      (Nat.smoothNumbersUpTo N (k+1)).image (k * ·), (n : ℝ) ^ (-s) :=
    Finset.sum_nonneg (by intros; positivity)
  rw [Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hk.pos e)] at t
  simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg _),
    ← Finset.mul_sum] at t
  unfold smoothMass
  linarith only [t, h, hi]

theorem euler_upper (N k : ℕ) {s : ℝ} (hs : 0 < s) :
    smoothMass N k s ≤ ∏ p ∈ k.primesBelow, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  induction k with
  | zero =>
    have sub : Nat.smoothNumbersUpTo N 0 ⊆ {1} := by
      intro n hn
      simpa [Nat.smoothNumbers_zero] using (Nat.mem_smoothNumbersUpTo.mp hn).2
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n : ℝ) ^ (-s))
      sub (by intros; positivity)
    simpa [smoothMass] using this
  | succ k ih =>
    rw [Nat.primesBelow_succ]
    split_ifs with hk
    · rw [Finset.prod_insert (by simp [Nat.mem_primesBelow]), inv_mul_eq_div]
      have hk1 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
      exact (le_div_iff₀ (sub_pos.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg hk1 (neg_neg_of_pos hs)))).mpr
          ((smooth_step N k hk s).trans ih)
    · have eq : Nat.smoothNumbersUpTo N (k+1) = Nat.smoothNumbersUpTo N k := by
        ext
        simp only [Nat.mem_smoothNumbersUpTo, Nat.smoothNumbers_succ hk]
      unfold smoothMass
      rw [eq]
      exact ih

noncomputable def smoothCount (x y : ℝ) : ℕ :=
  (Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊+1)).card

theorem rankin {x y s : ℝ} (hx : 1 ≤ x) (hs : 0 < s) :
    (smoothCount x y : ℝ) ≤ x ^ s *
      ∏ p ∈ (⌊y⌋₊+1).primesBelow, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  have hx0 : 0 < x := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (euler_upper ⌊x⌋₊ (⌊y⌋₊+1) hs) (Real.rpow_pos_of_pos hx0 s).le)
  rw [smoothCount, smoothMass, Finset.mul_sum]
  rw [← mul_one ((↑(Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊+1)).card) : ℝ), ← nsmul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro n hn
  obtain ⟨h, h'⟩ := Nat.mem_smoothNumbersUpTo.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers h')
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn0 _)]
  exact Real.rpow_le_rpow hn0.le ((Nat.cast_le.mpr h).trans (Nat.floor_le hx0.le)) hs.le

theorem saddle_support {a b : ℝ} (ha : a < 1) (hb : b < 1) (h : 0 < a) (k : ℝ)
    (hk : b = a * Real.exp k) :
    a * k / (1-a) ≤ Real.log (1-a) - Real.log (1-b) := by
  have u := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hb) (sub_pos.mpr ha))
  rw [Real.log_div (by linarith) (by linarith)] at u
  have v := mul_le_mul_of_nonneg_left (Real.add_one_le_exp k) h.le
  rw [← hk] at v
  have w : a*k/(1-a) ≤ 1-(1-b)/(1-a) := by
    field_simp
    linarith
  linarith

end EffectiveCharacterSumsAndLinnik
