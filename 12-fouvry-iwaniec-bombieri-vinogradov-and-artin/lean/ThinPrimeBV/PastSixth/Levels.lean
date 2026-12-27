import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.PastSixth.Levels

/-- The exponent b measures the short norm, not the length of a vector. -/
structure Window (t b r : ℚ) : Prop where
  proper : 0 < r ∧ r < t
  length : b + r < 1/2
  square : 2*t - r < (1-b)/2
  directions : r < b
  base : 3*r/2 < b ∨ r < 1/6
  residual : b + 2*t - r < 1/2 ∨ 3*t - 3*r/2 < b

theorem uniform_cover (t b : ℚ) (ht : t < 1/6) (hb : b ≤ 1/3) :
    b+t < 1/2 ∧
    (b+2*t < 1/2 ∨ (t < b ∧ b ≤ 3*t/2 ∧ 3*t < 1/2) ∨ 3*t/2 < b) := by
  constructor
  · linarith
  rcases lt_or_ge (b+2*t) (1/2) with h | h
  · exact Or.inl h
  right
  rcases lt_or_ge (3*t/2) b with g | g
  · exact Or.inr g
  exact Or.inl ⟨by linarith, g, by linarith⟩

theorem angular_cut (t : ℚ) (ht : t < 1/4) :
    ∃ a : ℚ, 0 < a ∧ 3*t + a < 1 ∧ 2*t + (1+a)/2 < 1 := by
  refine ⟨min (1-3*t) (1-4*t) / 2, ?_, ?_, ?_⟩
  · exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  · linarith [min_le_left (1-3*t) (1-4*t)]
  · linarith [min_le_right (1-3*t) (1-4*t)]

theorem gram_cut (t : ℚ) (ht : t < 1/5) :
    ∃ d : ℚ, 0 < d ∧ d < 1/3 ∧ 1/2+3*d+5*t/4 < 3/4 := by
  refine ⟨min ((1-5*t)/24) (1/6), lt_min (by linarith) (by norm_num), ?_, ?_⟩
  · linarith [min_le_right ((1-5*t)/24) (1/6)]
  · linarith [min_le_left ((1-5*t)/24) (1/6)]

theorem fixed_split {t b : ℚ} (hl : 1/6 ≤ t) (ht : t < 7/40)
    (hb : b ≤ 1/3) : b+2*t < 1/2 ∨ Window t b (3/20) := by
  rcases lt_or_ge (3/20) b with h | h
  · right
    refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith, h,
      Or.inr (by norm_num), ?_⟩
    rcases le_or_gt b (3/10) with e | e
    · exact Or.inl (by linarith)
    exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem fixed_barrier {t r : ℚ} (h : r + 2*t < 1/2)
    (h' : 3*t - 3*r/2 < 1/2 - 2*t + r) : t < 7/40 := by
  linarith

/-- Separate choices are permitted when every split of the level is available. -/
theorem adaptive_split {t b : ℚ} (hl : 1/6 ≤ t) (ht : t < 7/36)
    (hp : 0 < b) (hb : b ≤ 1/3) : ∃ r, Window t b r ∧ 3*r/2 < b := by
  let u := min t (min ((1:ℚ)/2-b) (2*b/3))
  have ut : u ≤ t := min_le_left _ _
  have ub : u ≤ 1/2-b := (min_le_right _ _).trans (min_le_left _ _)
  have ud : u ≤ 2*b/3 := (min_le_right _ _).trans (min_le_right _ _)
  have up : 0 < u := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  rcases le_or_gt b (3/10) with small | large
  · have m : max 0 (b+2*t-1/2) < u :=
      max_lt up (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    obtain ⟨r,hr,ru⟩ := exists_between m
    have h := (max_lt_iff.mp hr)
    exact ⟨r, ⟨⟨h.1, by linarith⟩, by linarith, by linarith [h.2], by linarith,
      Or.inl (by linarith), Or.inl (by linarith [h.2])⟩, by linarith⟩
  have m : max 0 (2*t-2*b/3) < u :=
    max_lt up (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨r,hr,ru⟩ := exists_between m
  have h := max_lt_iff.mp hr
  exact ⟨r, ⟨⟨h.1, by linarith⟩, by linarith, by linarith [h.2], by linarith,
    Or.inl (by linarith), Or.inr (by linarith [h.2])⟩, by linarith⟩

theorem adaptive_barrier {t r : ℚ} (h : Window t (1/3) r) : t < 7/36 := by
  rcases h.residual with h' | h' <;> linarith [h.length]

theorem original_splice {t s b : ℚ} (hs : 0 < s)
    (hK : b+t < 1/2) (hC : 2*t+s < b) : t < 1/6 := by
  linarith

theorem determinant_cost (n t b : ℚ) (hn : 0 < n)
    (h : (2*n+1)*t+n*(b-1/2) < 0) (hb : t ≤ b) (ht : 0 ≤ t) :
    3*t < 1/2 := by
  apply lt_of_mul_lt_mul_left _ hn.le
  nlinarith only [h, ht, mul_le_mul_of_nonneg_left hb hn.le]

end ThinPrimeBV.PastSixth.Levels
