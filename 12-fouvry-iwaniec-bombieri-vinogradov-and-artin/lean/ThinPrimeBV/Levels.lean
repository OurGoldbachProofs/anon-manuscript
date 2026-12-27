import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.Levels

/-- Exponents of a modulus, the short norm, and the product of lengths. -/
structure Scales (t b z : ℚ) : Prop where
  positive : 0 < b
  line : t + 2*b < z
  overlap : 2*t + b < z
  differences : 3*t < z

theorem third_split (t b : ℚ) (ht : t < 1/6) (hb : 0 < b) (h : b ≤ 1/6) :
    Scales t b (1/2) := by
  exact ⟨hb, by linarith, by linarith, by linarith⟩

theorem strict_level_iff (t : ℚ) :
    (∃ δ : ℚ, 0 < δ ∧ 1/2 + 3*δ + 3*t < 1) ↔ t < 1/6 := by
  constructor
  · rintro ⟨δ, hp, hd⟩
    linarith
  · intro h
    exact ⟨(1/6-t)/2, by linarith, by linarith⟩

theorem old_projection (t : ℚ) :
    (∃ s : ℚ, 4*t-1/2 < s ∧ s < 1/2-3*t) ↔ t < 1/7 := by
  constructor
  · rintro ⟨s, h, g⟩
    linarith
  · intro h
    exact ⟨1/14, by linarith, by linarith⟩

theorem splice (t s : ℚ) (lo : 1/8 ≤ t) (a : 4*t - 1/2 < s)
    (b : s < 1/2 - 3*t) :
    0 < s ∧ s < t ∧ t - s < 1/8 ∧ t + 3*s < 1/2 ∧
    ∃ u v : ℚ, 0 < v ∧ 1/2 + t - s < u ∧ u + v + 3*t < 1 ∧
      t + s < u/2 ∧ t + s/2 < 1/4 - t/2 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    (1/2+t-s+1-3*t)/2, (s+1/2-4*t)/4, ?_⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem unfactored (t : ℚ) : 3*t/2 < 1/4-t/2 ↔ t < 1/8 := by
  constructor <;> intro h <;> linarith

theorem free_atom (a b d t : ℚ) (h : 1 ≤ a+b+6*d) (hab : b ≤ a)
    (hd : 1/2+3*d+3*t < 1) : 3*t < a ∧ 1-a+3*t < 1 := by
  constructor <;> linarith

theorem least_of_three (a b c : ℚ) (h : a+b+c ≤ 1)
    (ab : a ≤ b) (ac : a ≤ c) : a ≤ 1/3 := by
  linarith

theorem rank_three_gap (t b z : ℚ) (h : Scales t b z) :
    2*b - (z-t-2*b) < 2*(2*b-t) := by
  linarith [h.differences]

theorem center_bounds (t b z d h : ℚ) (s : Scales t b z)
    (hd : d ≤ 2*t-2*b) (hh : h ≤ t) :
    2*(t-(z-b)-d)+3*(d+h)-h < 0 ∧
    t-(z-b)-d+2*(d+h)-(d+b-t)-h < 0 := by
  constructor <;> linarith [s.differences]

theorem image_bounds (t b z : ℚ) (s : Scales t b z) (hb : 2*b ≤ t) :
    2*(t+b-z)+3*t < 0 ∧ 2*t+2*b-z < 0 ∧ 3*t-b-z < 0 := by
  exact ⟨by linarith [s.differences], by linarith [s.differences],
    by linarith [s.differences, s.positive]⟩

theorem quartic_window (t : ℚ) :
    (∃ n : ℚ, 1/4+2*t < n ∧ n < 1/2-2*t) ↔ t < 1/16 := by
  constructor
  · rintro ⟨n,h,k⟩
    linarith
  · intro h
    exact ⟨3/8,by linarith,by linarith⟩

theorem cubic_dual (u v t s : ℚ) (h₁ : 1/3+2*t+s ≤ u)
    (h₂ : u+v+3*t/2+s ≤ 2/3) (h₃ : 1/3 ≤ v) : s ≤ -7*t/4 := by
  linarith

theorem cubic_attainment (t : ℚ) :
    ∃ u v s : ℚ, 1/3+2*t+s = u ∧ u+v+3*t/2+s = 2/3 ∧ v = 1/3 ∧
      s = -7*t/4 := by
  refine ⟨1/3+t/4,1/3,-7*t/4,?_⟩
  exact ⟨by ring,by ring,rfl,rfl⟩

theorem quartic_saving (t d : ℚ) (h : d+3*t/4 < 1/2)
    (g : d+5*t/4 < 5/8) :
    1/4+d+t-t/4 < 3/4 ∧ 1/4+d+t+t/4-1/8 < 3/4 := by
  constructor <;> linarith

theorem cubic_saving (t d : ℚ) (ht : 0 < t)
    (h : d+(3/2-1/1100)*t < 2/3) :
    d+3*t/2-(3/50)*t/64 < 2/3 ∧ 1/3 + d/2 + t/2 < 2/3 := by
  constructor <;> linarith

theorem cube_lengths :
    (3/50 : ℚ) + 5*(47/250) = 1 ∧
    (3/50 : ℚ) + 47/250 < 249/1000 ∧
    (3/50 : ℚ)/64 > 1/1100 ∧ (3/50 : ℚ)/2 > 1/1100 := by
  norm_num

theorem strict_improvements :
    (5/32 : ℚ) < 1/6 ∧ (1/7 : ℚ) < 5/32 ∧
    (9/32 : ℚ) + 3/4*(1/4) < 1/2 ∧
    (9/32 : ℚ) + 5/4*(1/4) < 5/8 ∧
    (9/32 : ℚ) + 1/4 > 1/2 ∧
    (9/32 : ℚ) + 3*(1/4) > 3/4 := by
  norm_num

theorem final_cube_lengths :
    (3/50 : ℚ)/64 = 3/3200 ∧
    (3/50 : ℚ) + 47/250 + 2/20000 < 249/1000-3/4000 ∧
    (3/3200 : ℚ) < (3/2)*(3/4000) ∧
    1 + (1/2 : ℚ) - 2*(1-249/1000) = -1/500 := by norm_num

theorem final_cubic (t d : ℚ) (ht : 0 < t)
    (h : d+(3/2-3/3200)*t < 2/3) :
    d + 3*t/2 - (3/50)*t/64 < 2/3 ∧
    d + 3*t/2 - (3/2)*(3/4000)*t < 2/3 ∧
    1/3 + d/2 + t/2 < 2/3 ∧ 2/3 - t/500 < 2/3 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem residual_gap (u v t s : ℚ) (h₁ : 1/3+2*t+s ≤ u)
    (h₂ : u+v+(3/2-3/3200)*t+s ≤ 2/3) (h₃ : 1/3 ≤ v) :
    s ≤ -(7/4-3/6400)*t := by
  linarith

theorem concentration (t b n : ℚ) (hb : 2*b ≤ t)
    (hn : 0 < n) (h : t < n*(1/2-3*t)) :
    (2*n+1)*t+n*(2*b-1/2) < 0 := by
  nlinarith only [h, mul_le_mul_of_nonneg_left hb hn.le]

theorem small_shifts (m : ℚ) (hm : 2 ≤ m) :
    2*m < 3/5+16*m*(18/100) ∧
    7/10+16*m*(21/100) < 4*m ∧ 7/10 < (2 : ℚ) := by
  exact ⟨by linarith, by linarith, by norm_num⟩

theorem residual_end (t : ℚ) (ht : 0 ≤ t) :
    (7/4-3/6400)*t ≥ 0 := by positivity

end ThinPrimeBV.Levels
