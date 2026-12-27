import Mathlib
import OddCoveringSystemsDistortion.CoverWallTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- Two line segments. A root of the hinge in the interior gives a third test. -/
theorem wall_affine (d s a l v z c : ℝ)
    (hd : 0 < d) (hl : 1 ≤ c) (hu : c ≤ 2)
    (h₁ : d*z ≤ a*1000000 + (d-s)*l + v)
    (h₂ : d*z ≤ max 0 (2*a-d)*1000000 + (d-2*s)*l + 2*v)
    (hk : 2*a < d → (d-a)*z ≤ (d-a-s)*l + v) :
    d*z ≤ max 0 (d+c*(a-d))*1000000 + (d-c*s)*l + c*v := by
  rcases le_or_gt d (2*a) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h)] at h₂
    have ha := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu)
    have hb := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl)
    linarith only [ha,hb,le_max_right (0 : ℝ) (d+c*(a-d))]
  · have hp : 0 < d-a := by linarith only [hd,h]
    have hmid := mul_le_mul_of_nonneg_left (hk h) hd.le
    rw [max_eq_left (sub_nonpos.mpr h.le)] at h₂
    rcases le_total 0 (d+c*(a-d)) with hw | hw
    · rw [max_eq_right hw]
      rcases le_total 0 ((a-d)*1000000-s*l+v) with hs | hs
      · linarith only [h₁, mul_nonneg (sub_nonneg.mpr hl) hs]
      · apply le_of_mul_le_mul_left _ hp
        linarith only [hmid, mul_nonpos_of_nonneg_of_nonpos hw hs]
    · rw [max_eq_left hw]
      rcases le_total 0 (v-s*l) with hs | hs
      · apply le_of_mul_le_mul_left _ hp
        linarith only [hmid, mul_nonpos_of_nonpos_of_nonneg hw hs]
      · linarith only [h₂, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hs]

theorem scaled_floor {x y z : ℕ} (h : z ≤ x / y) : (y : ℝ) * z ≤ x := by
  exact_mod_cast (Nat.mul_le_mul_left y h).trans (Nat.mul_div_le _ _)

theorem wall_floor (d s a l v : ℕ) (c : ℝ) (hd : 0 < d) (hs : 2*s ≤ d)
    (hl : 1 ≤ c) (hu : c ≤ 2) :
    (d : ℝ) * wallMin d s a l v ≤
      max 0 ((d : ℝ)+c*(a-(d : ℝ)))*1000000 + (d-c*s)*l + c*v := by
  let x := (a * 1000000 + (d-s) * l + v) / d
  let y := ((2*a-d) * 1000000 + (d-2*s) * l + 2*v) / d
  have hm : wallMin d s a l v ≤ min x y := by
    unfold wallMin
    dsimp only
    split
    · exact min_le_left _ _
    · exact le_rfl
  apply wall_affine _ _ _ _ _ _ _ (by positivity) hl hu
  · have h := scaled_floor (hm.trans (min_le_left x y))
    push_cast [Nat.cast_sub (show s ≤ d by omega)] at h
    exact h
  · have h := scaled_floor (hm.trans (min_le_right x y))
    have ht : ((2*a-d : ℕ) : ℝ) = max 0 (2*(a : ℝ)-d) := by
      rcases le_total d (2*a) with he | he
      · rw [Nat.cast_sub he, Nat.cast_mul, Nat.cast_ofNat, max_eq_right]
        exact sub_nonneg.mpr (by exact_mod_cast he)
      · rw [Nat.sub_eq_zero_of_le he, Nat.cast_zero, max_eq_left]
        exact sub_nonpos.mpr (by exact_mod_cast he)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ht] at h
    push_cast [Nat.cast_sub hs] at h
    exact h
  · intro h
    have hh : 2*a < d := by exact_mod_cast h
    have ht : wallMin d s a l v ≤ ((d-a-s)*l + v) / (d-a) := by
      simp only [wallMin, ite_eq_left hh]
      exact min_le_right _ _
    have he := scaled_floor ht
    push_cast [Nat.cast_sub (show a ≤ d by omega), Nat.cast_sub (show s ≤ d-a by omega)] at he
    exact he

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.wall_affine
#print axioms OddCoveringSystemsDistortion.scaled_floor
#print axioms OddCoveringSystemsDistortion.wall_floor
