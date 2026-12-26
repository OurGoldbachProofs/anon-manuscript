import CondensedDeepExt.C3Barrier

/-! The exponent interval for removing a coarse input family and preserving
the intermediate output family on the same tests. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace CondensedFrontier.Joint

def openInterval (c : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧ 1 < 2*c*u ∧ u < (2*c-1)*v

theorem interval_iff {c : ℝ} (hc : c ≤ 1) :
    openInterval c ↔ (1+Real.sqrt 5)/4 < c := by
  have hs : 2 < Real.sqrt 5 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]
  have hs' := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  constructor
  · rintro ⟨u,v,hu,huv,hv,hl,hr⟩
    have hcp : 0 < c := by
      by_contra! h
      linarith only [hl,mul_nonpos_of_nonpos_of_nonneg (show 2*c ≤ 0 by linarith only [h]) hu.le]
    have hpos : 0 < 2*c-1 := by
      by_contra! h
      linarith only [hu,hr,mul_nonpos_of_nonpos_of_nonneg h (hu.trans huv).le]
    have he := hl.trans (mul_lt_mul_of_pos_left
      (hr.trans (mul_lt_of_lt_one_right hpos hv)) (show 0 < 2*c by positivity))
    by_contra! hb
    nlinarith only [he,hs',mul_nonneg (show 0 ≤ 1+Real.sqrt 5 - 4*c by linarith only [hb])
      (show 0 ≤ 4*c-1+Real.sqrt 5 by linarith only [hs,hpos])]
  · intro h
    have hp : 0 < 2*c-1 := by linarith only [h,hs]
    have ht : 0 < 2*c := by linarith only [hp]
    have hl : 1/(2*c) < 2*c-1 := by
      rw [div_lt_iff₀ ht]
      nlinarith only [hs',mul_pos (show 0 < 4*c-1-Real.sqrt 5 by linarith only [h])
        (show 0 < 4*c-1+Real.sqrt 5 by linarith only [hs,h])]
    obtain ⟨u,hu,hu'⟩ := exists_between hl
    obtain ⟨v,hv,hv'⟩ := exists_between (show u/(2*c-1) < 1 from
      (div_lt_iff₀ hp).mpr (by simpa using hu'))
    have huv := (div_lt_iff₀ hp).mp hv
    have hu0 := lt_trans (one_div_pos.mpr ht) hu
    have hv0 := lt_trans (div_pos hu0 hp) hv
    exact ⟨u,v,hu0,huv.trans_le (mul_le_of_le_one_right hv0.le (by linarith only [hc])),
      hv',by rw [mul_comm]; exact (div_lt_iff₀ ht).mp hu,by rw [mul_comm]; exact huv⟩

theorem sharp (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    openInterval (2-1/p) ↔ 4/(7-Real.sqrt 5) < p := by
  have h : 0 < 7-Real.sqrt 5 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have hk : 2-1/p ≤ 1 := by
    linarith only [show 1 ≤ 1/p from (le_div_iff₀ hp).mpr (by simpa using hp')]
  rw [interval_iff hk,div_lt_iff₀ h]
  have hx : (1+Real.sqrt 5)/4 < 2-1/p ↔ 1/p < (7-Real.sqrt 5)/4 := by
    constructor <;> intro ha <;> linarith only [ha]
  rw [hx,div_lt_iff₀ hp]
  constructor <;> intro ha <;> linarith only [ha]

end CondensedFrontier.Joint
