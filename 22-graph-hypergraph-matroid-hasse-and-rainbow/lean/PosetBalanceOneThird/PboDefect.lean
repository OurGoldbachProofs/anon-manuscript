import PosetBalanceOneThird.PboWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section

/- The scalar constraints of Case D, equations (2.1) and (2.2) in
Aires, Chan, Pak and Panova. We optimize this relaxation in isolation. -/
def feasible (p q a b c : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
  2*a + b ≤ p + q ∧ 2*b + 2*c ≤ p + q ∧ 4*a*c ≤ b^2 ∧
  7 ≤ 9*(p+q) + 7*a + 3*b + 3*c

def slope : ℝ := (Real.sqrt 5 - 1) / 4

theorem slope_spec :
    3/10 < slope ∧ slope < 1/3 ∧ 4*slope^2 + 2*slope = 1 := by
  unfold slope
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem chord {s a : ℝ} (hs : 0 ≤ s) (ha : slope*s ≤ a) (hb : 2*a ≤ s) :
    16*a^2 + 3*s^2 ≤ 4*a*((3/2+7*slope)*s) := by
  have hu : 1/2 ≤ 3/8 + (3/4)*slope := by linarith only [slope_spec.1]
  have hf : 0 ≤ (a - slope*s) * ((3/8 + (3/4)*slope)*s - a) :=
    mul_nonneg (sub_nonneg.mpr ha) (by
      linarith only [hb,mul_le_mul_of_nonneg_right hu hs])
  nlinarith only [hf,congrArg (fun x : ℝ => x*s^2) slope_spec.2.2]

theorem scalar_cap {s a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 2*a+b ≤ s) (hy : 2*b+2*c ≤ s) (hz : 4*a*c ≤ b^2) :
    7*a + 3*b + 3*c ≤ (3/2)*s + 7*slope*(2*a+b) := by
  by_cases h : a ≤ slope*(2*a+b)
  · linarith only [h,hy]
  have ht := chord (s := 2*a+b) (a := a) (by linarith only [ha,hb])
    (le_of_not_ge h) (by linarith only [hb])
  have hp : 0 < a := lt_of_le_of_lt (mul_nonneg
      (by linarith only [slope_spec.1] : 0 ≤ slope)
      (by linarith only [ha,hb] : 0 ≤ 2*a+b)) (lt_of_not_ge h)
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [ht,hz,mul_le_mul_of_nonneg_left hx ha]

theorem constants :
    2 * barrier * (3/2 + slope) = 1 ∧
    2 * (3/2 + slope) / (5 + 3 * Real.sqrt 5) = slope := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold slope barrier
  constructor
  · nlinarith
  rw [div_eq_iff (by positivity)]
  nlinarith

/-- Retaining the slack in the first linear constraint gives a rational
certificate for any proposed lower bound on that slack. -/
theorem caseD {p q a b c : ℝ} (h : feasible p q a b c) :
    barrier + (p + q - 2*a - b) / (5 + 3 * Real.sqrt 5) ≤ max p q := by
  obtain ⟨_,_,_,ha,hb,_,hx,hy,hz,hw⟩ := h
  have hc := scalar_cap ha hb hx hy hz
  have hm : p+q ≤ 2*max p q := by linarith [le_max_left p q,le_max_right p q]
  let d := 3/2 + slope
  have hp : 0 < d := by unfold d; linarith only [slope_spec.1]
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  rw [mul_add,mul_comm _ barrier, mul_div_assoc',mul_comm (2*d) (p+q-2*a-b),
    mul_div_assoc]
  have he : 2*d / (5+3*Real.sqrt 5) = slope := constants.2
  rw [he]
  have hg : barrier*(2*d) = 1 := by unfold d; linarith only [constants.1]
  rw [hg]
  have hh := mul_le_mul_of_nonneg_left hm hp.le
  unfold d at hh ⊢
  linarith only [hh,hw,hc]

theorem macroscopic_if_slack {p q a b c : ℝ} (h : feasible p q a b c)
    (hr : 1/140 ≤ p + q - 2*a - b) : (277:ℝ)/1000 < max p q := by
  apply lt_of_lt_of_le _ (caseD h)
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
  apply lt_of_lt_of_le _ hr
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have hn : 2236/1000 < Real.sqrt 5 := by nlinarith
  unfold barrier
  nlinarith

/-- A sharp obstruction for these scalar constraints alone. -/
theorem sharp_caseD :
    ∃ a b c, feasible barrier barrier a b c ∧ 2*a + b = barrier + barrier := by
  let s := barrier + barrier
  let a := slope * s
  let b := s - 2*a
  have hs : 0 < s := by unfold s; linarith only [barrier_separation.1]
  have ha : 0 < a := mul_pos (by linarith only [slope_spec.1]) hs
  have hb : 0 ≤ b := by
    unfold b a
    linarith only [hs,mul_lt_mul_of_pos_right slope_spec.2.1 hs]
  refine ⟨a,b,s/2-b,?_,by unfold b s a; ring⟩
  refine ⟨by linarith only [barrier_separation.1],by linarith only [barrier_separation.1],
    by linarith only [barrier_separation.2.1],ha.le,hb,?_,?_,?_,?_,?_⟩
  · unfold b a
    linarith only [hs,mul_lt_mul_of_pos_right slope_spec.1 hs]
  · unfold b s a
    linarith
  · unfold s b a
    linarith
  · unfold b a
    nlinarith only [congrArg (fun t : ℝ => t*s^2) slope_spec.2.2]
  unfold b a s
  linarith only [constants.1]

theorem no_uniform_slack (t : ℝ) (ht : barrier < t) :
    ¬ ∀ p q a b c, feasible p q a b c → t ≤ max p q := by
  obtain ⟨a,b,c,h,_⟩ := sharp_caseD
  intro claim
  exact ht.not_ge (by simpa using claim _ _ _ _ _ h)

end
end PosetBalanceOneThird
