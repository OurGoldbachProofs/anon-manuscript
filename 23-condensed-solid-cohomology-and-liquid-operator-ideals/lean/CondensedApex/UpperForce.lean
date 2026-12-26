import CondensedApex.UpperScale

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price Filter Topology

set_option maxRecDepth 4000

variable {I : Type} {u : I → ℝ} {s : Finset I} {L r : ℝ}

lemma gap_derivative (hn : r ∉ s.image (rad u s L)) :
    HasDerivAt (gap u s L) (cost u s L (large u s L r)+r^2-1) r := by
  have hd (i : I) (hi : i ∈ s) :
      HasDerivAt (fun z : ℝ => fee u s L i * min (rad u s L i) z)
        (if r < rad u s L i then fee u s L i else 0) r := by
    have he : rad u s L i ≠ r := fun e => hn (mem_image.mpr ⟨i,hi,e⟩)
    rcases he.lt_or_gt with h|h
    · rw [ite_eq_right h.not_gt]
      apply (hasDerivAt_const r (fee u s L i * rad u s L i)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with y hy
      simp [min_eq_left hy.le]
    rw [ite_eq_left h]
    have hw := (hasDerivAt_id' r).const_mul (fee u s L i)
    rw [mul_one] at hw
    apply hw.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [min_eq_right hy.le]
  have hx := hasDerivAt_id' r
  convert ((HasDerivAt.sum hd).add ((hx.pow 3).div_const 3)).sub hx using 1
  · ext z
    simp [gap]
  rw [← sum_filter,← sum_fee]
  unfold large
  ring

lemma continuous_ratio (a : ℝ) (ha : 0 < a) :
    Continuous (fun r : ℝ => piece a r / r^3) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst r
    refine ((continuousAt_id (x := (0:ℝ))).const_mul 9).congr ?_
    filter_upwards [gt_mem_nhds ha] with z hz
    simp only [piece,ite_eq_left hz.le,id]
    by_cases h : z = 0
    · simp [h]
    field_simp
  exact (piece_deriv a r).continuousAt.div (continuousAt_id.pow 3) (pow_ne_zero _ hr)

variable [DecidableEq I]

lemma ratio_continuous (h : Axis u s L) :
    Continuous (fun r : ℝ => reserve u s L r / r^3) := by
  have he : (fun r : ℝ => reserve u s L r / r^3) =
      (fun r => (∑ i ∈ s, fee u s L i * (piece (rad u s L i) r / r^3)) + 2*r^3-9*r) := by
    ext r
    rw [reserve,sub_div,add_div,sum_div]
    simp only [mul_div_assoc]
    by_cases hr : r = 0
    · simp [hr]
    field_simp
  rw [he]
  exact ((continuous_finsetSum _ fun i hi => continuous_const.mul
    (continuous_ratio _ (h.rad_pos hi))).add
    (continuous_const.mul (continuous_id.pow 3))).sub (continuous_const.mul continuous_id)

/-- On the first interval combine the two differential constraints before
integrating. The derivative of the gap then collects the voting gain. -/
lemma forced_lower (h : Axis u s L) {V H E t : ℝ}
    (hv : 0 ≤ V) (hv' : V ≤ 1/10) (ht : 0 < t)
    (hs : ∀ r, 0 < r → r < t → reserve u s L r ≤
        180/13*r^3*gap u s L r + E*r^6 -
        24/5*r^4*(V*(cost u s L (large u s L r)-1+H))) :
    12*V*t^4*(2/3*H-2/7*t^2) ≤ reserve u s L t + 5/7*E*t^6 := by
  let A := fun r : ℝ => reserve u s L r / r^3 - 12*V*gap u s L r -
    12*V*r*(2/3*H-2/7*r^2)+5/7*E*r^3
  let F := fun r : ℝ => A r * Real.sqrt r
  let B := fun r : ℝ => (36*r^2*gap u s L r*r^3-reserve u s L r*(3*r^2))/(r^3)^2 -
    12*V*(cost u s L (large u s L r)+r^2-1) -
    (12*V*(2/3*H-2/7*r^2)+12*V*r*(-4/7*r))+5/7*E*(3*r^2)
  let G := fun r => B r * Real.sqrt r + A r * (1/(2*Real.sqrt r))
  have hc : Continuous F := by
    have hh := ratio_continuous h
    have hg : Continuous (gap u s L) := by unfold gap; fun_prop
    unfold F A
    fun_prop
  have hd (r) (hr : r ∈ Set.Ioo 0 t) (hn : r ∉ s.image (rad u s L)) :
      HasDerivAt F (G r) r := by
    have hx := hasDerivAt_id' r
    have ha := (((((reserve_deriv u s L r).div (hx.pow 3) (pow_ne_zero _ hr.1.ne')).sub
      ((gap_derivative hn).const_mul (12*V))).sub
      ((hx.const_mul (12*V)).mul (((hx.pow 2).const_mul (2/7)).const_sub (2/3*H)))).add
      ((hx.pow 3).const_mul (5/7*E)))
    have hd' : HasDerivAt A (B r) r := by
      convert ha using 1
      unfold B
      simp only [Pi.pow_apply]
      ring
    convert hd'.mul (hx.sqrt hr.1.ne') using 1
  have hp (r) (hr : r ∈ Set.Ioo 0 t) : 0 ≤ G r := by
    have hr' := hr.1
    have hq := h.gap_nn hr'.le
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*Real.sqrt r by positivity)
    unfold G
    rw [mul_add,← mul_assoc,show 2*Real.sqrt r * (B r) * Real.sqrt r = 2*r*B r by
      rw [show 2*Real.sqrt r * B r * Real.sqrt r = 2*(Real.sqrt r)^2*B r by ring,
        Real.sq_sqrt hr'.le],mul_left_comm (2*Real.sqrt r),mul_one_div,
      div_self (by positivity),mul_one]
    unfold B A
    field_simp
    linarith only [hs r hr' hr.2,mul_le_mul_of_nonneg_right hv'
      (show 0 ≤ r^3*gap u s L r by positivity),show 0 ≤ r^3*gap u s L r by positivity]
  have he := rise_except ht.le _ hc hd hp
  unfold F at he
  rw [Real.sqrt_zero,mul_zero] at he
  have ha := nonneg_of_mul_nonneg_left he (Real.sqrt_pos.mpr ht)
  unfold A at ha
  field_simp at ha
  linarith only [ha,show 0 ≤ V*t^3*gap u s L t by have := h.gap_nn ht.le; positivity]

end CondensedApex.Scale
