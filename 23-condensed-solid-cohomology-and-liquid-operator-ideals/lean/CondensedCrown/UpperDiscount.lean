import CondensedCrown.UpperIntegral

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Scale (JointCut ratio_continuous gap_derivative)
open CondensedZenith.Cost (deficit middle second_contract)
set_option maxRecDepth 4500

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N D E r V G a b V₀ e : ℝ}
variable [DecidableEq I] [DecidableEq J]

def weight : ℝ := 2778/1000*(3778/1000)
def highGain : ℝ := weight/(1222/1000)
def lowGain : ℝ := weight/(3222/1000)
def proceeds (V G a : ℝ) := highGain*G - (lowGain*V+43/100000)*a^2

lemma discount_bound (h : Axis u s L) (hv' : V ≤ 12/100) (ha : 0 < a)
    (hs : ∀ r, 0 < r → r < a → reserve u s L r ≤
        90/7*r^3*gap u s L r + E*r^6 -
        3778/1000*r^4*(V*(cost u s L (large u s L r)-1)+G)) :
    a^4*(highGain*G-lowGain*V*a^2) ≤
      reserve u s L a-weight*V*a^3*gap u s L a+1389/1611*E*a^6 := by
  let A := fun r : ℝ => reserve u s L r / r^3 - weight*V*gap u s L r -
    r*(highGain*G-lowGain*V*r^2)+1389/1611*E*r^3
  let F := fun r => A r * r ^ (111/500:ℝ)
  let B := fun r : ℝ => (36*r^2*gap u s L r*r^3-reserve u s L r*(3*r^2))/(r^3)^2 -
    weight*V*(cost u s L (large u s L r)+r^2-1) -
    (1*(highGain*G-lowGain*V*r^2)+r*(-(lowGain*V)*(2*r)))+1389/1611*E*(3*r^2)
  let H := fun r => B r * r ^ (111/500:ℝ) + A r * (111/500*r^(111/500-1:ℝ))
  have hc : Continuous F := by
    have hh := ratio_continuous h
    have hg : Continuous (gap u s L) := by unfold gap; fun_prop
    exact (show Continuous A by unfold A; fun_prop).mul (Real.continuous_rpow_const (by norm_num))
  have hd (r) (hr : r ∈ Set.Ioo 0 a) (hn : r ∉ s.image (rad u s L)) :
      HasDerivAt F (H r) r := by
    have hx := hasDerivAt_id' r
    have hA := (((((reserve_deriv u s L r).div (hx.pow 3) (pow_ne_zero _ hr.1.ne')).sub
      ((gap_derivative hn).const_mul (weight*V))).sub
      (hx.mul (((hx.pow 2).const_mul (lowGain*V)).const_sub (highGain*G)))).add
      ((hx.pow 3).const_mul (1389/1611*E)))
    have hd' : HasDerivAt A (B r) r := by
      convert hA using 1
      unfold B
      simp only [Pi.pow_apply]
      ring
    exact hd'.mul (Real.hasDerivAt_rpow_const (Or.inl hr.1.ne'))
  have hp (r) (hr : r ∈ Set.Ioo 0 a) : 0 ≤ H r := by
    have hr' := hr.1
    have hq := h.gap_nn hr'.le
    have hh : 0 ≤ r*B r+111/500*A r := by
      unfold B A highGain lowGain weight
      field_simp
      linarith only [hs r hr' hr.2,mul_le_mul_of_nonneg_right hv'
        (show 0 ≤ r^3*gap u s L r by positivity), show 0 ≤ r^3*gap u s L r by positivity]
    unfold H
    rw [Real.rpow_sub_one hr'.ne']
    field_simp
    linarith only [mul_nonneg hh (Real.rpow_nonneg hr'.le (111/500))]
  have he := rise_except ha.le _ hc hd hp
  unfold F at he
  rw [Real.zero_rpow (by norm_num : (111:ℝ)/500 ≠ 0),mul_zero] at he
  have ha' := nonneg_of_mul_nonneg_left he (Real.rpow_pos_of_pos ha _)
  unfold A at ha'
  field_simp at ha'
  linarith only [ha']

lemma discount_endpoint (h : Axis v t N) (he : 0 ≤ E) (he' : E ≤ 27/10000)
    (hm : V₀ ≤ 11/100) (hv : 0 ≤ V₀) (hv₀ : V₀ ≤ V) (hv' : V ≤ 12/100) (ha : 0 < a)
    (hc : ∀ z, 0 < z → reserve v t N z ≤ 90/7*z^3*gap v t N z + E*z^6)
    (hs : ∀ r, 0 < r → r < a → reserve v t N r ≤
        90/7*r^3*gap v t N r + E*r^6 - 3778/1000*r^4*(V*(cost v t N (large v t N r)-1)+G)) :
    a^4*proceeds V G a ≤ (1-816/1000*V₀)*(reserve v t N a+7/8*E*a^6) := by
  have hh := discount_bound h hv' ha hs
  have hn := h.gap_nn ha.le
  unfold proceeds highGain lowGain weight at *
  linarith only [hh,mul_le_mul_of_nonneg_left (hc a ha)
      (show 0 ≤ V₀ by assumption),
    mul_le_mul_of_nonneg_right hv₀ (show 0 ≤ a^3*gap v t N a by positivity),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ E*a^6 by positivity),
    mul_le_mul_of_nonneg_right he' (show 0 ≤ a^6 by positivity),
    show 0 ≤ V₀*a^3*gap v t N a by positivity,show 0 ≤ E*a^6 by positivity,
    show 0 ≤ a^6 by positivity]

lemma forbid (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 1189/1000000)
    (h0 : cap u s L v t N ≤ target e D)
    (hj₁ : V₀ ≤ 11/100) (hj : 0 ≤ V₀) (hj₀ : V₀ ≤ V) (hj' : V ≤ 12/100)
    (ha : 0 < a) (ha' : a ≤ 55/100) (hb : 0 < b) (hb' : b^5 ≤ a^6)
    (htest : (1-816/1000*V₀)*target e D < b*proceeds V G a)
    (hc : ∀ r, 0 < r → JointCut u s L v t N r 0)
    (hc' : ∀ r, 0 < r → JointCut v t N u s L r 0)
    (hs : ∀ r, 0 < r → r < a → let Δ := max (V*(cost v t N (large v t N r)-1)+G) 0
      JointCut u s L v t N r Δ ∧ 0 ≤ gap v t N r-r*Δ) : False := by
  let E := correction u s L v t N
  let Y := cap u s L v t N
  obtain ⟨he,he'⟩ := correction_bound hu hv hd hc'
  have hE : 0 ≤ E := he
  have hy : 0 ≤ Y := by
    have hm : 0 ≤ middle v t N := hv.reserve_nn (by norm_num)
    unfold Y cap
    positivity
  have hd' (z) (hz : 0 < z) : reserve v t N z ≤ 90/7*z^3*gap v t N z + E*z^6 := by
    simpa only [mul_zero,sub_zero,E,correction,middle] using second_estimate hu hv hd hz (hc z hz) le_rfl
      (by rw [mul_zero,sub_zero]; exact hv.gap_nn hz.le)
  have hq := second_contract hv hE hd' ha ha'
  have hp := discount_endpoint (G := G) hv hE he' hj₁ hj hj₀ hj' ha hd' (fun z hz hz' => by
    obtain ⟨hh,hg⟩ := hs z hz hz'
    exact (second_estimate hu hv hd hz hh (le_max_right ..) hg).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) _))
  have hk : 0 ≤ 1-816/1000*V₀ := by linarith only [hj₀,hj']
  have hl : (1-816/1000*V₀)*Y < b*proceeds V G a :=
    (mul_le_mul_of_nonneg_left h0 hk).trans_lt htest
  have hz : 0 ≤ proceeds V G a := nonneg_of_mul_nonneg_right
    ((mul_nonneg hk hy).trans hl.le) hb
  have hm : (a^4*proceeds V G a)^5 ≤ (1-816/1000*V₀)^5*(Y^5*a^14) := ((Odd.strictMono_pow (by decide : Odd 5)).monotone hp).trans
    (by rw [mul_pow (1-816/1000*V₀)]; exact mul_le_mul_of_nonneg_left hq (pow_nonneg hk 5))
  have hx := (Odd.strictMono_pow (by decide : Odd 5)) hl
  simp only [mul_pow] at hx
  rw [mul_pow] at hm
  linarith only [hm,mul_lt_mul_of_pos_right hx (pow_pos ha 14),
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ proceeds V G a ^ 5*a^14 by positivity)]

end CondensedCrown.Cut
