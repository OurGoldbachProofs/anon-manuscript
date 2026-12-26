import CondensedCrown.UpperScale

/-! At the second scale use the reserve already bounded in the other orientation. -/
noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Scale (JointCut)
open CondensedZenith.Cost (deficit tail_line)

set_option maxRecDepth 4800

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N r D : ℝ}
variable [DecidableEq I] [DecidableEq J]

lemma comparison (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 1189/1000000)
    (hr : 0 < r) (hc : JointCut u s L v t N r D)
    (hg : 0 ≤ gap v t N r-r*D) {a m : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hm : 0 < m)
    (hdim : 9*a^4*m ≤ 9*a^4-6*a^6-3*(1189/1000000)) :
    let A := reserve v t N r-9*r^3*gap v t N r-
      deficit v t N*(2*r^3*height v t (small v t N r)-r^6)
    A*(9*a^4*m) ≤ 9*(3*r^3*(gap v t N r-r*D))*a^4+
      r^3*(2*height v t (small v t N r)+r^3)*reserve u s L a := by
  intro A
  have hy := (fund_bounds hv).1.trans (fund_bounds hv).2
  have ht := height_nn v t (small v t N r)
  have hb := hu.reserve_nn ha.le
  rcases le_total 0 A with hA|hA
  · have hp : 0 < load v t N t := by
      have := hv.rate
      have := hv.length
      have := hv.pos
      unfold load
      positivity
    have hM : 0 ≤ load v t N (small v t N r) := by
      have := hv.rate
      have := mass_nn hv.nn (small v t N r)
      unfold load
      positivity
    have he : reserve v t N r - 9*r^4*D = 9*r^3*(gap v t N r-r*D) +
        2*r^3*height v t (small v t N r)-load v t N (small v t N r)-r^6 := by
      rw [hv.reserve_eq]; ring
    have he' : gap v t N r-r*D = (cost v t N (large v t N r)-D)*r+
        2/3*height v t (small v t N r)+r^3/3-r := by rw [hv.gap_eq]; ring
    have hs := hu.mean_cut (A := 3*r^3*(gap v t N r-r*D))
      (B := r^3*(2*height v t (small v t N r)+r^3))
      (r := a) ha.le
      (fun z hz _ => tangent_pair (hu.cost_nn (large u s L z))
        (height_nn ..) ht hM hp (sub_nonneg.mp hy) hr hz (hu.gap_nn hz.le) hg
        he (hu.gap_eq z) he' (hc z hz))
    have hle := hu.reserve_mono ha.le ha'
    rw [hu.reserve_one] at hle
    have hprice : 9*a^4*m ≤ spanFee u s L a := by
      rw [hu.span_eq]
      unfold deficit at hd hy
      linarith only [hdim,hle,hd,hy,mul_nonneg (pow_nonneg ha.le 3) (hu.gap_nn ha.le)]
    refine (mul_le_mul_of_nonneg_left hprice hA).trans ?_
    unfold A deficit
    linarith only [hs]
  exact (mul_nonpos_of_nonpos_of_nonneg hA (by positivity)).trans (by positivity)

def outer (b d : ℝ) := 1466/1000*b + 1091/1000*d
def inner (b d : ℝ) := 4965/1000*b + 1247/1000*d

lemma first_estimate (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 1189/1000000)
    (hr : 0 < r) (hc : JointCut u s L v t N r 0) :
    reserve v t N r ≤ 72/5*r^3*gap v t N r + outer (fund u s L) (deficit v t N)*r^6 := by
  have ha := comparison hu hv hd hr hc (by rw [mul_zero,sub_zero]; exact hv.gap_nn hr.le)
    (a := 4/5) (m := 572/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := (fund_bounds hu).1
  have hy := (fund_bounds hv).1.trans (fund_bounds hv).2
  have hb' : fund u s L + deficit v t N ≤ 1189/1000000 := by linarith only [hd,(fund_bounds hu).2]
  have hh := tail_line hv hr.le (show (1:ℝ) < 1030/1000 by norm_num)
  have hq := hv.gap_nn hr.le
  unfold outer
  change _ ≤ _ + _*r^6
  unfold fund at *
  linarith only [ha,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ reserve u s L (4/5)*r^3 by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ deficit v t N*r^3 by positivity),
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ gap v t N r*r^3 by positivity),
    show 0 ≤ gap v t N r*r^3*reserve u s L (4/5) by positivity,
    show 0 ≤ gap v t N r*r^3*deficit v t N by positivity,
    show 0 ≤ r^3*gap v t N r by positivity,
    show 0 ≤ r^6*deficit v t N by positivity,
    show 0 ≤ r^6*reserve u s L (4/5) by positivity]

lemma second_estimate (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 1189/1000000)
    (hr : 0 < r) (hc : JointCut u s L v t N r D)
    (h : 0 ≤ D) (hg : 0 ≤ gap v t N r-r*D) :
    reserve v t N r ≤ 90/7*r^3*gap v t N r +
      inner (reserve u s L (55/100)) (deficit v t N)*r^6 - 3778/1000*r^4*D := by
  have ha := comparison hu hv hd hr hc hg (a := 55/100) (m := 794/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := hu.reserve_nn (show (0:ℝ) ≤ 55/100 by norm_num)
  have hy := (fund_bounds hv).1.trans (fund_bounds hv).2
  have hb' : reserve u s L (55/100) + deficit v t N ≤ 1189/1000000 := by
    have hle := hu.reserve_mono (show (0:ℝ) ≤ 55/100 by norm_num) (show (55:ℝ)/100 ≤ 1 by norm_num)
    rw [hu.reserve_one] at hle
    unfold deficit at hd ⊢
    linarith only [hd,hle]
  have hh := tail_line hv hr.le (show (1:ℝ) < 108/100 by norm_num)
  have hq := hv.gap_nn hr.le
  unfold inner
  linarith only [ha,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ reserve u s L (55/100)*r^3 by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ deficit v t N*r^3 by positivity),
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ gap v t N r*r^3 by positivity),
    show 0 ≤ gap v t N r*r^3*reserve u s L (55/100) by positivity,
    show 0 ≤ gap v t N r*r^3*deficit v t N by positivity,
    show 0 ≤ D*r^4 by positivity,show 0 ≤ r^3*gap v t N r by positivity,
    show 0 ≤ r^6*deficit v t N by positivity,
    show 0 ≤ r^6*reserve u s L (55/100) by positivity]

end CondensedCrown.Cut
