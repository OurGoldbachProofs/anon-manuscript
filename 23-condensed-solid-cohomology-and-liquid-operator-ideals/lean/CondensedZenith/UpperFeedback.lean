import CondensedZenith.UpperControl

/-! At the second scale use the reserve already bounded in the other orientation. -/
noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Scale (JointCut)

set_option maxRecDepth 4800

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N r D : ℝ}
variable [DecidableEq I] [DecidableEq J]

lemma tail_line (h : Axis u s L) (hr : 0 ≤ r)
    {a : ℝ} (ha : 1 < a) :
    (a-1)*2*height u s (small u s L r) ≤
      a*(a^2-1)*r^3+3*a*gap u s L r := by
  have hp := h.gap_nn (show 0 ≤ a*r from mul_nonneg (by linarith) hr)
  rw [h.gap_eq r]
  rw [gap,← sum_filter_add_sum_filter_not s (fun i => r < rad u s L i)] at hp
  simp only [not_lt] at hp
  have hl : (∑ i ∈ large u s L r, fee u s L i * min (rad u s L i) (a*r)) ≤
      a*r*cost u s L (large u s L r) := by
    rw [← sum_fee,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (min_le_right ..) (h.fee_pos (mem_filter.mp hi).1).le
  have hs : (∑ i ∈ small u s L r, fee u s L i * min (rad u s L i) (a*r)) =
      2/3 * height u s (small u s L r) := by
    rw [← sum_wid,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [min_eq_left ((mem_filter.mp hi).2.trans (le_mul_of_one_le_left hr ha.le))]
    linarith only [h.link (mem_filter.mp hi).1]
  unfold large at hl ⊢
  unfold small at hs ⊢
  linarith only [hp,hl,hs]

lemma comparison (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 88/100000)
    (hr : 0 < r) (hc : JointCut u s L v t N r D)
    (hg : 0 ≤ gap v t N r-r*D) {a m : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hm : 0 < m)
    (hdim : 9*a^4*m ≤ 9*a^4-6*a^6-3*(88/100000)) :
    let A := reserve v t N r-9*r^3*gap v t N r-
      deficit v t N*(2*r^3*height v t (small v t N r)-r^6)
    A*(9*a^4*m) ≤ 9*(3*r^3*(gap v t N r-r*D))*a^4+
      r^3*(2*height v t (small v t N r)+r^3)*reserve u s L a := by
  intro A
  have hy := (bank_bounds hv).1.trans (bank_bounds hv).2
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

def outer (b d : ℝ) := 1731/1000*b + 1076/1000*d
def inner (b d : ℝ) := 4911/1000*b + 1215/1000*d

lemma first_estimate (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 88/100000)
    (hr : 0 < r) (hc : JointCut u s L v t N r 0) :
    reserve v t N r ≤ 600/43*r^3*gap v t N r + outer (bank u s L) (deficit v t N)*r^6 := by
  have ha := comparison hu hv hd hr hc (by rw [mul_zero,sub_zero]; exact hv.gap_nn hr.le)
    (a := 3/4) (m := 624/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := (bank_bounds hu).1
  have hy := (bank_bounds hv).1.trans (bank_bounds hv).2
  have hb' : bank u s L + deficit v t N ≤ 88/100000 := by linarith only [hd,(bank_bounds hu).2]
  have hh := tail_line hv hr.le (show (1:ℝ) < 1025/1000 by norm_num)
  have hq := hv.gap_nn hr.le
  unfold outer
  change _ ≤ _ + _*r^6
  unfold bank at *
  linarith only [ha,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ reserve u s L (3/4)*r^3 by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ deficit v t N*r^3 by positivity),
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ gap v t N r*r^3 by positivity),
    show 0 ≤ gap v t N r*r^3*reserve u s L (3/4) by positivity,
    show 0 ≤ gap v t N r*r^3*deficit v t N by positivity,
    show 0 ≤ r^3*gap v t N r by positivity,
    show 0 ≤ r^6*deficit v t N by positivity,
    show 0 ≤ r^6*reserve u s L (3/4) by positivity]

lemma second_estimate (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 88/100000)
    (hr : 0 < r) (hc : JointCut u s L v t N r D)
    (h : 0 ≤ D) (hg : 0 ≤ gap v t N r-r*D) :
    reserve v t N r ≤ 90/7*r^3*gap v t N r +
      inner (reserve u s L (55/100)) (deficit v t N)*r^6 - 15/4*r^4*D := by
  have ha := comparison hu hv hd hr hc hg (a := 55/100) (m := 795/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := hu.reserve_nn (show (0:ℝ) ≤ 55/100 by norm_num)
  have hy := (bank_bounds hv).1.trans (bank_bounds hv).2
  have hb' : reserve u s L (55/100) + deficit v t N ≤ 88/100000 := by
    have hle := hu.reserve_mono (show (0:ℝ) ≤ 55/100 by norm_num) (show (55:ℝ)/100 ≤ 1 by norm_num)
    rw [hu.reserve_one] at hle
    unfold deficit at hd ⊢
    linarith only [hd,hle]
  have hh := tail_line hv hr.le (show (1:ℝ) < 107/100 by norm_num)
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

end CondensedZenith.Cost
