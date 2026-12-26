import CondensedApex.UpperCost
import CondensedApex.UpperFlux
import CondensedApex.UpperForce
import CondensedApex.UpperTransport

noncomputable section

namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

open CondensedApex.Scale (JointCut forced_lower)
variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N r : ℝ}
variable [DecidableEq I] [DecidableEq J]

lemma tail (h : Axis u s L) (hr : 0 ≤ r) :
    height u s (small u s L r) ≤ 1082/1000*r^3+30*gap u s L r := by
  have hp := h.gap_nn (show 0 ≤ 20/19*r by positivity)
  rw [h.gap_eq r]
  rw [gap,← sum_filter_add_sum_filter_not s (fun i => r < rad u s L i)] at hp
  simp only [not_lt] at hp
  have hl : (∑ i ∈ large u s L r, fee u s L i * min (rad u s L i) (20/19*r)) ≤
      20/19*r*cost u s L (large u s L r) := by
    rw [← sum_fee,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (min_le_right ..) (h.fee_pos (mem_filter.mp hi).1).le
  have hs : (∑ i ∈ small u s L r, fee u s L i * min (rad u s L i) (20/19*r)) =
      2/3 * height u s (small u s L r) := by
    rw [← sum_wid,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [min_eq_left ((mem_filter.mp hi).2.trans (show r ≤ 20/19*r by linarith))]
    linarith only [h.link (mem_filter.mp hi).1]
  unfold large at hl ⊢
  unfold small at hs ⊢
  linarith only [hp,hl,hs,pow_nonneg hr 3]

def premium (b d : ℝ) := 179/100*b + 117/100*d
def extra (b d : ℝ) := 458/100*b + 117/100*d

lemma compare_flux (hu : Axis u s L) (hv : Axis v t N)
    (hd : 1-load u s L s+(1-load v t N t) ≤ 594/1000000)
    (hr : 0 < r) {D : ℝ} (hc : JointCut u s L v t N r D)
    (h : 0 ≤ D) (hg : 0 ≤ gap v t N r - r*D) :
    let b := reserve u s L (3/4)
    let d := 1-load v t N t
    reserve v t N r ≤ 180/13*r^3*gap v t N r + premium b d*r^6 - 24/5*r^4*D ∧
    reserve v t N r ≤ 90/7*r^3*gap v t N r + extra b d*r^6 := by
  dsimp only
  have hx := hu.reserve_nn zero_le_one
  have hy := hv.reserve_nn zero_le_one
  rw [hu.reserve_one] at hx
  rw [hv.reserve_one] at hy
  have ht := height_nn v t (small v t N r)
  have hp : 0 < load v t N t := by
    have := hv.rate
    have := hv.length
    have := hv.pos
    unfold load
    positivity
  have hm : 0 ≤ load v t N (small v t N r) := by
    have := hv.rate
    have := mass_nn hv.nn (small v t N r)
    unfold load
    positivity
  have hh := tail hv hr.le
  have hU := hu.reserve_mono (a := 3/4) (b := 1) (by norm_num) (by norm_num)
  rw [hu.reserve_one] at hU
  have hb := hu.reserve_nn (show (0:ℝ) ≤ 3/4 by norm_num)
  have hb' : reserve u s L (3/4)+(1-load v t N t) ≤ 594/1000000 := by linarith only [hd,hU]
  have hq := hv.gap_nn hr.le
  have hB : reserve v t N r - 9*r^4*D = 9*r^3*(gap v t N r-r*D) +
      2*r^3*height v t (small v t N r)-load v t N (small v t N r)-r^6 := by
    rw [hv.reserve_eq]
    ring
  have hQ : gap v t N r-r*D = (cost v t N (large v t N r)-D)*r+
      2/3*height v t (small v t N r)+r^3/3-r := by rw [hv.gap_eq]; ring
  let A := reserve v t N r-9*r^3*gap v t N r-
    (1-load v t N t)*(2*r^3*height v t (small v t N r)-r^6)
  have mean (a m : ℝ) (ha : 0 < a) (ha' : a ≤ 3/4) (hm' : 0 < m)
      (hdim : 9*a^4*m ≤ 9*a^4-6*a^6-3*(594/1000000)) :
      A*(9*a^4*m) ≤ 9*(3*r^3*(gap v t N r-r*D))*a^4+
      r^3*(2*height v t (small v t N r)+r^3)*reserve u s L (3/4) := by
    rcases le_total 0 A with hA|hA
    · have hstep := hu.mean_cut (A := 3*r^3*(gap v t N r-r*D))
        (B := r^3*(2*height v t (small v t N r)+r^3))
        (r := a) ha.le
        (fun z hz _ => tangent_pair (hu.cost_nn (large u s L z))
          (height_nn ..) ht hm hp (by linarith only [hy]) hr hz (hu.gap_nn hz.le) hg
          hB (hu.gap_eq z) hQ (hc z hz))
      have hle := hu.reserve_mono ha.le ha'
      have hprice : 9*a^4*m ≤ spanFee u s L a := by
        rw [hu.span_eq]
        linarith only [hdim,hle,hb',hy,mul_nonneg (pow_nonneg ha.le 3) (hu.gap_nn ha.le)]
      refine (mul_le_mul_of_nonneg_left hprice hA).trans ?_
      unfold A
      linarith only [hstep,mul_le_mul_of_nonneg_left hle
        (show 0 ≤ r^3*(2*height v t (small v t N r)+r^3) by positivity)]
    exact (mul_nonpos_of_nonpos_of_nonneg hA (by positivity)).trans (by positivity)
  have ha := mean (3/4) (624/1000) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hq' := mean (56/100) (7888/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold A at ha hq'
  unfold premium extra
  constructor <;> linarith only [ha,hq',
    mul_le_mul_of_nonneg_left hh (show 0 ≤ reserve u s L (3/4)*r^3 by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (1-load v t N t)*r^3 by positivity),
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ gap v t N r*r^3 by positivity),
    show 0 ≤ gap v t N r*r^3*reserve u s L (3/4) by positivity,
    show 0 ≤ gap v t N r*r^3*(1-load v t N t) by positivity,
    show 0 ≤ D*r^4 by positivity,show 0 ≤ r^3*gap v t N r by positivity,
    show 0 ≤ r^6*(1-load v t N t) by positivity,
    show 0 ≤ r^6*reserve u s L (3/4) by positivity]

end CondensedApex.Roll
