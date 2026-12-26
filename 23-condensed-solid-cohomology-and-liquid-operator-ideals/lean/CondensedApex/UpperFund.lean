import CondensedApex.UpperChoice
import CondensedApex.UpperPack

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {r a b R F Z U V w N Y : ℝ}

lemma Triple.pooled (H : Triple r a b R F)
    (hu : 0 ≤ U) (hz : 0 ≤ Z) (hw : 0 ≤ w) (hd : (1-297/1000000)*V ≤ U) :
    U*V*Z*w ≤ (27/16)*(1-297/1000000)*(F*U+charge b R*Z*w)^3 := by
  have hf := H.pos.2.2.2.2
  have hk := H.positive
  have h := mul_nonneg (sq_nonneg (F*U-2*charge b R*Z*w))
    (show 0 ≤ 4*F*U+charge b R*Z*w by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right hd (show 0 ≤ U*Z*w by positivity),
    mul_le_mul_of_nonneg_right H.young (show 0 ≤ U^2*Z*w by positivity)]

lemma Triple.buy (H : Triple r a b R F)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : 0 < mass u s) (ht : 0 < mass v t)
    (hd : (1-297/1000000)*density v t ≤ density u s) (hZ : Z = mass u p/mass u s)
    (hw : 0 ≤ w) :
    root (mass u p*w) ≤ budget u s v t*(F*density u s)+
      budget u s v t*(charge b R*Z/mass v t)*w := by
  have hf := H.pos.2.2.2.2
  have hk := H.positive
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  have he := budget_pos hu hv hs ht
  have hx := den_pos hu hs
  have hz : 0 ≤ Z := by rw [hZ]; exact div_nonneg (mass_nn hu _) hs.le
  rw [mul_assoc (budget ..),← mul_add,
    show charge b R*Z/mass v t*w=charge b R*Z*(w/mass v t) by ring]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [root_cube (mul_nonneg (mass_nn hu p) hw),mul_pow,budget_cube hp.le hq.le]
  have hm := H.pooled hx.le hz (div_nonneg hw ht.le) hd
  have hx' : density u s*density v t*Z*(w/mass v t)*(total u s)^2*(total v t)^2 =
      mass u p*w := by rw [hZ]; unfold density; field_simp
  rw [← hx']
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ total u s^2*total v t^2 by positivity)]

def activity (b R Z Y h : ℝ) := charge b R*Z*(3*h^4)/Y

lemma Triple.cover (H : Triple r a b R F) (hz : 0 ≤ Z) (hy : 0 < Y) (hy' : Y ≤ 1)
    {h : ℝ} (hh : 49/100 < h) :
    (slope3 a-slope3 b)/4*Z ≤ activity b R Z Y h := by
  unfold activity
  have hc := H.positive
  refine le_trans ?_ (le_div_self (by positivity) hy hy')
  linarith only [mul_le_mul_of_nonneg_right H.fee hz,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh.le 4)
      (show 0 ≤ charge b R*Z by positivity)]

variable [DecidableEq J]

lemma fee_activity (h : Axis v t N) {j : J} (hj : j ∈ t) :
    fee v t N j*activity b R Z (load v t N t) (rad v t N j) =
      charge b R*Z*(v j/mass v t) := by
  have hc := mass_scale h.rate h.length h.pos ({j} : Finset J)
  rw [← h.load_sum (singleton_subset_iff.mpr hj),sum_singleton,
    show mass v {j} = v j by simp [mass]] at hc
  rw [← hc,← h.link hj]
  unfold activity
  ring

lemma lower_mid (hv : Axis v t N) (hd : 1-load v t N t ≤ 594/1000000) :
    69/100 ≤ cost v t N (large v t N (49/100)) := by
  have hq := local_arc hv hd (r := 49/100) (by norm_num) (by norm_num)
  have ht := hv.tail_size (r := 49/100) (by norm_num)
  rw [hv.gap_eq] at hq ht
  linarith only [hq,ht]

end CondensedApex.Roll
