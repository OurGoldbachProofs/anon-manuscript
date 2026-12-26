import CondensedCrown.UpperIntegral

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit estimate_gap middle)

set_option maxRecDepth 4500

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {L N U V Z F H K w ε : ℝ}

def affordable (F H : ℝ) := 4 ≤ 27*F^2*(27/16)*(1-1189/2000000)^2*H
lemma pooling (hf : 0 < F) (hh : 0 < H) (hy : affordable F H)
    (hu : 0 ≤ U) (hz : 0 ≤ Z) (hw : 0 ≤ w) (hk : 0 ≤ K)
    (hd : (1-1189/2000000)*V ≤ U) :
    K^2*U*V*Z*w ≤ (27/16)*(1-1189/2000000)*(F*(K*U)+H*Z*w)^3 := by
  have h := mul_nonneg (sq_nonneg (F*(K*U)-2*H*Z*w))
    (show 0 ≤ 4*F*(K*U)+H*Z*w by positivity)
  unfold affordable at hy
  linarith only [h,mul_le_mul_of_nonneg_right hd (show 0 ≤ K^2*U*Z*w by positivity),
    mul_le_mul_of_nonneg_right hy (show 0 ≤ K^2*U^2*Z*w by positivity)]

lemma pooled_charge (hf : 0 < F) (hh : 0 < H) (hy : affordable F H)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : 0 < mass u s) (ht : 0 < mass v t)
    (hd : (1-1189/2000000)*density v t ≤ density u s) (hZ : Z = mass u p/mass u s)
    (hw : 0 ≤ w) (hk : 0 ≤ K) :
    root (K^2*(mass u p*w)) ≤ totalCost u s v t*(F*(K*density u s))+
      totalCost u s v t*(H*Z/mass v t)*w := by
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  have he := totalCost_pos hu hv hs ht
  have hx := den_pos hu hs
  have hz : 0 ≤ Z := by rw [hZ]; exact div_nonneg (mass_nn hu _) hs.le
  have hc : totalCost u s v t ^ 3 = 27/16*(1-1189/2000000)*(total u s)^2*(total v t)^2 := by
    rw [totalCost,mul_pow,mul_pow,price_eq,credit,credit,potential_cube hp.le,potential_cube hq.le]
  rw [mul_assoc (totalCost ..),← mul_add,show H*Z/mass v t*w=H*Z*(w/mass v t) by ring]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [root_cube (mul_nonneg (sq_nonneg _) (mul_nonneg (mass_nn hu p) hw)),mul_pow,hc]
  have hm := pooling hf hh hy hx.le hz (div_nonneg hw ht.le) hk hd
  have hx' : density u s*density v t*Z*(w/mass v t)*(total u s)^2*(total v t)^2 =
      mass u p*w := by rw [hZ]; unfold density; field_simp
  rw [← hx']
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ total u s^2*total v t^2 by positivity)]

variable [DecidableEq J]

def allowed (D : ℝ) := 216/1000000+D/(864/1000)
def columnFee (x D : ℝ) := 1-2/3*x^2+4*allowed D/x^2
def columnMin (x : ℝ) := 1-1105/1000*x^2-10*(1595/1000000)/x^2

lemma middle_payment (h : Axis v t N) (hd : deficit v t N ≤ 1189/1000000)
    {x : ℝ} (hx : 45/100 ≤ x) (hx' : x ≤ 90/100) :
    columnMin x ≤ cost v t N (large v t N x) := by
  have hq := estimate_gap h hx (by linarith only [hx'])
  have hx₀ : 0 < x := by linarith
  have ht := h.tail_size hx₀.le
  rw [h.gap_eq] at hq ht
  unfold CondensedZenith.Cost.allowance at hq
  unfold columnMin
  field_simp
  linarith only [hq,hd,sq_nonneg (x^2),mul_le_mul_of_nonneg_right ht hx₀.le]

lemma remaining_gap (h : Axis v t N) {x : ℝ} (hx : 65/100 ≤ x) (hx' : x ≤ 90/100) :
    x*gap v t N x ≤ allowed (extra v t N) := by
  let b := 24/1000/x
  have hx₀ : 0 < x := by linarith
  have hb : 0 < b := by unfold b; positivity
  have he : b*x = 24/1000 := by unfold b; field_simp
  have ht : 17*b ≤ x := by
    apply le_of_mul_le_mul_right _ hx₀
    linarith only [he,pow_le_pow_left₀ (by norm_num) hx 2]
  have ht' : x+b ≤ 1 := by linarith only [ht,hx']
  have ha : (x+b)*b^2*x ≤ 648/1000000 := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ b^2*x by positivity),
      congrArg (fun z => z^2) he]
  have hw := CondensedApex.Roll.symmetric_area (r := x) h hb (by linarith)
  have hh := h.reserve_mono (show 0 ≤ x+b by linarith) ht'
  have hl := h.reserve_mono (show (0:ℝ) ≤ 55/100 by norm_num) (show 55/100 ≤ x-b by linarith)
  rw [h.reserve_one] at hh
  rw [he] at hw
  unfold allowed extra deficit middle
  linarith only [hw,hh,hl,ha]

def safe : ℝ := 1-1189/1000000
lemma safe_pos : 0 < safe := by norm_num [safe]

lemma top_payment (h : Axis v t N) (hd : deficit v t N ≤ 1189/1000000)
    {x : ℝ} (hx : 65/100 ≤ x) (hx' : x ≤ 90/100) :
    cost v t N (large v t N x) +
      safe/(3*x^4)*(mass v (small v t N x)/mass v t) ≤ columnFee x (extra v t N) := by
  have hq := remaining_gap h hx hx'
  have hb := h.reserve_eq x
  have hx₀ : 0 < x := by linarith
  rw [h.gap_eq] at hb hq
  have hn := h.reserve_nn hx₀.le
  have hm := div_nonneg (mass_nn h.nn (small v t N x)) h.pos.le
  have hM := mul_le_mul_of_nonneg_right
    (show safe ≤ load v t N t by unfold safe; unfold deficit at hd; linarith only [hd]) hm
  have ht : load v t N t * (mass v (small v t N x)/mass v t) = load v t N (small v t N x) := by
    have := h.pos
    unfold load
    field_simp
  rw [ht] at hM
  unfold columnFee
  apply le_of_mul_le_mul_right _ (show 0 < 3*x^4 by positivity)
  rw [add_mul,mul_right_comm (safe/_),div_mul_cancel₀ _ (by positivity),sub_add_eq_add_sub]
  have hy : 4*allowed (extra v t N)/x^2*(3*x^4) = 12*allowed (extra v t N)*x^2 := by
    field_simp; ring
  linarith only [hb,hn,hM,mul_le_mul_of_nonneg_right hq (sq_nonneg x),hy]

end CondensedCrown.Cut
