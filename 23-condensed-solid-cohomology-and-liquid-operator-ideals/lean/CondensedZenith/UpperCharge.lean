import CondensedZenith.UpperCorners

noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4500

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {L N U V Z F H K w ε : ℝ}

lemma pooling (hf : 0 < F) (hh : 0 < H) (hy : affordable F H)
    (hu : 0 ≤ U) (hz : 0 ≤ Z) (hw : 0 ≤ w) (hk : 0 ≤ K)
    (hd : (1-44/100000)*V ≤ U) :
    K^2*U*V*Z*w ≤ (27/16)*(1-44/100000)*(F*(K*U)+H*Z*w)^3 := by
  have h := mul_nonneg (sq_nonneg (F*(K*U)-2*H*Z*w))
    (show 0 ≤ 4*F*(K*U)+H*Z*w by positivity)
  unfold affordable at hy
  linarith only [h,mul_le_mul_of_nonneg_right hd (show 0 ≤ K^2*U*Z*w by positivity),
    mul_le_mul_of_nonneg_right hy (show 0 ≤ K^2*U^2*Z*w by positivity)]

lemma pooled_charge (hf : 0 < F) (hh : 0 < H) (hy : affordable F H)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : 0 < mass u s) (ht : 0 < mass v t)
    (hd : (1-44/100000)*density v t ≤ density u s) (hZ : Z = mass u p/mass u s)
    (hw : 0 ≤ w) (hk : 0 ≤ K) :
    root (K^2*(mass u p*w)) ≤ totalCost u s v t*(F*(K*density u s))+
      totalCost u s v t*(H*Z/mass v t)*w := by
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  have he := totalCost_pos hu hv hs ht
  have hx := den_pos hu hs
  have hz : 0 ≤ Z := by rw [hZ]; exact div_nonneg (mass_nn hu _) hs.le
  have hc : totalCost u s v t ^ 3 = 27/16*(1-44/100000)*(total u s)^2*(total v t)^2 := by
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

lemma top_payment (h : Axis v t N) (hd : deficit v t N ≤ 88/100000)
    (he : allowance (deficit v t N) ≤ ε) :
    cost v t N (large v t N (3/4)) +
      (99912/100000)/(3*(3/4)^4)*(mass v (small v t N (3/4))/mass v t) ≤ topFee ε := by
  have hq := (estimate_gap h (r := 3/4) (by norm_num) (by norm_num)).trans he
  have hb := h.reserve_eq (3/4)
  rw [h.gap_eq] at hb hq
  have hn := h.reserve_nn (r := 3/4) (by norm_num)
  have hm := div_nonneg (mass_nn h.nn (small v t N (3/4))) h.pos.le
  unfold deficit at hd
  have hM := mul_le_mul_of_nonneg_right
    (show 99912/100000 ≤ load v t N t by linarith only [hd]) hm
  rw [← mass_scale h.rate h.length h.pos,mul_div_cancel₀ _ (show load v t N t ≠ 0 by
    linarith only [hd])] at hM
  rw [mass_scale h.rate h.length h.pos] at hM
  norm_num [topFee] at hb hq hn hM ⊢
  linarith only [hb,hq,hn,hM]

lemma middle_payment (h : Axis v t N) (he : allowance (deficit v t N) ≤ ε) :
    1-1105/1000*(49/100)^2-10*ε/(49/100)^2 ≤ cost v t N (large v t N (49/100)) := by
  have hq := (estimate_gap h (r := 49/100) (by norm_num) (by norm_num)).trans he
  have ht := h.tail_size (r := 49/100) (by norm_num)
  rw [h.gap_eq] at hq ht
  norm_num at hq ht ⊢
  linarith only [hq,ht]

omit [DecidableEq J] in
lemma budget_split {W : Window} {A : Rebate} (h : Valid W A)
    (h' : deficit v t N ≤ W.d) : allowance (deficit v t N) ≤ W.eps := by
  apply le_trans _ h.budget
  unfold allowance
  linarith only [h']

end CondensedZenith.Cost
