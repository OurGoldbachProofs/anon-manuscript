import CondensedFrontier.PriceRate
import CondensedFrontier.PricePool

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {a b m H r R N Z : ℝ}

lemma saving_pos (hR : 0 ≤ R) : 0 < saving (5/16) R := by unfold saving; positivity

lemma diff_pos (hR : 0 ≤ R) : 0 < diff R := by
  unfold diff saving
  linarith only [hR]

lemma Band.charge_pos (h : Band a b m H r R) : 0 < charge R :=
  div_pos (mul_pos (diff_pos h.rpos.le) (by norm_num [delta])) (by norm_num)

lemma Band.tangent (h : Band a b m H r R) (hz : 0 ≤ Z) :
    Z ≤ (1-delta)^2*(27/16)*(7*m^2)^2*(fixedFee R H+charge R*Z)^3 := by
  have hp := h.discount
  have hb := h.charge_pos
  have ha := mul_nonneg (sq_nonneg (fixedFee R H-2*charge R*Z))
    (show 0 ≤ fixedFee R H +charge R*Z/4 by positivity)
  linarith only [mul_le_mul_of_nonneg_right h.split hz,
    mul_nonneg ha (show 0 ≤ (1-delta)^2*(7*m^2)^2 by positivity)]

lemma Band.atom_bound (h : Band a b m H r R) {P Q U V X k : ℝ}
    (hp : 0 < P) (hu : 0 < U) (hx : 0 ≤ X) (hz : 0 ≤ Z)
    (hbal : (1-delta)*V*P^2 ≤ U*Q^2)
    (hbig : 7*k*m^2*U^2 ≤ P^2*X) (hk : 0 ≤ k) :
    k^2*(X*(V*Z))*U^3 ≤
    (27/16*(1-delta)*P^2*Q^2)*X^3*(fixedFee R H+charge R*Z)^3 := by
  have he := pow_le_pow_left₀ (show 0 ≤ 7*k*m^2*U^2 by positivity) hbig 2
  have hp' := h.discount
  have hz' := h.charge_pos
  have hn : 0 < 1-delta := by norm_num [delta]
  apply le_of_mul_le_mul_left _ (show 0 < (1-delta)*P^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hbal (show 0 ≤ k^2*X*Z*U^3 by positivity),
    mul_le_mul_of_nonneg_right (h.tangent hz) (show 0 ≤ k^2*X*Q^2*U^4 by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ X*Q^2*(1-delta)^2*(fixedFee R H+charge R*Z)^3 by positivity)]

lemma charge_atoms (B : Band a b m H r R) {k : ℕ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : 0 < mass u s) (ht : 0 < mass v t)
    (hz : 0 ≤ Z) (hbal : (1-delta)*density v t ≤ density u s)
    (hw : 7*k*m^2*mass u s^2 ≤ total u s^2*mass u p) :
    root ((k:ℝ)^2*(mass u p*(mass v t*Z))) ≤ limit u s v t *
      (mass u p/mass u s)*(fixedFee R H+charge R*Z) := by
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  have hc := limit_gt hu hv hs ht
  have hx := mass_nn hu p
  have ha := B.discount
  have hb := B.charge_pos
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [root_cube (by positivity),mul_pow,mul_pow,div_pow,limit_cube hp.le hq.le,
    ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply B.atom_bound hp hs hx hz _ hw (by positivity)
  unfold density at hbal
  field_simp at hbal
  linarith only [hbal]

def activityFlag (v : J → ℝ) (t : Finset J) (N : ℝ) (j : J) : Bool :=
  decide (3/4 < rad v t N j)
def utilization (v : J → ℝ) (t : Finset J) (N : ℝ) :=
  1-35/64+35/64*(mass v (small v t N (3/4))/mass v t)

lemma utilization_nn (hv : ∀ j, 0 ≤ v j) (t : Finset J) (N : ℝ) : 0 ≤ utilization v t N :=
  add_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (div_nonneg (mass_nn hv _) (mass_nn hv _)))

lemma used_mass (hv : ∀ j, 0 ≤ v j) (ht : 0 < mass v t) (hl : l ⊆ t) (N : ℝ) :
    ∑ j ∈ l, v j * active (activityFlag v t N j) ≤ mass v t*utilization v t N := by
  refine (sum_le_sum_of_subset_of_nonneg hl (fun j _ _ => mul_nonneg (hv j)
    (show 0 ≤ active (activityFlag v t N j) by cases activityFlag v t N j <;> norm_num [active]))).trans ?_
  have he (j : J) (_ : j ∈ t) :
      v j * active (activityFlag v t N j) = (1-35/64)*v j +
        35/64*(if rad v t N j ≤ 3/4 then v j else 0) := by
    unfold activityFlag active
    simp only [decide_eq_true_eq]
    split_ifs <;> first | ring1 | linarith
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter]
  unfold utilization
  rw [mul_add,mul_left_comm (mass v t) (35/64:ℝ),mul_div_cancel₀ _ ht.ne']
  unfold small mass
  exact le_of_eq (by ring)

variable [DecidableEq J]

lemma shared (B : Band a b m H r R) (hv : Axis v t N)
    (hd : 1-load v t N t ≤ 21/100000) :
    fixedFee R H + charge R * utilization v t N +
      diff R * cost v t N (large v t N (3/4)) ≤ saving (5/16) R*(1-H) := by
  have hq := hv.local_gap hd (r := 3/4) (by norm_num) (by norm_num)
  have he := hv.reserve_eq (3/4)
  rw [hv.gap_eq] at he
  have hn := hv.reserve_nn (r := 3/4) (by norm_num)
  have hm := div_nonneg (mass_nn hv.nn (small v t N (3/4))) hv.pos.le
  have hM := mul_le_mul_of_nonneg_right
    (show 1-2*delta ≤ load v t N t by unfold delta; linarith only [hd]) hm
  rw [← mass_scale hv.rate hv.length hv.pos,mul_div_cancel₀ _ (show load v t N t ≠ 0 by
    linarith only [hd])] at hM
  rw [mass_scale hv.rate hv.length hv.pos] at hM
  have hs : cost v t N (large v t N (3/4)) +
      (1-2*delta)/(3*(3/4)^4)*(mass v (small v t N (3/4))/mass v t) ≤
      1-2/3*(3/4)^2+4*(48/100000)/(3/4)^2 := by
    rw [hv.gap_eq] at hq
    norm_num [delta] at he hq hn hM ⊢
    linarith only [he,hq,hn,hM]
  unfold fixedFee utilization charge
  have hh := mul_le_mul_of_nonneg_left hs (diff_pos B.rpos.le).le
  norm_num [delta] at hh ⊢
  linarith only [hh]

end CondensedFrontier.Price
