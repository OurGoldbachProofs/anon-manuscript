import CondensedApex.UpperFund
import CondensedApex.UpperSparseFee

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}
  {r a b R F Z U V w N Y : ℝ}

variable [DecidableEq J]

lemma fee_use (hv : Axis v t N) (hl : l ⊆ t) :
    ∑ j ∈ l, (v j/mass v t)*useRate (rad v t N j) ≤
      1/4+3/4*(mass v (small v t N (3/4))/mass v t) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hl (fun j _ _ => mul_nonneg
    (div_nonneg (hv.nn _) hv.pos.le) (show 0 ≤ useRate (rad v t N j) by
      unfold useRate; split <;> norm_num))) ?_
  have he (j : J) (_ : j ∈ t) :
      v j/mass v t*useRate (rad v t N j) = 1/4*(v j/mass v t)+
        3/4*(if rad v t N j ≤ 3/4 then v j/mass v t else 0) := by
    unfold useRate
    split_ifs <;> first | ring1 | linarith
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,← sum_div,← sum_div]
  change 1/4*(mass v t/mass v t)+_ ≤ _
  rw [div_self hv.pos.ne',mul_one]
  exact le_rfl

lemma quote3 (H : Triple r a b R F) (hv : Axis v t N) (hz : 0 ≤ Z)
    (hd : 1-load v t N t ≤ 594/1000000) (hw : w ≤ 49/100) :
    let P := large v t N w
    let Q := cost v t N P
    F*U+(∑ j ∈ P, fee v t N j*(1-prize r a b R Z (rad v t N j)+
      activity b R Z (load v t N t) (rad v t N j)*useRate (rad v t N j))) ≤
      Q-(base r Z*(Q-1)+saving3 r a b R F U Z) := by
  let P := large v t N w
  have hsum (k : ℝ) (hk : w ≤ k) :
      (∑ j ∈ P, fee v t N j*(if k < rad v t N j then 1 else 0)) =
        cost v t N (large v t N k) := by
    have hh : large v t N k = P.filter (fun j => k < rad v t N j) := by
      ext j
      simp only [large,P,mem_filter]
      exact ⟨fun h => ⟨⟨h.1,hk.trans_lt h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [← sum_fee,hh,sum_filter]
    exact sum_congr rfl fun j _ => by split <;> simp
  have hex (j : J) (hj : j ∈ P) :
      fee v t N j*(1-prize r a b R Z (rad v t N j)+
        activity b R Z (load v t N t) (rad v t N j)*useRate (rad v t N j)) =
      (1-base r Z)*fee v t N j-
        bonus r a b R*(fee v t N j*(if 49/100 < rad v t N j then 1 else 0))+
        tariff b R*Z*(fee v t N j*(if 3/4 < rad v t N j then 1 else 0))+
        charge b R*Z*((v j/mass v t)*useRate (rad v t N j)) := by
    rw [mul_add,← mul_assoc _ (activity ..),fee_activity hv (large_sub w hj)]
    unfold prize
    split_ifs <;> ring
  dsimp only
  rw [sum_congr rfl hex,sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← mul_sum,← mul_sum,hsum _ hw,hsum _ (by linarith only [hw] : w ≤ 3/4),sum_fee]
  have hk := mul_le_mul_of_nonneg_left (fee_use (l := P) hv (large_sub w))
    (mul_nonneg H.positive.le hz)
  have hm := mul_le_mul_of_nonneg_left (high_fee hv hd) (mul_nonneg H.price.1.le hz)
  have hq := mul_le_mul_of_nonneg_left (lower_mid hv hd) H.price.2.le
  have hn := mul_nonneg (mul_nonneg H.price.1.le hz)
    (div_nonneg (mass_nn hv.nn (small v t N (3/4))) hv.pos.le)
  unfold saving3 charge
  unfold charge at hk
  unfold P at *
  norm_num at hk hm hq hn ⊢
  linarith only [hk,hm,hq,hn]

end CondensedApex.Roll
