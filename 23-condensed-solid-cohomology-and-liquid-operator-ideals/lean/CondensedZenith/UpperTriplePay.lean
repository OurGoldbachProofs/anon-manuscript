import CondensedZenith.UpperCharge

noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total charge
open CondensedFrontier.Price hiding charge
open CondensedApex.Roll (Triple base bonus tariff line slope3 charge useRate prize payout
  fee_activity fee_use Vote group_buy)

set_option maxRecDepth 5000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}
  {r a b F Z U w N Q : ℝ} {W : Window}

variable [DecidableEq J]

lemma dense_quote (H : Three W r a b F Q) (h : Axis v t N) (hz : 0 ≤ Z)
    (hd : deficit v t N ≤ 88/100000) (hd' : deficit v t N ≤ W.d) (hw : w ≤ 49/100) :
    let P := large v t N w
    let C := cost v t N P
    let D := dense r a b W.R Q W.eps F
    F*U+(∑ j ∈ P, fee v t N j*(1-prize r a b W.R Z (rad v t N j)+
      CondensedApex.Roll.activity b W.R Z (load v t N t) (rad v t N j)*useRate (rad v t N j))) ≤
      C-(D.gain Z*(C-1)+D.net (3*U) Z) := by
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
      fee v t N j*(1-prize r a b W.R Z (rad v t N j)+
        CondensedApex.Roll.activity b W.R Z (load v t N t) (rad v t N j)*useRate (rad v t N j)) =
      (1-base r Z)*fee v t N j-
        bonus r a b W.R*(fee v t N j*(if 49/100 < rad v t N j then 1 else 0))+
        tariff b W.R*Z*(fee v t N j*(if 3/4 < rad v t N j then 1 else 0))+
        charge b W.R*Z*((v j/mass v t)*useRate (rad v t N j)) := by
    rw [mul_add,← mul_assoc _ (CondensedApex.Roll.activity ..),fee_activity h (large_sub w hj)]
    unfold prize
    split_ifs <;> ring
  dsimp only
  rw [sum_congr rfl hex,sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← mul_sum,← mul_sum,hsum _ hw,hsum _ (by linarith only [hw] : w ≤ 3/4),sum_fee]
  have hk := mul_le_mul_of_nonneg_left (fee_use (l := P) h (large_sub w))
    (mul_nonneg H.triple.positive.le hz)
  have hε := budget_split H.valid hd'
  have hm := mul_le_mul_of_nonneg_left (top_payment h hd hε) (mul_nonneg H.triple.price.1.le hz)
  have hq := mul_le_mul_of_nonneg_left (H.width.trans (middle_payment h hε)) H.triple.price.2.le
  have hm' : mass v (small v t N (3/4))/mass v t ≤ 1 := by
    rw [div_le_one h.pos]
    exact sum_le_sum_of_subset_of_nonneg (small_sub _) (fun j _ _ => h.nn j)
  have hn := mul_le_mul_of_nonneg_left hm' (mul_nonneg H.triple.price.1.le hz)
  have hp := mul_nonneg H.triple.price.1.le hz
  simp only [Rebate.net,Rebate.gain,dense,base,line]
  unfold charge at hk ⊢
  unfold P at *
  norm_num at hk hm hq hn ⊢
  linarith only [hk,hm,hq,hn,hp]

variable [DecidableEq I]

lemma dense_offer (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (H : Three W r a b F Q) (hp : p ⊆ s) (hc : p.card = 3)
    (hW : W.lo ≤ 3*density u s) (hW' : 3*density u s ≤ W.hi)
    (hR : W.R ≤ mass u p/mass u s) (hw : w ≤ 49/100) :
    let P := large v t (factor u s) w
    let C := cost v t (factor u s) P
    let X := mass u p/mass u s
    let D := dense r a b W.R Q W.eps F
    Fits (block φ M z s P)
      ((C-(D.gain X*(C-1)+D.net (3*density u s) X))*totalCost u s v t) := by
  let X := mass u p/mass u s
  let N := factor u s
  let Y := load v t N t
  let h := rad v t N
  let L := fun j => CondensedApex.Roll.activity b W.R X Y (h j)
  let P := large v t N w
  let B := totalCost u s v t
  let K := fun j => payout r a b W.R X (h j) (mass u s) (L j)
  have hb := balance hu hv
  have hn := (bank_bounds hu).1.trans (bank_bounds hu).2
  have hn' := (bank_bounds hv).1.trans (bank_bounds hv).2
  have hd : deficit v t N ≤ 88/100000 := by unfold N; linarith only [hb.small,hn]
  have hd' : deficit v t N ≤ W.d := by
    unfold N
    linarith only [hb.small,hb.first,H.spend,
      pow_le_pow_left₀ H.valid.span.1.le hW 2]
  have htri (i) (hi : i ∈ p) : 2*u i ≤ mass u p := by
    have hm := individual hu (by linarith only [hb.small,hn']) (hp hi)
    have hh : 802/100*density u s ≤ mass u p/mass u s := by linarith only [hR,hW',H.triangle]
    linarith only [hm,(le_div_iff₀ hu.pos).mp hh]
  obtain ⟨i,i',i'',h₁,h₂,h₃,he⟩ := card_eq_three.mp hc
  have h₄ : i ∈ p := by simp [he]
  have h₅ : i' ∈ p := by simp [he]
  have h₆ : i'' ∈ p := by simp [he]
  have hm : mass u p = u i+u i'+u i'' := by simp [he,mass,h₁,h₂,h₃,← add_assoc]
  have hx : 0 ≤ X := div_nonneg (mass_nn hu.nn p) hu.pos.le
  have hy : 0 < Y := by unfold Y; unfold deficit at hd; linarith only [hd]
  have hy' : Y ≤ 1 := sub_nonneg.mp hn'
  have hg (j) (_ : j ∈ P) :
      Vote (u i) (u i') (u i'') (M i j) (M i' j) (M i'' j)
        (mass u (s \ p)) (root (mass u s)*L j) (K j) := by
    have hs (k) (hk : k ∈ p) := positive_of_bad hu.nn hu.rate hu.expensive k (hp hk)
    have hh : mass u (s \ p)+mass u p=mass u s := sum_sdiff hp
    have hl := H.triple.positive
    refine H.triple.vote hu.pos hR (mass_nn hu.nn _)
      (by rw [← hm,mul_div_cancel₀ _ hu.pos.ne']) (by rw [← hm,hh])
      (hs _ h₄) (hs _ h₅) (hs _ h₆)
      (by linarith only [htri _ h₄,hm]) (by linarith only [htri _ h₅,hm])
      (by linarith only [htri _ h₆,hm]) (hM ..) (hM ..) (hM ..)
      (by unfold L CondensedApex.Roll.activity; positivity) (fun hh => H.triple.cover hx hy hy' hh)
  have hs (j : J) : fee v t N j * B = root (mass u s)*root (v j) := by
    simpa only [cost,pay,sum_singleton,fee] using cost_total hu.length hv.length hu.pos ({j}:Finset J)
  have hfee (j) (hj : j ∈ P) :
      root (v j)*(root (mass u s)*L j) = B*(charge b W.R*X/mass v t)*v j := by
    have he' := fee_activity (b := b) (R := W.R) (Z := X) hv (large_sub w hj)
    rw [← mul_assoc,mul_comm (root (v j)),← hs]
    unfold L Y h N
    rw [mul_right_comm _ B,he']
    ring
  have hcost (y) (hy : 0 ≤ y) :
      root (mass u p*y) ≤ B*(F*density u s)+B*(charge b W.R*X/mass v t)*y := by
    have hh := pooled_charge H.triple.pos.2.2.2.2 H.triple.positive H.cost hu.nn hv.nn
      hu.pos hv.pos hb.compare (show X = mass u p/mass u s from rfl) hy zero_le_one
    simpa only [one_pow,one_mul] using hh
  have hpay := group_buy hu.nn hv.nn hφ hz hM h₁ h₂ h₃ he hp hcost hfee hg
  refine hpay.mono (le_trans ?_ (mul_le_mul_of_nonneg_right
    (dense_quote (U := density u s) H hv hx hd hd' hw) (totalCost_pos hu.nn hv.nn hu.pos hv.pos).le))
  rw [add_mul,sum_mul,sum_div,mul_comm (F*_)]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [mul_right_comm (fee ..) _ (totalCost ..),hs]
  unfold K payout L Y N h
  exact le_of_eq (by ring)

end CondensedZenith.Cost
