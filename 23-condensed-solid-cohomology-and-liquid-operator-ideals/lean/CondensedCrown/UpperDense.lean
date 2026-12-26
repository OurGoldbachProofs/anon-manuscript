import CondensedCrown.UpperQuote
import CondensedCrown.UpperVote
import CondensedCrown.UpperCorners

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit)
open CondensedApex.Roll (Vote group_buy)

set_option maxRecDepth 5000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}
  {w : ℝ} {b : Ballot} {W : Band}

variable [DecidableEq J] [DecidableEq I]

lemma dense_offer (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (H : Three W b) (hp : p ⊆ s) (hc : p.card = 3)
    (hW' : 3*density u s ≤ W.hi)
    (hR : W.R ≤ mass u p/mass u s) (hw : w ≤ 1/5) :
    let P := large v t (factor u s) w
    let C := cost v t (factor u s) P
    let X := mass u p/mass u s
    let D := dense b
    Fits (block φ M z s P)
      ((C-(D.gain X*(C-1)+D.net (3*density u s) X (extra v t (factor u s))))*totalCost u s v t) := by
  let X := mass u p/mass u s
  let N := factor u s
  let Y := load v t N t
  let h := rad v t N
  let L := fun j => b.active X Y (h j)
  let P := large v t N w
  let B := totalCost u s v t
  let K := fun j => b.payment X (h j) (mass u s) (L j)
  have hb := balance hu hv
  have hn := (fund_bounds hu).1.trans (fund_bounds hu).2
  have hn' := (fund_bounds hv).1.trans (fund_bounds hv).2
  have hd : deficit v t N ≤ 1189/1000000 := by unfold N; linarith only [hb.small,hn]
  have htri (i) (hi : i ∈ p) : 2*u i ≤ mass u p := by
    have hm := individual hu (by linarith only [hb.small,hn']) (hp hi)
    have hh : 8024/1000*density u s ≤ mass u p/mass u s := by linarith only [hR,hW',H.triangle]
    linarith only [hm,(le_div_iff₀ hu.pos).mp hh]
  obtain ⟨i,i',i'',h₁,h₂,h₃,he⟩ := card_eq_three.mp hc
  have h₄ : i ∈ p := by simp [he]
  have h₅ : i' ∈ p := by simp [he]
  have h₆ : i'' ∈ p := by simp [he]
  have hm : mass u p = u i+u i'+u i'' := by simp [he,mass,h₁,h₂,h₃,← add_assoc]
  have hx : 0 ≤ X := div_nonneg (mass_nn hu.nn p) hu.pos.le
  have hy : 0 < Y := by unfold Y; unfold deficit at hd; linarith only [hd]
  have hy' : Y ≤ 1 := sub_nonneg.mp hn'
  have hg (j) (hj : j ∈ P) :
      Vote (u i) (u i') (u i'') (M i j) (M i' j) (M i'' j)
        (mass u (s \ p)) (root (mass u s)*L j) (K j) := by
    have hs (k) (hk : k ∈ p) := positive_of_bad hu.nn hu.rate hu.expensive k (hp hk)
    have hh : mass u (s \ p)+mass u p=mass u s := sum_sdiff hp
    refine H.legal.vote hu.pos (mass_nn hu.nn _)
      (by rw [← hm,mul_div_cancel₀ _ hu.pos.ne']) (by rw [← hm,hh])
      (hs _ h₄) (hs _ h₅) (hs _ h₆)
      (by linarith only [htri _ h₄,hm]) (by linarith only [htri _ h₅,hm])
      (by linarith only [htri _ h₆,hm]) (hM ..) (hM ..) (hM ..)
      (hv.rad_pos (large_sub w hj)).le (H.legal.coverage hx hy hy')
  have hs (j : J) : fee v t N j * B = root (mass u s)*root (v j) := by
    simpa only [cost,pay,sum_singleton,fee] using cost_total hu.length hv.length hu.pos ({j}:Finset J)
  have hfee (j) (hj : j ∈ P) :
      root (v j)*(root (mass u s)*L j) = B*(b.H*X/mass v t)*v j := by
    have he' := fee_active (b := b) (Z := X) hv (large_sub w hj)
    rw [← mul_assoc,mul_comm (root (v j)),← hs]
    unfold L Y h N
    rw [mul_right_comm _ B,he']
    ring
  have hcost (y) (hy : 0 ≤ y) :
      root (mass u p*y) ≤ B*(b.F*density u s)+B*(b.H*X/mass v t)*y := by
    have hh := pooled_charge H.legal.pos.2.2.2.2 H.legal.pos.2.2.2.1 H.legal.enough hu.nn hv.nn
      hu.pos hv.pos hb.compare (show X = mass u p/mass u s from rfl) hy zero_le_one
    simpa only [one_pow,one_mul] using hh
  have hpay := group_buy hu.nn hv.nn hφ hz hM h₁ h₂ h₃ he hp hcost hfee hg
  refine hpay.mono (le_trans ?_ (mul_le_mul_of_nonneg_right
    (dense_quote (U := density u s) H.legal hv H.good.span.2.2 hR hd hw) (totalCost_pos hu.nn hv.nn hu.pos hv.pos).le))
  rw [add_mul,sum_mul,sum_div,mul_comm (b.F*_)]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [mul_right_comm (fee ..) _ (totalCost ..),hs]
  unfold K Ballot.payment L Y N h
  exact le_of_eq (by ring)

end CondensedCrown.Cut
