import CondensedApex.UpperOffer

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

variable [DecidableEq I] [DecidableEq J]

lemma single_fee (hu : Axis u s (unitFee v t)) (hv : Axis v t (unitFee u s))
    (j : J) :
    fee v t (unitFee u s) j * budget u s v t = root (mass u s)*root (v j) := by
  have hh := fee_pay hu.length hv.length hu.pos ({j} : Finset J)
  simpa only [cost,pay,sum_singleton,fee] using hh

lemma dense_offer (hu : Axis u s (unitFee v t)) (hv : Axis v t (unitFee u s))
    (hd : 1-load v t (unitFee u s) t ≤ 594/1000000)
    (hbal : (1-297/1000000)*density v t ≤ density u s)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (H : Triple r a b R F) (hp : p ⊆ s) (hc : p.card = 3)
    (hR : R ≤ mass u p/mass u s) (htri : ∀ i ∈ p, 2*u i ≤ mass u p)
    (hw : w ≤ 49/100) :
    let P := large v t (unitFee u s) w
    let Q := cost v t (unitFee u s) P
    let X := mass u p/mass u s
    Fits (block φ M z s P)
      ((Q-(base r X*(Q-1)+saving3 r a b R F (density u s) X))*budget u s v t) := by
  let X := mass u p/mass u s
  let N := unitFee u s
  let Y := load v t N t
  let h := rad v t N
  let L := fun j => activity b R X Y (h j)
  let P := large v t N w
  let B := budget u s v t
  let K := fun j => payout r a b R X (h j) (mass u s) (L j)
  obtain ⟨i,i',i'',h₁,h₂,h₃,he⟩ := card_eq_three.mp hc
  have h₄ : i ∈ p := by simp [he]
  have h₅ : i' ∈ p := by simp [he]
  have h₆ : i'' ∈ p := by simp [he]
  have hm : mass u p = u i+u i'+u i'' := by simp [he,mass,h₁,h₂,h₃,← add_assoc]
  have hx : 0 ≤ X := div_nonneg (mass_nn hu.nn p) hu.pos.le
  have hy : 0 < Y := by unfold Y N; linarith only [hd]
  have hy' : Y ≤ 1 := by
    have hh := hv.reserve_nn zero_le_one
    rw [hv.reserve_one] at hh
    exact sub_nonneg.mp hh
  have hg (j) (_ : j ∈ P) :
      Vote (u i) (u i') (u i'') (M i j) (M i' j) (M i'' j)
        (mass u (s \ p)) (root (mass u s)*L j) (K j) := by
    have hs (k) (hk : k ∈ p) := positive_of_bad hu.nn hu.rate hu.expensive k (hp hk)
    have hh : mass u (s \ p)+mass u p=mass u s := sum_sdiff hp
    have hl := H.positive
    refine H.vote hu.pos hR (mass_nn hu.nn _)
      (by rw [← hm,mul_div_cancel₀ _ hu.pos.ne']) (by rw [← hm,hh])
      (hs _ h₄) (hs _ h₅) (hs _ h₆)
      (by linarith only [htri _ h₄,hm]) (by linarith only [htri _ h₅,hm])
      (by linarith only [htri _ h₆,hm]) (hM ..) (hM ..) (hM ..)
      (by unfold L activity; positivity) (fun hh => H.cover hx hy hy' hh)
  have hfee (j) (hj : j ∈ P) :
      root (v j)*(root (mass u s)*L j) = B*(charge b R*X/mass v t)*v j := by
    have he' := fee_activity (b := b) (R := R) (Z := X) hv (large_sub w hj)
    rw [← mul_assoc,mul_comm (root (v j)),← single_fee hu hv]
    unfold B L Y h N
    rw [mul_right_comm _ (budget ..),he']
    ring
  have hb := group_buy hu.nn hv.nn hφ hz hM h₁ h₂ h₃ he hp
    (fun _ hw => H.buy hu.nn hv.nn hu.pos hv.pos hbal (show X = _ from rfl) hw) hfee hg
  refine hb.mono (le_trans ?_ (mul_le_mul_of_nonneg_right
    (quote3 (U := density u s) H hv hx hd hw) (budget_pos hu.nn hv.nn hu.pos hv.pos).le))
  rw [add_mul,sum_mul,sum_div,mul_comm (F*_)]
  refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
  rw [mul_right_comm (fee ..) _ (budget ..),single_fee hu hv]
  unfold K payout L Y N h
  exact le_of_eq (by ring)

end CondensedApex.Roll
