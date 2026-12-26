import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit)
open CondensedApex.Roll (base bonus line slope3 slope_pos tangent)

set_option maxRecDepth 5000

variable {J : Type} {v : J → ℝ} {t l : Finset J}
  {R Z U w N : ℝ} {b : Ballot}

lemma Legal.percent (B : Legal b R) (hr : 0 < R) (hz : R ≤ Z) :
    0 ≤ b.reward Z ∧ 0 ≤ b.deduct Z ∧ 3/4*b.H*Z ≤ b.deduct Z*(safe/(3*b.x^4)) := by
  have ht := slope_pos B.pos.2.2.1
  have hb : line b.t 0 ≤ 0 := by
    have ht' := tangent (z := 0) B.pos.2.2.1 zero_lt_one zero_le_one
    apply nonpos_of_mul_nonpos_right _ (root_pos (show (0:ℝ) < 1 by norm_num))
    linarith only [ht']
  have hq : b.deduct R*Z ≤ b.deduct Z*R := by
    unfold Ballot.deduct line
    unfold line at hb
    linarith only [mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hz)]
  refine ⟨?_,?_,?_⟩
  · have h := B.reward.1
    unfold Ballot.reward bonus base line at h ⊢
    linarith only [h,mul_nonneg (sub_nonneg.mpr B.reward.2) (sub_nonneg.mpr hz)]
  · have h := B.cover.1
    unfold Ballot.deduct line at h ⊢
    linarith only [h,mul_nonneg ht.le (sub_nonneg.mpr hz)]
  apply le_of_mul_le_mul_right _ hr
  linarith only [mul_le_mul_of_nonneg_right hq (div_nonneg safe_pos.le
    (show 0 ≤ 3*b.x^4 by positivity)),mul_le_mul_of_nonneg_right B.cover.2 (hr.le.trans hz)]

lemma dense_formula (b : Ballot) (w Z D : ℝ) :
    (dense b).gain Z = base b.r Z ∧
    (dense b).net w Z D = base b.r Z+794/1000*b.reward Z-
      b.deduct Z*columnFee b.x D-b.H*Z/4-b.F*w/3 := by
  simp only [Rate.gain,Rate.net,dense,Ballot.deduct,Ballot.reward,bonus,base,line]
  constructor <;> ring

variable [DecidableEq J]

lemma fee_active (h : Axis v t N) {j : J} (hj : j ∈ t) :
    fee v t N j*b.active Z (load v t N t) (rad v t N j) =
      b.H*Z*(v j/mass v t) := by
  have hc := mass_scale h.rate h.length h.pos ({j} : Finset J)
  rw [← h.load_sum (singleton_subset_iff.mpr hj),sum_singleton,
    show mass v {j} = v j by simp [mass]] at hc
  rw [← hc,← h.link hj]
  unfold Ballot.active
  ring

lemma fraction_used (hv : Axis v t N) (hl : l ⊆ t) :
    ∑ j ∈ l, (v j/mass v t)*b.used (rad v t N j) ≤
      1/4+3/4*(mass v (small v t N b.x)/mass v t) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hl (fun j _ _ => mul_nonneg
    (div_nonneg (hv.nn _) hv.pos.le) (show 0 ≤ b.used (rad v t N j) by
      unfold Ballot.used; split <;> norm_num))) ?_
  have he (j : J) (_ : j ∈ t) :
      v j/mass v t*b.used (rad v t N j) = 1/4*(v j/mass v t)+
        3/4*(if rad v t N j ≤ b.x then v j/mass v t else 0) := by
    unfold Ballot.used
    split_ifs <;> first | ring1 | linarith
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,← sum_div,← sum_div]
  change 1/4*(mass v t/mass v t)+_ ≤ _
  rw [div_self hv.pos.ne',mul_one]
  exact le_rfl

lemma dense_quote (B : Legal b R) (h : Axis v t N) (hr : 0 < R) (hx : R ≤ Z)
    (hd : deficit v t N ≤ 1189/1000000) (hw : w ≤ 1/5) :
    let P := large v t N w
    let C := cost v t N P
    b.F*U+(∑ j ∈ P, fee v t N j*(1-b.prize Z (rad v t N j)+
      b.active Z (load v t N t) (rad v t N j)*b.used (rad v t N j))) ≤
      C-((dense b).gain Z*(C-1)+(dense b).net (3*U) Z (extra v t N)) := by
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
      fee v t N j*(1-b.prize Z (rad v t N j)+
        b.active Z (load v t N t) (rad v t N j)*b.used (rad v t N j)) =
      (1-base b.r Z)*fee v t N j-
        b.reward Z*(fee v t N j*turnOn (rad v t N j))+
        b.deduct Z*(fee v t N j*(if b.x < rad v t N j then 1 else 0))+
        b.H*Z*((v j/mass v t)*b.used (rad v t N j)) := by
    rw [mul_add,← mul_assoc _ (Ballot.active ..),fee_active h (large_sub w hj)]
    unfold Ballot.prize
    split_ifs <;> ring
  dsimp only
  rw [sum_congr rfl hex,sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← mul_sum,← mul_sum,hsum _ (by linarith only [hw,B.zone.1] : w ≤ b.x),sum_fee]
  obtain ⟨ha,hf,hf'⟩ := B.percent hr hx
  have hk := mul_le_mul_of_nonneg_left (fraction_used (b := b) (l := P) h (large_sub w))
    (mul_nonneg B.pos.2.2.2.1.le (hr.le.trans hx))
  have hm := mul_le_mul_of_nonneg_left (top_payment h hd B.zone.1 B.zone.2) hf
  have hq := mul_le_mul_of_nonneg_left (turned h hd hw) ha
  have hn := mul_le_mul_of_nonneg_right hf'
    (div_nonneg (mass_nn h.nn (small v t N b.x)) h.pos.le)
  have he := dense_formula b (3*U) Z (extra v t N)
  rw [he.1,he.2]
  unfold P at *
  linarith only [hk,hm,hq,hn]

end CondensedCrown.Cut
