import CondensedApex.UpperSparse

noncomputable section

namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}
  {m R l c H r N Z : ℝ}

lemma fees (B : Terms m R l c H r) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (hp : p ⊆ s) (hR : R ≤ mass u p / mass u s)
    {w : ℝ} (hw : w ≤ 3/4) (N : ℝ) :
    let X := mass u p / mass u s
    let U := mass u s
    let z := large v t N w
    let e := large v t N (3/4)
    (∑ j ∈ z, root (v j)*root (U-gain (activityFlag v t N j)*mass u p)) ≤
      root U * pay v z * (1-l*X) + root U * pay v e * ((l-c)*X) := by
  dsimp only
  have hle : mass u p ≤ mass u s := sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => hu i)
  have hh : large v t N (3/4) = (large v t N w).filter (fun j => 3/4 < rad v t N j) := by
    ext j
    simp only [large,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,hw.trans_lt h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [hh,pay,pay,sum_filter,mul_sum,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [activityFlag,CondensedFrontier.Price.gain,decide_eq_true_eq]
  split_ifs
  · linarith only [mul_le_mul_of_nonneg_left
      (B.high.estimate hs (mass_nn hu p) hle (by norm_num) B.Rpos hR) (root_nn (hv j))]
  linarith only [mul_le_mul_of_nonneg_left
    (B.low.estimate hs (mass_nn hu p) hle (by norm_num) B.Rpos hR) (root_nn (hv j))]

lemma Terms.charge_pos (B : Terms m R l c H r) : 0 < marginal l c :=
  div_pos (mul_pos (sub_pos.mpr B.slope) (by norm_num)) (by norm_num)

lemma Terms.linear (B : Terms m R l c H r) (hz : 0 ≤ Z) :
    Z ≤ (1-297/1000000)^2*(27/16)*(7*m^2)^2*(fixed l c H+marginal l c*Z)^3 := by
  have hp := B.discount
  have hb := B.charge_pos
  have ha := mul_nonneg (sq_nonneg (fixed l c H-2*marginal l c*Z))
    (show 0 ≤ fixed l c H+marginal l c*Z/4 by positivity)
  linarith only [mul_le_mul_of_nonneg_right B.split hz,mul_nonneg ha (sq_nonneg (7*m^2))]

lemma pooled (B : Terms m R l c H r) {k : ℕ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : 0 < mass u s) (ht : 0 < mass v t)
    (hz : 0 ≤ Z) (hbal : (1-297/1000000)*density v t ≤ density u s)
    (hw : 7*k*m^2*mass u s^2 ≤ total u s^2*mass u p) :
    root ((k:ℝ)^2*(mass u p*(mass v t*Z))) ≤ budget u s v t *
      (mass u p/mass u s)*(fixed l c H+marginal l c*Z) := by
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  have hc := budget_pos hu hv hs ht
  have hx := mass_nn hu p
  have ha := B.discount
  have hb := B.charge_pos
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [root_cube (by positivity),mul_pow,mul_pow,div_pow,budget_cube hp.le hq.le,
    ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold density at hbal
  field_simp at hbal
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have he := pow_le_pow_left₀ (show 0 ≤ 7*k*m^2*mass u s^2 by positivity) hw 2
  linarith only [mul_le_mul_of_nonneg_right hbal
      (show 0 ≤ (k:ℝ)^2*mass u p*Z*mass u s^3 by positivity),
    mul_le_mul_of_nonneg_right (B.linear hz)
      (show 0 ≤ (k:ℝ)^2*mass u p*total v t^2*mass u s^4 by positivity),
    mul_le_mul_of_nonneg_right he
      (show 0 ≤ mass u p*total v t^2*(fixed l c H+marginal l c*Z)^3 by positivity)]

variable [DecidableEq J]

lemma high_fee (hv : Axis v t N) (hd : 1-load v t N t ≤ 594/1000000) :
    cost v t N (large v t N (3/4)) +
      (1-594/1000000)/(3*(3/4)^4)*(mass v (small v t N (3/4))/mass v t) ≤
      1-2/3*(3/4)^2+4*(95/100000)/(3/4)^2 := by
  have hq := local_arc hv hd (r := 3/4) (by norm_num) (by norm_num)
  have he := hv.reserve_eq (3/4)
  rw [hv.gap_eq] at he
  have hn := hv.reserve_nn (r := 3/4) (by norm_num)
  have hm := div_nonneg (mass_nn hv.nn (small v t N (3/4))) hv.pos.le
  have hM := mul_le_mul_of_nonneg_right
    (show 1-594/1000000 ≤ load v t N t by linarith only [hd]) hm
  rw [← mass_scale hv.rate hv.length hv.pos,mul_div_cancel₀ _ (show load v t N t ≠ 0 by
    linarith only [hd])] at hM
  rw [mass_scale hv.rate hv.length hv.pos] at hM
  rw [hv.gap_eq] at hq
  norm_num at he hq hn hM ⊢
  linarith only [he,hq,hn,hM]

lemma funding (B : Terms m R l c H r) (hv : Axis v t N)
    (hd : 1-load v t N t ≤ 594/1000000) :
    fixed l c H + marginal l c * utilization v t N +
      (l-c)*cost v t N (large v t N (3/4)) ≤ l*(1-H) := by
  have hs := high_fee hv hd
  unfold fixed utilization marginal
  have hh := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr B.slope.le)
  norm_num at hh ⊢
  linarith only [hh]

variable [DecidableEq I]

lemma column_offer (hu : Axis u s (unitFee v t)) (hv : Axis v t (unitFee u s))
    (hd : 1-load v t (unitFee u s) t ≤ 594/1000000)
    (hbal : (1-297/1000000)*density v t ≤ density u s)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (B : Terms m R l c H r) (k : ℕ) (hp : p ⊆ s) (hc : p.card = 7*k)
    (hR : R ≤ mass u p / mass u s)
    (hm : 7*k*m^2*mass u s^2 ≤ total u s^2*mass u p) {w : ℝ} (hw : w ≤ 3/4) :
    let P := large v t (unitFee u s) w
    let Q := cost v t (unitFee u s) P
    Fits (block φ M z s P)
      ((Q-l*(mass u p/mass u s)*(Q-1+H))*budget u s v t) := by
  have hg : 0 ≤ mass u p/mass u s := div_nonneg (mass_nn hu.nn p) hu.pos.le
  have hq := (budget_pos hu.nn hv.nn hu.pos hv.pos).le
  have ht := utilization_nn hv.nn t (unitFee u s)
  have ha := pooled B hu.nn hv.nn hu.pos hv.pos ht hbal hm
  have hr := fees B hu.nn hv.nn hu.pos hp hR (t := t) hw (unitFee u s)
  have he := used_mass hv.nn hv.pos (large_sub (u := v) (L := unitFee u s) (s := t) w) (unitFee u s)
  have hh := pack_all hu.nn hv.nn hφ hz hM k hc hp (mul_nonneg hv.pos.le ht) he
  refine hh.mono ((add_le_add ha hr).trans ?_)
  rw [← fee_pay hu.length hv.length hu.pos,← fee_pay hu.length hv.length hu.pos]
  linarith only [mul_le_mul_of_nonneg_right (funding B hv hd) (mul_nonneg hg hq)]

end CondensedApex.Roll
