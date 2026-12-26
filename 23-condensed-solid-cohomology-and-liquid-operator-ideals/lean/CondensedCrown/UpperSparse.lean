import CondensedCrown.UpperCorners

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedZenith.Cost (deficit)

set_option maxRecDepth 5000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}
  {l c F w N : ℝ} {W : Band}

lemma seven_residual (H : Seven W l c F) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (hp : p ⊆ s) (hR : W.R ≤ mass u p / mass u s)
    (hw : w ≤ 3/4) (N : ℝ) :
    let X := mass u p / mass u s
    let U := mass u s
    let P := large v t N w
    let B := large v t N (3/4)
    (∑ j ∈ P, root (v j)*root (U-gain (activityFlag v t N j)*mass u p)) ≤
      root U * pay v P * (1-l*X) + root U * pay v B * ((l-c)*X) := by
  dsimp only
  have hle : mass u p ≤ mass u s := sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => hu i)
  have hh : large v t N (3/4) = (large v t N w).filter (fun j => 3/4 < rad v t N j) := by
    ext j
    simp only [large,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,hw.trans_lt h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [hh,pay,pay,sum_filter,mul_sum,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hr := H.good.span.2.2
  simp only [activityFlag,CondensedFrontier.Price.gain,decide_eq_true_eq]
  split_ifs
  · linarith only [mul_le_mul_of_nonneg_left
      (H.high.estimate hs (mass_nn hu p) hle (by norm_num) hr hR) (root_nn (hv j))]
  linarith only [mul_le_mul_of_nonneg_left
    (H.low.estimate hs (mass_nn hu p) hle (by norm_num) hr hR) (root_nn (hv j))]

variable [DecidableEq J]

lemma seven_payment (H : Seven W l c F) (h : Axis v t N)
    (hd : deficit v t N ≤ 1189/1000000) :
    sevenRate l c * utilization v t N + (l-c)*cost v t N (large v t N (3/4)) ≤
    (l-c)*columnFee (3/4) (extra v t N) + sevenRate l c*(1-35/64) := by
  have he := top_payment h hd (x := 3/4) (by norm_num) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr H.cost.2.1.le)
  have hm := mul_nonneg (sub_nonneg.mpr H.cost.2.1.le)
    (div_nonneg (mass_nn h.nn (small v t N (3/4))) h.pos.le)
  unfold sevenRate safe utilization
  unfold safe at he hh
  norm_num at hh ⊢
  linarith only [hh,hm]

variable [DecidableEq I]

lemma sparse_offer (hu : Axis u s (factor v t)) (hv : Axis v t (factor u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (H : Seven W l c F) (k : ℕ) (hp : p ⊆ s) (hc : p.card = 7*k)
    (hR : W.R ≤ mass u p/mass u s) (hw : w ≤ 3/4) :
    let P := large v t (factor u s) w
    let C := cost v t (factor u s) P
    let X := mass u p/mass u s
    let D := sparse l c F
    Fits (block φ M z s P)
      ((C-(D.gain X*(C-1)+D.net (↑(7*k)*density u s) X (extra v t (factor u s))))*totalCost u s v t) := by
  let N := factor u s
  let X := mass u p/mass u s
  have hh : 0 < sevenRate l c := div_pos (mul_pos
    (sub_pos.mpr H.cost.2.1) safe_pos) (by norm_num)
  have hq := (totalCost_pos hu.nn hv.nn hu.pos hv.pos).le
  have hx : 0 ≤ X := div_nonneg (mass_nn hu.nn p) hu.pos.le
  have ht := utilization_nn hv.nn t N
  have hb := balance hu hv
  have hm := (fund_bounds hu).1.trans (fund_bounds hu).2
  have hd : deficit v t N ≤ 1189/1000000 := by unfold N; linarith only [hb.small,hm]
  have ha := pooled_charge H.cost.1 hh H.cost.2.2 hu.nn hv.nn hu.pos hv.pos hb.compare
    (show X = _ from rfl) (mul_nonneg hv.pos.le ht) (Nat.cast_nonneg k)
  rw [← mul_assoc (totalCost .. * _) (mass v t),mul_assoc (totalCost ..) _ (mass v t),
    div_mul_cancel₀ _ hv.pos.ne'] at ha
  have hr := seven_residual H hu.nn hv.nn hu.pos hp hR (t := t) hw N
  have he := used_mass hv.nn hv.pos (large_sub (u := v) (L := N) (s := t) w) N
  have hf := pack_all hu.nn hv.nn hφ hz hM k hc hp (mul_nonneg hv.pos.le ht) he
  refine hf.mono ((add_le_add ha hr).trans ?_)
  rw [← cost_total hu.length hv.length hu.pos,← cost_total hu.length hv.length hu.pos]
  simp only [Rate.net,Rate.gain,sparse,N,X,Nat.cast_mul,Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_right (seven_payment H hv hd) (mul_nonneg hx hq)
  unfold X at h
  linarith only [h]

end CondensedCrown.Cut
