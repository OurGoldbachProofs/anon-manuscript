import CondensedAnalytic.OperatorIdeals.C1PackAll

/-! The rectangular estimate. A single induction handles row removal,
column removal and non-coordinate compression followed by column removal. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.LiquidTheory.Price Finset
variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}

lemma by_cols (hv : ∀ j, 0 ≤ v j) (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i) :
    Fits (block φ C z s t) (pay v t * root (mass u s)) := by
  rw [pay,sum_mul]
  refine (bill_root hv hz (column φ C s) t).mono ?_
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (root_mono (norm_nonneg _) ((column_norm hφ s j).trans
      (sum_le_sum fun i hi => hC i hi j hj))) (root_nn (hv j))

lemma by_rows (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i) :
    Fits (block φ C z s t) (pay u s * root (mass v t)) := by
  have he : block φ C z s t =
      ∑ i ∈ s, (φ i).smulRight (∑ j ∈ t, C i j • z j) := by
    ext x
    simp only [block,bill,column,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply,smul_sum,sum_smul,smul_eq_mul,smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]
  rw [he,pay,sum_mul]
  refine Fits.sum _ _ _ fun i hi => ?_
  rw [← root_mul (hu _) (mass_nn hv _)]
  refine (Fits.atom ..).mono (root_mono (by positivity) ?_)
  apply (mul_le_of_le_one_left (norm_nonneg _) (hφ i)).trans
  rw [mass,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (hC i hi j hj) (hz j) (norm_nonneg _) (hu i)

set_option maxRecDepth 4000 in
lemma improved_pos : 0 < improved :=
  mul_pos (root_pos (by norm_num : (0:ℝ) < 27/16)) (by norm_num : (0:ℝ) < 1 - 1 / 10^120)

lemma groupCost_nn {P U : ℝ} (hU : 0 ≤ U) : 0 ≤ groupCost P U := by
  unfold groupCost extra
  exact div_nonneg (by positivity) (root_nn hU)

theorem finiteBlock (h : Selection) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i, ∀ j, |C i j| ≤ u i) (s : Finset I) (t : Finset J) :
    Fits (block φ C z s t) (improved * credit u s * credit v t) := by
  classical
  have hn : 0 ≤ improved * credit u s * credit v t :=
    mul_nonneg (mul_nonneg improved_pos.le (credit_nn ..)) (credit_nn ..)
  rcases (mass_nn hu s).eq_or_lt with he|hs
  · have hh := by_cols hv hφ hz (s := s) (t := t) (fun i _ j _ => hC i j)
    rw [← he,root_zero,mul_zero] at hh
    exact hh.mono hn
  rcases (mass_nn hv t).eq_or_lt with he|ht
  · have hh := by_rows hu hv hφ hz (s := s) (t := t) (fun i _ j _ => hC i j)
    rw [← he,root_zero,mul_zero] at hh
    exact hh.mono hn
  rcases h hu hv hs ht with ⟨p,hp,he,hk⟩|⟨p,hp,he,hk⟩|⟨hl,hm,p,hp,he,hk⟩
  · have hc := card_lt_card (sdiff_ssubset hp he)
    have hi := finiteBlock h hu hv hφ hz hC (s \ p) t
    rw [block_rows hp]
    refine ((by_rows hu hv hφ hz (fun i _ j _ => hC i j)).add hi).mono ?_
    linarith only [hk]
  · have hc := card_lt_card (sdiff_ssubset hp he)
    have hi := finiteBlock h hu hv hφ hz hC s (t \ p)
    rw [block_cols hp]
    refine ((by_cols hv hφ hz (fun i _ j _ => hC i j)).add hi).mono ?_
    linarith only [hk]
  have hc := card_lt_card (sdiff_ssubset hp he)
  have hi := finiteBlock h hu hv hφ hz hC s (t \ p)
  rw [block_cols hp]
  refine ((compressed hu hv hφ hz (fun i _ j _ => hC i j) hs hl hm).add hi).mono ?_
  have hg := root_mono (mass_nn hv p)
    (show mass v p ≤ mass v t from sum_le_sum_of_subset_of_nonneg hp (fun j _ _ => hv j))
  linarith only [hk,mul_le_mul_of_nonneg_left hg (groupCost_nn (P := total u s) hs.le)]
termination_by s.card+t.card
decreasing_by all_goals omega

end CondensedAnalytic.OperatorIdeals.C1
