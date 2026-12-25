import CondensedDeep.UpperCuts

/-! Removing a rectangle with the new price. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}

lemma force_profile [DecidableEq I] [DecidableEq J]
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hU : 0 < mass u s) (hV : 0 < mass v t)
    (ha : Bad u s (rateAt (total v t) (mass v t)) 0)
    (hb : Bad v t (rateAt (total u s) (mass u s)) 0) :
    Profile u s (rateAt (total v t) (mass v t)) (total u s) (mass u s) := by
  have hP := total_pos hu hU
  have hQ := total_pos hv hV
  refine make_profile hu hP hU (rate_positive hQ hV) rfl rfl ha (balanced_small hu hv hU hV ha hb) ?_
  have hk := ratio_bound hv (nonempty_of_mass hV) (rate_positive hP hU) hb
  rw [rate_cube hP.le hU,div_mul_eq_mul_div,div_lt_iff₀ hU] at hk
  conv_rhs => rw [rate_cube hQ.le hV,div_mul_eq_mul_div]
  rw [le_div_iff₀ hV]
  have hc : 0 ≤ discount^3 := by norm_num [discount]
  linarith only [mul_le_mul_of_nonneg_right hk.le hc]

lemma cut_or_bad [DecidableEq I] {V : ℝ} (hv : 0 < V) :
    (∃ p ⊆ s, p.Nonempty ∧ pay u p*root V ≤ target*potential Q*(credit u s-credit u (s \ p)))
    ∨ Bad u s (rateAt Q V) 0 := by
  by_cases h : Bad u s (rateAt Q V) 0
  · exact .inr h
  left
  unfold Bad at h
  push Not at h
  obtain ⟨p,hp,hn,hk⟩ := h
  rw [zero_add,rateAt,div_mul_eq_mul_div,le_div_iff₀ (root_pos hv)] at hk
  exact ⟨p,hp,hn,hk⟩

theorem matrix_bound (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i, ∀ j, |C i j| ≤ u i) (s : Finset I) (t : Finset J) :
    Fits (block φ C z s t) (target * credit u s * credit v t) := by
  classical
  have hn : 0 ≤ target * credit u s * credit v t :=
    mul_nonneg (mul_nonneg target_pos.le (credit_nn ..)) (credit_nn ..)
  rcases (mass_nn hu s).eq_or_lt with he|hs
  · have hh := by_cols hv hφ hz (s := s) (t := t) (fun i _ j _ => hC i j)
    rw [← he,root_zero,mul_zero] at hh
    exact hh.mono hn
  rcases (mass_nn hv t).eq_or_lt with he|ht
  · have hh := by_rows hu hv hφ hz (s := s) (t := t) (fun i _ j _ => hC i j)
    rw [← he,root_zero,mul_zero] at hh
    exact hh.mono hn
  rcases cut_or_bad (Q := total v t) (u := u) (s := s) ht with ⟨p,hp,he,hk⟩|ha
  · have hc := card_lt_card (sdiff_ssubset hp he)
    have hi := matrix_bound hu hv hφ hz hC (s \ p) t
    rw [block_rows hp]
    refine ((by_rows hu hv hφ hz (fun i _ j _ => hC i j)).add hi).mono ?_
    change _ ≤ target*credit v t*_ at hk
    linarith only [hk]
  rcases cut_or_bad (Q := total u s) (u := v) (s := t) hs with ⟨p,hp,he,hk⟩|hb
  · have hc := card_lt_card (sdiff_ssubset hp he)
    have hi := matrix_bound hu hv hφ hz hC s (t \ p)
    rw [block_cols hp]
    refine ((by_cols hv hφ hz (fun i _ j _ => hC i j)).add hi).mono ?_
    change _ ≤ target*credit u s*_ at hk
    linarith only [hk]
  obtain ⟨p,hp,he,hk⟩ := joint_cut (force_profile hu hv hs ht ha hb)
    (force_profile hv hu ht hs hb ha) hφ hz hC
  have hc := card_lt_card (sdiff_ssubset hp he)
  have hi := matrix_bound hu hv hφ hz hC s (t \ p)
  rw [block_cols hp]
  exact (hk.add hi).mono (by linarith only)
termination_by s.card+t.card
decreasing_by all_goals omega

end CondensedDeep
