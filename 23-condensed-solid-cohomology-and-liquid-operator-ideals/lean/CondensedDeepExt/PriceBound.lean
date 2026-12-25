import CondensedDeepExt.PriceCut

noncomputable section

namespace CondensedDeepExt.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {P Q U V L R : ℝ}

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}

lemma failure [DecidableEq I] (hv : 0 < V)
    (hf : ∀ p ⊆ s, p.Nonempty → price*potential Q*(credit u s-credit u (s \ p)) <
      pay u p * root V) : Bad u s (rate Q V) 0 := by
  intro p hp hn
  rw [rate,zero_add,div_mul_eq_mul_div,div_lt_iff₀ (root_pos hv)]
  exact hf p hp hn

theorem finite_bound (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i, ∀ j, |C i j| ≤ u i) (s : Finset I) (t : Finset J) :
    Fits (block φ C z s t) (price * credit u s * credit v t) := by
  classical
  have hn := mul_nonneg (mul_nonneg price_pos.le (credit_nn u s)) (credit_nn v t)
  have hc := by_cols hv hφ hz (s := s) (t := t) (fun i _ j _ => hC i j)
  have hr := by_rows hu hv hφ hz (s := s) (t := t) (fun i _ j _ => hC i j)
  rcases (mass_nn hu s).eq_or_lt with h|hs
  · rw [← h,root_zero,mul_zero] at hc
    exact hc.mono hn
  rcases (mass_nn hv t).eq_or_lt with h|ht
  · rw [← h,root_zero,mul_zero] at hr
    exact hr.mono hn
  by_contra hbad
  have hcols (l : Finset J) (hl : l ⊆ t) (hn : l.Nonempty) :
      ¬ Fits (block φ C z s l) (price*credit u s*(credit v t-credit v (t \ l))) := by
    have hlt := card_lt_card (sdiff_ssubset hl hn)
    have hi := finite_bound hu hv hφ hz hC s (t \ l)
    intro h
    apply hbad
    rw [block_cols hl]
    exact (h.add hi).mono (by linarith only)
  have hb : Bad v t (rate (total u s) (mass u s)) 0 := by
    apply failure hs
    intro l hl hn
    exact lt_of_not_ge fun h => hcols l hl hn
      ((by_cols hv hφ hz (fun i _ j _ => hC i j)).mono h)
  have ha : Bad u s (rate (total v t) (mass v t)) 0 := by
    apply failure ht
    intro p hp he
    have hlt := card_lt_card (sdiff_ssubset hp he)
    have hi := finite_bound hu hv hφ hz hC (s \ p) t
    apply lt_of_not_ge
    intro h
    apply hbad
    rw [block_rows hp]
    change _ ≤ price*credit v t*_ at h
    exact ((by_rows hu hv hφ hz (fun i _ j _ => hC i j)).add hi).mono (by linarith only [h])
  obtain ⟨l,hl,he,h⟩ := packed_cut hu hv hs ht ha hb hφ hz hC
  exact hcols l hl he h
termination_by s.card+t.card
decreasing_by all_goals omega

open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal
open CondensedAnalytic.LiquidTheory.Spectrum

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [CompleteSpace G] {A : E →L[ℝ] F} {D : F →L[ℝ] G}

theorem composition (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    nu (D.comp A) (1/3) ≤ (27/16)*factor^3 * nu A (1/2) * nu D (1/2) := by
  have h : MatrixPrice E G price :=
    fun {_ _ _ _ _} hu hv hφ hz hC => finite_bound hu hv hφ hz hC
  rw [← price_cube]
  have hp := pow_nonneg price_pos.le 3
  apply CondensedAnalytic.OperatorIdeals.C1.mul_inf hd
    (mul_nonneg hp (le_csInf ha (prices_nn _ _)))
  rintro _ ⟨ψ,t,hg,ht,rfl⟩
  rw [mul_right_comm]
  apply CondensedAnalytic.OperatorIdeals.C1.mul_inf ha
    (mul_nonneg hp (magnitude_nn _ (size_nn _ _)))
  rintro _ ⟨φ,s,hf,hs,rfl⟩
  rw [mul_right_comm]
  exact lift_to_countable price_pos h hf hg hs ht

theorem ratio_upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (h : 0 < nu A (1/2) * nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2) * nu D (1/2)) ≤
      (215995788027377940681:ℝ)/128000000000000000000 := by
  rw [div_le_iff₀ h,← mul_assoc,
    show (215995788027377940681:ℝ)/128000000000000000000 = 27/16*factor^3 by norm_num [factor]]
  exact composition ha hd

theorem decimal (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (h : 0 < nu A (1/2) * nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2) * nu D (1/2)) < 16874671/10000000 :=
  (ratio_upper ha hd h).trans_lt (by norm_num)

end CondensedDeepExt.Price
