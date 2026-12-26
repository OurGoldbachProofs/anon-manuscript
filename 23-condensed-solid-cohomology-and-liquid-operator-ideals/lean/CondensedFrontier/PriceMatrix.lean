import CondensedFrontier.PriceContradiction

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}

variable [DecidableEq I]

lemma load_identity [DecidableEq J] (hu : Axis u s (rate v t)) (hv : Axis v t (rate u s))
    (p : Finset I) (l : Finset J) :
    (cost v t (rate u s) l + cost u s (rate v t) p *
      root (load v t (rate u s) (t \ l)/load v t (rate u s) t) +
      potential (height u s (s \ p)) * potential (height v t (t \ l))) * limit u s v t =
      pay v l*root (mass u s) + (pay u p*root (mass v (t \ l)) +
      limit u (s \ p) v (t \ l)) := by
  have h₁ := cost_rate hu.length hv.length hu.pos l
  have h₂ := cost_rate hv.length hu.length hv.pos p
  have h₃ := load_root hv.nn hv.pos hv.rate (t \ l)
  have h₄ := height_credit hu.length (s \ p)
  have h₅ := height_credit hv.length (t \ l)
  have hh : limit v t u s = limit u s v t := by unfold limit; ring
  rw [hh] at h₂
  rw [add_mul,add_mul,h₁,mul_right_comm (cost u s (rate v t) p),h₂,
    show root (mass v t)*pay u p *
      root (load v t (rate u s) (t \ l)/load v t (rate u s) t) =
      pay u p*root (mass v (t \ l)) by rw [← h₃]; ring]
  unfold limit
  rw [← h₄,← h₅]
  ring

lemma joint_step [DecidableEq J] (hu : Axis u s (rate v t)) (hv : Axis v t (rate u s))
    (h : ∀ l ⊆ t, ∀ p ⊆ s,
      limit u s v t ≤ pay v l*root (mass u s) + (pay u p*root (mass v (t \ l)) +
        limit u (s \ p) v (t \ l))) :
    Coupled u s (rate v t) v t (rate u s) := by
  intro w r _ _
  have he := load_identity hu hv (large u s (rate v t) r) (large v t (rate u s) w)
  rw [rem_large,rem_large] at he
  apply le_of_mul_le_mul_right _ (limit_gt hu.nn hv.nn hu.pos hv.pos)
  rw [one_mul,he,← rem_large,← rem_large]
  exact h _ (large_sub _) _ (large_sub _)

lemma uncapped (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t)
    (h : ∀ p ⊆ s, p.Nonempty →
      limit u s v t < pay u p*root (mass v t) + limit u (s \ p) v t) :
    Axis u s (rate v t) := by
  refine ⟨hu,hs,rate_gt hv ht,?_⟩
  intro p hp hn
  rw [rate,zero_add,div_mul_eq_mul_div,div_lt_iff₀ (root_pos ht)]
  have he := h _ hp hn
  unfold limit at he
  linarith only [he]

theorem matrix [DecidableEq J] (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (s : Finset I) (t : Finset J) :
    Fits (block φ M z s t) (limit u s v t) := by
  have hn : 0 ≤ limit u s v t := mul_nonneg (mul_nonneg C_pos.le (credit_nn ..)) (credit_nn ..)
  have hcols : ∀ l, Fits (block φ M z s l) (pay v l*root (mass u s)) :=
    fun _ => by_cols hv hφ hz (fun i _ j _ => hM i j)
  have hrows : ∀ p l, Fits (block φ M z p l) (pay u p*root (mass v l)) :=
    fun _ _ => by_rows hu hv hφ hz (fun i _ j _ => hM i j)
  rcases (mass_nn hu s).eq_or_lt with h|hs
  · exact (hcols t).mono (by rw [← h,root_zero,mul_zero]; exact hn)
  rcases (mass_nn hv t).eq_or_lt with h|ht
  · exact (hrows s t).mono (by rw [← h,root_zero,mul_zero]; exact hn)
  by_contra bad
  have cuts (l : Finset J) (hl : l ⊆ t) (p : Finset I) (hp : p ⊆ s)
      (hne : l.Nonempty ∨ p.Nonempty) :
      limit u s v t < pay v l*root (mass u s) + (pay u p*root (mass v (t \ l)) +
        limit u (s \ p) v (t \ l)) := by
    have hlt : (s \ p).card + (t \ l).card < s.card+t.card := by
      rw [card_sdiff_of_subset hp,card_sdiff_of_subset hl]
      have h₁ := card_le_card hp
      have h₂ := card_le_card hl
      simp only [← card_pos] at hne
      omega
    have hi := matrix hu hv hφ hz hM (s \ p) (t \ l)
    apply lt_of_not_ge
    intro he
    apply bad
    rw [block_cols hl,block_rows (t := t \ l) hp]
    exact ((hcols l).add ((hrows p (t \ l)).add hi)).mono he
  have ha := uncapped hu hv hs ht (fun p hp hne => by
    simpa only [pay,sum_empty,zero_mul,zero_add,sdiff_empty] using
      cuts ∅ (empty_subset _) p hp (.inr hne))
  have hb := uncapped hv hu ht hs (fun l hl hne => by
    have he := cuts l hl ∅ (empty_subset _) (.inl hne)
    simp only [pay,sum_empty,zero_mul,zero_add,sdiff_empty] at he
    unfold limit at he ⊢
    unfold pay
    linarith only [he])
  have hc := joint_step ha hb (fun l hl p hp => by
    by_cases h : l.Nonempty ∨ p.Nonempty
    · exact (cuts l hl p hp h).le
    simp only [not_or,not_nonempty_iff_eq_empty] at h
    simp [h.1,h.2,pay])
  apply forced ha hb hc hφ hz hM
  intro l hl q hf
  rcases l.eq_empty_or_nonempty with rfl|hne
  · have hq : 0 ≤ q := by
      apply nonneg_of_mul_nonneg_left _ (limit_gt hu hv hs ht)
      obtain ⟨a,b,_,_,hh⟩ := hf
      exact (tsum_nonneg (fun i => Real.rpow_nonneg
        (CondensedAnalytic.LiquidTheory.Approx.size_nn a b i) _)).trans hh
    have he := height_credit hb.length t
    rw [sdiff_empty]
    have he' := mul_right_cancel₀ hb.credit_pos.ne' (he.trans (one_mul _).symm)
    linarith only [he',hq]
  have hlt := card_lt_card (sdiff_ssubset hl hne)
  have hi := matrix hu hv hφ hz hM s (t \ l)
  apply le_of_mul_le_mul_right _ (limit_gt hu hv hs ht)
  rw [one_mul,add_mul,limit,mul_left_comm (potential _) (C*credit u s),height_credit hb.length]
  apply le_of_not_gt
  intro hbad
  apply bad
  rw [block_cols hl]
  exact (hf.add hi).mono hbad.le
termination_by s.card+t.card
decreasing_by all_goals omega

end CondensedFrontier.Price
