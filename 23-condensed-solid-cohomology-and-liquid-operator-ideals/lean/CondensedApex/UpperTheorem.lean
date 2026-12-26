import CondensedApex.UpperDispatch
import CondensedApex.UpperOperator

noncomputable section

namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}

variable [DecidableEq I]

lemma axis (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t)
    (h : ∀ p ⊆ s, p.Nonempty →
      budget u s v t < pay u p*root (mass v t) + budget u (s \ p) v t) :
    Axis u s (unitFee v t) := by
  refine ⟨hu,hs,unit_pos hv ht,?_⟩
  intro p hp hn
  rw [unitFee,zero_add,div_mul_eq_mul_div,div_lt_iff₀ (root_pos ht)]
  have he := h _ hp hn
  unfold budget at he
  linarith only [he]

variable [DecidableEq J]

lemma join (ha : Axis u s (unitFee v t)) (hb : Axis v t (unitFee u s))
    (p : Finset I) (b : Finset J) (q : ℝ) :
    (q+cost u s (unitFee v t) p *
      root (load v t (unitFee u s) (t \ b)/load v t (unitFee u s) t) +
      potential (height u s (s \ p))*potential (height v t (t \ b))) * budget u s v t =
    q*budget u s v t + (pay u p*root (mass v (t \ b)) + budget u (s \ p) v (t \ b)) := by
  have he := fee_pay hb.length ha.length hb.pos p
  have hh : budget v t u s = budget u s v t := by unfold budget; ring
  rw [hh] at he
  rw [add_mul,add_mul,mul_right_comm (cost u s (unitFee v t) p),he,
    ← load_root hb.nn hb.pos hb.rate (t \ b)]
  unfold budget
  rw [← height_credit ha.length (s \ p),← height_credit hb.length (t \ b)]
  ring

/-- For each nonempty column block the first payment can use either the
seven-row estimate or the three-row simultaneous cost and residual bound. -/
theorem rectangle (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (s : Finset I) (t : Finset J) :
    Fits (block φ M z s t) (budget u s v t) := by
  have hn : 0 ≤ budget u s v t :=
    mul_nonneg (mul_nonneg price_pos.le (credit_nn ..)) (credit_nn ..)
  have hcols : ∀ b, Fits (block φ M z s b) (pay v b*root (mass u s)) :=
    fun _ => by_cols hv hφ hz (fun i _ j _ => hM i j)
  have hrows : ∀ p b, Fits (block φ M z p b) (pay u p*root (mass v b)) :=
    fun _ _ => by_rows hu hv hφ hz (fun i _ j _ => hM i j)
  rcases (mass_nn hu s).eq_or_lt with h|hs
  · exact (hcols t).mono (by rw [← h,root_zero,mul_zero]; exact hn)
  rcases (mass_nn hv t).eq_or_lt with h|ht
  · exact (hrows s t).mono (by rw [← h,root_zero,mul_zero]; exact hn)
  by_contra bad
  have cuts (b : Finset J) (hb : b ⊆ t) (p : Finset I) (hp : p ⊆ s)
      (q : ℝ) (hf : Fits (block φ M z s b) q) (hne : b.Nonempty ∨ p.Nonempty) :
      budget u s v t < q + (pay u p*root (mass v (t \ b)) + budget u (s \ p) v (t \ b)) := by
    have hlt : (s \ p).card + (t \ b).card < s.card+t.card := by
      rw [card_sdiff_of_subset hp,card_sdiff_of_subset hb]
      have h₁ := card_le_card hp
      have h₂ := card_le_card hb
      simp only [← card_pos] at hne
      omega
    have hi := rectangle hu hv hφ hz hM (s \ p) (t \ b)
    apply lt_of_not_ge
    intro he
    apply bad
    rw [block_cols hb,block_rows (t := t \ b) hp]
    exact (hf.add ((hrows p (t \ b)).add hi)).mono he
  have ha := axis hu hv hs ht (fun p hp hne => by
    simpa only [pay,sum_empty,zero_mul,zero_add,sdiff_empty] using
      cuts ∅ (empty_subset _) p hp _ (hcols _) (.inr hne))
  have hb := axis hv hu ht hs (fun b he hne => by
    have hh := cuts b he ∅ (empty_subset _) _ (hcols _) (.inl hne)
    simp only [pay,sum_empty,zero_mul,zero_add,sdiff_empty] at hh
    unfold budget at hh ⊢
    unfold pay
    linarith only [hh])
  apply dispatch ha hb hφ hz hM
  intro b h q hf p hp
  apply le_of_mul_le_mul_right _ (budget_pos hu hv hs ht)
  rw [one_mul,join ha hb]
  by_cases ne : b.Nonempty ∨ p.Nonempty
  · exact (cuts b h p hp _ hf ne).le
  have hn' : 0 ≤ q*budget u s v t := by
    obtain ⟨a,d,_,_,hh⟩ := hf
    exact (tsum_nonneg (fun i => Real.rpow_nonneg
      (CondensedAnalytic.LiquidTheory.Approx.size_nn a d i) _)).trans hh
  simp only [not_or,not_nonempty_iff_eq_empty] at ne
  simpa only [ne.1,ne.2,sdiff_empty,pay,sum_empty,zero_mul,zero_add] using
    (le_add_of_nonneg_left hn' : budget u s v t ≤ q*budget u s v t+budget u s v t)
termination_by s.card+t.card
decreasing_by omega


section Operators
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal
open CondensedAnalytic.LiquidTheory.Spectrum

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [CompleteSpace G] {A : E →L[ℝ] F} {D : F →L[ℝ] G}

theorem composition (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    nu (D.comp A) (1/3) ≤ 26991981/16000000 * nu A (1/2) * nu D (1/2) := by
  have h : MatrixPrice E G price :=
    fun {_ _ _ _ _} hu hv hφ hz hM => rectangle hu hv hφ hz hM
  rw [show (26991981:ℝ)/16000000 = price^3 by rw [price_eq]; norm_num]
  exact Scale.transfer price_pos h ha hd

theorem upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (hp : 0 < nu A (1/2)*nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2)*nu D (1/2)) ≤ 26991981/16000000 := by
  rw [div_le_iff₀ hp,← mul_assoc]
  exact composition ha hd

theorem strict_bound : (26991981:ℝ)/16000000 < 1687/1000 := by norm_num

theorem strict_upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (hp : 0 < nu A (1/2)*nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2)*nu D (1/2)) < 1687/1000 :=
  (upper ha hd hp).trans_lt strict_bound

end Operators
end CondensedApex.Roll
