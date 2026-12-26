import CondensedZenith.UpperDispatch

/-! Finite rectangle induction with two independent orientations at each step. -/
noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}

variable [DecidableEq I]

lemma one_side (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t)
    (h : ∀ p ⊆ s, p.Nonempty →
      totalCost u s v t < pay u p*root (mass v t) + totalCost u (s \ p) v t) :
    Axis u s (factor v t) := by
  have hp : 0 < factor v t :=
    div_pos (mul_pos price_pos (pow_pos (root_pos (total_pos hv ht)) _)) (root_pos ht)
  refine ⟨hu,hs,hp,?_⟩
  intro p h₁ h₂
  rw [factor,zero_add,div_mul_eq_mul_div,div_lt_iff₀ (root_pos ht)]
  have he := h _ h₁ h₂
  unfold totalCost at he
  linarith only [he]

variable [DecidableEq J]

def TooCostly (u : I → ℝ) (s : Finset I) (v : J → ℝ) (t : Finset J)
    (φ : I → E →L[ℝ] ℝ) (z : J → G) (M : I → J → ℝ) :=
  ∀ b ⊆ t, ∀ p ⊆ s, ∀ q : ℝ, Fits (block φ M z s b) q → b.Nonempty ∨ p.Nonempty →
    totalCost u s v t < q + (pay u p*root (mass v (t \ b)) + totalCost u (s \ p) v (t \ b))

lemma normalize (ha : Axis u s (factor v t)) (hb : Axis v t (factor u s))
    (h : TooCostly u s v t φ z M) : NoCut u s v t φ z M := by
  intro b h₁ q hf p h₂
  have he := cost_total hb.length ha.length hb.pos p
  rw [totalCost_symm] at he
  apply le_of_mul_le_mul_right _ (totalCost_pos ha.nn hb.nn ha.pos hb.pos)
  rw [one_mul,add_mul,add_mul,mul_right_comm (cost u s (factor v t) p),he]
  have hl : totalCost u s v t ≤
      q*totalCost u s v t+(pay u p*root (mass v (t \ b))+totalCost u (s \ p) v (t \ b)) := by
    by_cases ne : b.Nonempty ∨ p.Nonempty
    · exact (h b h₁ p h₂ _ hf ne).le
    have hn' : 0 ≤ q*totalCost u s v t := by
      obtain ⟨a,d,_,_,hh⟩ := hf
      exact (tsum_nonneg (fun i => Real.rpow_nonneg
        (CondensedAnalytic.LiquidTheory.Approx.size_nn a d i) _)).trans hh
    simp only [not_or,not_nonempty_iff_eq_empty] at ne
    simpa only [ne.1,ne.2,sdiff_empty,pay,sum_empty,zero_mul,zero_add] using
      (le_add_of_nonneg_left hn' :
        totalCost u s v t ≤ q*totalCost u s v t+totalCost u s v t)
  rw [← load_root hb.nn hb.pos hb.rate (t \ b)] at hl
  unfold totalCost at hl ⊢
  rw [← height_credit ha.length (s \ p),← height_credit hb.length (t \ b)] at hl
  linarith only [hl]

lemma descent {p : Finset I} {b : Finset J} (hp : p ⊆ s) (hb : b ⊆ t)
    (hne : b.Nonempty ∨ p.Nonempty) :
    (s \ p).card + (t \ b).card < s.card+t.card := by
  rw [card_sdiff_of_subset hp,card_sdiff_of_subset hb]
  have h₁ := card_le_card hp
  have h₂ := card_le_card hb
  simp only [← card_pos] at hne
  omega

theorem rectangle (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (s : Finset I) (t : Finset J) :
    Fits (block φ M z s t) (totalCost u s v t) := by
  have hn : 0 ≤ totalCost u s v t :=
    mul_nonneg (mul_nonneg price_pos.le (credit_nn ..)) (credit_nn ..)
  have hcols : ∀ p b, Fits (block φ M z p b) (pay v b*root (mass u p)) :=
    fun _ _ => by_cols hv hφ hz (fun i _ j _ => hM i j)
  have hrows : ∀ p b, Fits (block φ M z p b) (pay u p*root (mass v b)) :=
    fun _ _ => by_rows hu hv hφ hz (fun i _ j _ => hM i j)
  rcases (mass_nn hu s).eq_or_lt with h|hs
  · exact (hcols s t).mono (by rw [← h,root_zero,mul_zero]; exact hn)
  rcases (mass_nn hv t).eq_or_lt with h|ht
  · exact (hrows s t).mono (by rw [← h,root_zero,mul_zero]; exact hn)
  by_contra bad
  have cuts : TooCostly u s v t φ z M := by
    intro b hb p hp q hf hne
    have hlt := descent hp hb hne
    have hi := rectangle hu hv hφ hz hM (s \ p) (t \ b)
    apply lt_of_not_ge
    intro he
    apply bad
    rw [block_cols hb,block_rows (t := t \ b) hp]
    exact (hf.add ((hrows p (t \ b)).add hi)).mono he
  have other : TooCostly v t u s (probe t) (fun i => u i • φ i) (reverseTable u v M) := by
    intro p hp b hb q hf hne
    have hlt := descent hp hb hne.symm
    have hi := rectangle hu hv hφ hz hM (s \ p) (t \ b)
    apply lt_of_not_ge
    intro he
    rw [totalCost_symm,totalCost_symm (s := t)] at he
    apply bad
    rw [block_rows hp,block_cols (s := s \ p) hb]
    exact ((transpose hu hv hz hM (Subset.refl t) hf).add ((hcols (s \ p) b).add hi)).mono he
  have ha := one_side hu hv hs ht (fun p hp hne => by
    simpa only [pay,sum_empty,zero_mul,zero_add,sdiff_empty] using
      cuts ∅ (empty_subset _) p hp _ (hcols s _) (.inr hne))
  have hb := one_side hv hu ht hs (fun b he hne => by
    have hh := cuts b he ∅ (empty_subset _) _ (hcols s _) (.inl hne)
    simp only [pay,sum_empty,zero_mul,zero_add,sdiff_empty] at hh
    rw [totalCost_symm,totalCost_symm (s := s) (t := t \ b)] at hh
    exact hh)
  have hf := normalize ha hb cuts
  have hg := normalize hb ha other
  have hψ (i) : ‖u i • φ i‖ ≤ u i := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu _)]
    exact mul_le_of_le_one_right (hu _) (hφ i)
  rcases either_direction ha hb (balance ha hb).small (free_cut ha hb hφ hz hM hf)
      (free_cut hb ha (probe_norm t) hψ (reverse_bound hu hv hM) hg) with h|h
  · exact exclude ha hb hφ hz hM hf h
  exact exclude hb ha (probe_norm t) hψ (reverse_bound hu hv hM) hg h
termination_by s.card+t.card
decreasing_by all_goals exact hlt

section Operators
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.ProductIdeal
open CondensedAnalytic.LiquidTheory.Spectrum

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [CompleteSpace G] {A : E →L[ℝ] F} {D : F →L[ℝ] G}

theorem composition (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty) :
    nu (D.comp A) (1/3) ≤ 674703/400000 * nu A (1/2) * nu D (1/2) := by
  have h : MatrixPrice E G price :=
    fun {_ _ _ _ _} hu hv hφ hz hM => rectangle hu hv hφ hz hM
  rw [show (674703:ℝ)/400000 = price^3 by rw [price_eq]; norm_num]
  exact CondensedApex.Scale.transfer price_pos h ha hd

theorem upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (hp : 0 < nu A (1/2)*nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2)*nu D (1/2)) ≤ 674703/400000 := by
  rw [div_le_iff₀ hp,← mul_assoc]
  exact composition ha hd

theorem strict_upper (ha : (prices A (1/2)).Nonempty) (hd : (prices D (1/2)).Nonempty)
    (hp : 0 < nu A (1/2)*nu D (1/2)) :
    nu (D.comp A) (1/3) / (nu A (1/2)*nu D (1/2)) < 16868/10000 :=
  (upper ha hd hp).trans_lt (by norm_num)

end Operators
end CondensedZenith.Cost
