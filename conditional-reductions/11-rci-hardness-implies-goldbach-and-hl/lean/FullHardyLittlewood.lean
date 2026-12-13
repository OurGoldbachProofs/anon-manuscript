import ConservationBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RciGoldbach

noncomputable section
open Finset

open Filter Topology

def hlErr (K₁ ε₁ ε₀ : ℝ) : ℝ := ε₁ * ((K₁ + 1) / K₁) + ε₀

structure HLTwoSidedData (P C₁ D₀ : Finset ℕ) (A : ℕ → Prop) [DecidablePred A]
    (M M₀ K₁ ρ ε₁ ε₀ : ℝ) : Prop where
  disj : Disjoint P C₁
  hC₁ : C₁.Nonempty
  hD₀ : D₀.Nonempty
  hM : 0 < M
  hM₀ : 0 < M₀
  hK₁ : 0 < K₁
  hCardD₁ : ((P ∪ C₁).card : ℝ) = (K₁ + 1) * M₀
  hCardC₁ : (C₁.card : ℝ) = K₁ * M₀
  hPrimeHits : (hits P A : ℝ) = ρ * M
  hLowerD₁ : (1 - ε₁) * ((K₁ + 1) * M) ≤ (hits (P ∪ C₁) A : ℝ)
  hUpperD₁ : (hits (P ∪ C₁) A : ℝ) ≤ (1 + ε₁) * ((K₁ + 1) * M)
  hLowerD₀ : (1 - ε₀) * (M / M₀) ≤ prob D₀ A
  hUpperD₀ : prob D₀ A ≤ (1 + ε₀) * (M / M₀)

section
variable {P C₁ D₀ : Finset ℕ} {A : ℕ → Prop} [DecidablePred A]
  {M M₀ K₁ ρ ε₁ ε₀ E₁ E₀ : ℝ}

theorem hl_additive_error_lock (hd : Disjoint P C₁)
    (hm : 0 < M) (hm₀ : 0 < M₀) (hk : 0 < K₁)
    (hc : (C₁.card : ℝ) = K₁ * M₀) (hp : (hits P A : ℝ) = ρ * M)
    (h₁ : |(hits (P ∪ C₁) A : ℝ) - (K₁ + 1) * M| ≤ E₁ * M)
    (h₀ : |prob D₀ A - M / M₀| ≤ E₀ * (M / M₀)) :
    |ρ - 1| ≤ K₁ * (adv A C₁ D₀ / (M / M₀) + E₀) + E₁ := by
  have hs := div_pos hm hm₀
  have hdiff : |prob C₁ A - M / M₀| / (M / M₀) ≤ adv A C₁ D₀ / (M / M₀) + E₀ := by
    apply (div_le_div_of_nonneg_right (abs_sub_le _ (prob D₀ A) _) hs.le).trans
    rw [add_div]
    exact add_le_add le_rfl ((div_le_iff₀ hs).mpr h₀)
  have e : ρ - 1 = -(K₁ * ((prob C₁ A - M / M₀) / (M / M₀))) +
      ((hits (P ∪ C₁) A : ℝ) - (K₁ + 1) * M) / M := by
    rw [hits_disjUnion A hd, Nat.cast_add, hp, prob, hc]
    field_simp
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_of_pos hk, abs_div, abs_of_pos hs, abs_div, abs_of_pos hm]
  exact add_le_add (mul_le_mul_of_nonneg_left hdiff hk.le) ((div_le_iff₀ hm).mpr h₁)

theorem hl_rho_lock (h : HLTwoSidedData P C₁ D₀ A M M₀ K₁ ρ ε₁ ε₀) :
    |ρ - 1| ≤ K₁ * (adv A C₁ D₀ / (M / M₀) + hlErr K₁ ε₁ ε₀) := by
  have hk := h.hK₁
  apply (hl_additive_error_lock (E₁ := ε₁ * (K₁ + 1)) (E₀ := ε₀)
    h.disj h.hM h.hM₀ hk h.hCardC₁ h.hPrimeHits ?_ ?_).trans
  · unfold hlErr
    exact le_of_eq (by field_simp; ring)
  · exact abs_le.mpr ⟨by linarith only [h.hLowerD₁], by linarith only [h.hUpperD₁]⟩
  · exact abs_le.mpr ⟨by linarith only [h.hLowerD₀], by linarith only [h.hUpperD₀]⟩

theorem hl_adv_lower_bound (h : HLTwoSidedData P C₁ D₀ A M M₀ K₁ ρ ε₁ ε₀) :
    (|1 - ρ| / K₁ - hlErr K₁ ε₁ ε₀) * (M / M₀) ≤ adv A C₁ D₀ := by
  rw [← le_div_iff₀ (div_pos h.hM h.hM₀), sub_le_iff_le_add, div_le_iff₀ h.hK₁,
    abs_sub_comm, mul_comm]
  exact hl_rho_lock h

end

variable {A : ℕ → ℕ → Prop} [∀ n, DecidablePred (A n)] {M M₀ ρ : ℕ → ℝ}

theorem hl_tendsto_one_of_bounded_K {P C₁ D₀ : ℕ → Finset ℕ}
    {K₁ ε₁ ε₀ : ℕ → ℝ} {Kmax : ℝ} (hk : ∀ n, 0 < K₁ n ∧ K₁ n ≤ Kmax)
    (hd : ∀ᶠ n in atTop, HLTwoSidedData (P n) (C₁ n) (D₀ n) (A n)
      (M n) (M₀ n) (K₁ n) (ρ n) (ε₁ n) (ε₀ n))
    (ha : Tendsto (fun n => adv (A n) (C₁ n) (D₀ n) / (M n / M₀ n)) atTop (𝓝 0))
    (he : Tendsto (fun n => hlErr (K₁ n) (ε₁ n) (ε₀ n)) atTop (𝓝 0)) :
    Tendsto ρ atTop (𝓝 1) := by
  have ht := (ha.add he).const_mul Kmax
  rw [zero_add, mul_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [hd, ht.eventually (gt_mem_nhds hη)] with n hn hu
  rw [Real.dist_eq]
  have hl := hl_rho_lock hn
  exact hl.trans_lt ((mul_le_mul_of_nonneg_right (hk n).2
    (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hl) (hk n).1)).trans_lt hu)

theorem family_rci_implies_hl_asymptotic {P C₁ D₀ : ℕ → ℕ → Finset ℕ}
    {K₁ δ : ℕ → ℝ} {ε₁ ε₀ rem : ℕ → ℕ → ℝ}
    (hk : ∀ s, 0 < K₁ s) (_hδ : ∀ s, 0 ≤ δ s)
    (ht : Tendsto (fun s => K₁ s * δ s) atTop (𝓝 0))
    (hd : ∀ s, ∀ᶠ n in atTop, HLTwoSidedData (P s n) (C₁ s n) (D₀ s n) (A n)
      (M n) (M₀ n) (K₁ s) (ρ n) (ε₁ s n) (ε₀ s n) ∧
      hlErr (K₁ s) (ε₁ s n) (ε₀ s n) ≤ δ s + rem s n)
    (hr : ∀ s, Tendsto (rem s) atTop (𝓝 0))
    (ha : ∀ s, Tendsto (fun n => adv (A n) (C₁ s n) (D₀ s n) / (M n / M₀ n))
      atTop (𝓝 0)) : Tendsto ρ atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨s, hs⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  have hu := ((ha s).add (tendsto_const_nhds (x := δ s) |>.add (hr s))).const_mul (K₁ s)
  rw [add_zero, zero_add] at hu
  filter_upwards [hd s, hu.eventually (gt_mem_nhds hs)] with n hn hb
  rw [Real.dist_eq]
  exact (hl_rho_lock hn.1).trans_lt
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hn.2) (hk s).le).trans_lt hb)

end
end RciGoldbach
