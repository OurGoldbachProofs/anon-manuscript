import CondensedAnalytic.OperatorIdeals.C3Assemble

/-! A combinatorial criterion with no cost hypotheses. The fine partitions
are grouped by equality of their collision patterns. -/
noncomputable section
open Finset
namespace CondensedAnalytic.OperatorIdeals.C3
variable {ι κ η β : Type} {p L : ℕ}
variable [Fintype κ] [Fintype η] [DecidableEq β]

lemma avg_parts {γ : Type} [DecidableEq γ] (f : κ → ι → γ)
    (d : κ × η → ι → β) (u : κ → γ → ι → ℝ)
    (h : ∀ k i j, (if f k i = f k j then 1 else (0:ℝ)) =
      (Fintype.card η : ℝ)⁻¹ * ∑ t, test p d (k,t) i j + u k (f k i) j)
    (i j : ι) : (avgTest p d + bucket f u) i j =
      (Fintype.card κ : ℝ)⁻¹ * (univ.filter fun k => f k i = f k j).card := by
  have he : ((univ.filter fun k => f k i = f k j).card : ℝ) =
      ∑ k, if f k i = f k j then 1 else (0:ℝ) := by simp
  rw [he,sum_congr rfl (fun k _ => h k i j),sum_add_distrib,← mul_sum,
    Pi.add_apply,Pi.add_apply,avgTest,bucket,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  rw [mul_inv_rev]
  ring

lemma flag_count {n m r : ℕ} (hp : 3 ≤ p) (h1 : n ≤ 2*p^5) (h2 : m ≤ p^4)
    (hr : r*(p*(p-1)) ≤ n*m) : r ≤ 8*p^7 := by
  have h : p ≤ 2*(p-1) := by omega
  apply le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) 2)
  calc
    _ ≤ r * (p*(2*(p-1))) := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = 2 * (r * (p * (p-1))) := by ring
    _ ≤ 2 * (2*p^5*p^4) := Nat.mul_le_mul_left _ (hr.trans (Nat.mul_le_mul h1 h2))
    _ ≤ _ := by rw [show 2 * (2*p^5*p^4) = 4*p^7*p^2 by ring]; gcongr; norm_num

variable [Fintype ι] [Fintype β] [DecidableEq ι] [Nonempty κ] [Nonempty η]

theorem partition_criterion (hp : 3 ≤ p) (hn : Fintype.card ι = p^13)
    (hl : p^26 * 3^64 < 2^L) (hk : p^5 ≤ Fintype.card κ) (hk' : Fintype.card κ ≤ 2*p^5)
    (ht : Fintype.card η ≤ p^4) (hb : Fintype.card β = p)
    (f : κ → ι → Fin (p^5)) (d : κ × η → ι → β) (u : κ → Fin (p^5) → ι → ℝ)
    (hu : ∀ k z i, |u k z i| ≤ 2 / (p:ℝ)^2)
    (h : ∀ k i j, (if f k i = f k j then 1 else (0:ℝ)) =
      (Fintype.card η : ℝ)⁻¹ * ∑ t, test p d (k,t) i j + u k (f k i) j)
    (hdup : ∀ k, ∃ v : Fin (p*(p-1)) → κ × η,
      Function.Injective v ∧ ∀ j, test p d (v j) = test p d k)
    (S : ℕ → ι → Finset ι)
    (hs : ∀ j, 1 ≤ j → j ≤ 3 → ∀ h, (S j h).card ≤ 64*p^(13-3*j))
    (he : ∀ i h, i ≠ h → ∀ j, j ≤ 3 → (j = 3 ∨ i ∉ S (j+1) h) →
      (univ.filter fun k => f k i = f k h).card ≤ 21*p^j) :
    HalfCost (eye (ι := ι)) ((576+756*(L:ℝ))*(p:ℝ)^21) := by
  have hpr : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨r,hr,hc⟩ := class_cost hp d hdup
  rw [Fintype.card_prod] at hr
  have hr' : (r:ℝ) ≤ 8*(p:ℝ)^7 := by exact_mod_cast flag_count hp hk' ht hr
  have hM : HalfCost (avgTest p d) (8*(p:ℝ)^21) := by
    apply hc.mono
    rw [hb,hn,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' hpr.le)
      (by positivity : (0:ℝ) ≤ (p:ℝ)^13)).trans_eq (by ring)
  have hD : HalfCost (bucket f u) (4*(p:ℝ)^21) := by
    apply (bucket_cost f u (by positivity) hu).mono
    rw [Fintype.card_fin,hn]
    push_cast
    have hk'' : (Fintype.card κ:ℝ) ≤ 2*(p:ℝ)^5 := by exact_mod_cast hk'
    field_simp
    linarith only [hk'']
  apply main_cost hp hn hl S hs _ _ hM hD
  · intro i
    rw [avg_parts f d u h]
    simp [Fintype.card_ne_zero]
  intro i h' hne j hj hx
  rw [avg_parts f d u h,abs_of_nonneg (by positivity),← div_eq_inv_mul]
  apply div_le_div₀
  · positivity
  · exact_mod_cast he i h' hne j hj hx
  · positivity
  · exact_mod_cast hk

end CondensedAnalytic.OperatorIdeals.C3
