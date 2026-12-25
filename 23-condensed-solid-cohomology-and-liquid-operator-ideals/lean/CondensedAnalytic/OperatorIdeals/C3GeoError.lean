import CondensedAnalytic.OperatorIdeals.C3GeoZeros
import CondensedAnalytic.OperatorIdeals.C3Classes
import CondensedAnalytic.OperatorIdeals.C3Lines

/-! Averaging the centered collision test in five dimensions. -/
noncomputable section
open Finset Module
namespace CondensedAnalytic.OperatorIdeals.C3

theorem mark_sum {α β : Type} [DecidableEq β] {p : ℕ} (hp : 3 ≤ p)
    (s : Finset α) (u v : α → β) :
    ∑ x ∈ s, mark p (u x) (v x) =
      ((p:ℝ)*(s.filter fun x => u x = v x).card - s.card) / ((p:ℝ)-1) := by
  have h : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have he (a b : β) : mark p a b =
      ((p:ℝ) * (if a = b then 1 else 0) - 1) / ((p:ℝ)-1) := by
    unfold mark
    split
    · rw [mul_one,div_self (by linarith only [h] : (p:ℝ)-1 ≠ 0)]
    rw [mul_zero,zero_sub]
  simp only [he, ← sum_div,sum_sub_distrib,← mul_sum]
  simp

theorem dist_cast {m n b : ℕ} (h : Nat.dist m n ≤ b) :
    |(m:ℝ)-n| ≤ (b:ℝ) := by
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  unfold Nat.dist at h
  exact_mod_cast show m ≤ b+n ∧ n ≤ b+m by omega

theorem centered_bound {p z : ℝ} (hp : 3 ≤ p) (hz : |z-p^3| ≤ p*(p-1)) :
    |(p^4-1)⁻¹ * ((p*(z-1)-(p^4-1))/(p-1))| ≤ 2/p^2 := by
  have h₁ : 0 < p-1 := by linarith only [hp]
  have h₂ : 0 < p := by linarith only [hp]
  have h₃ : 2 ≤ p^2 := by nlinarith only [hp]
  have h₄ : 0 < p^4-1 := by nlinarith only [h₃]
  have hb : |p*(z-1)-(p^4-1)| ≤ (p^2+1)*(p-1) := by
    rw [show p*(z-1)-(p^4-1) = p*(z-p^3)-(p-1) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos h₂,abs_of_pos h₁]
    linarith only [mul_le_mul_of_nonneg_left hz h₂.le]
  rw [abs_mul,abs_inv,abs_div,abs_of_pos h₄,abs_of_pos h₁,inv_mul_le_iff₀ h₄,div_le_iff₀ h₁]
  apply hb.trans
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (show 0 ≤ (p^2-2) by linarith only [h₃])
    (show 0 ≤ (p^2+1)*(p-1) by positivity)]

theorem local_error {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    [Module (ZMod p) E] [Fintype E] [DecidableEq E] (hp : 3 ≤ p)
    {B : LinearMap.BilinForm (ZMod p) E} (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 5) (v : Fin (p^4-1) ≃ ↥(cone B)) (i j : E) :
    |(if i = j then 1 else (0:ℝ)) - (Fintype.card (Fin (p^4-1)):ℝ)⁻¹ *
      ∑ t, mark p (B i (v t).val) (B j (v t).val)| ≤ 2/(p:ℝ)^2 := by
  have h₁ : 1 < p^4 := one_lt_pow₀ (by omega) (by decide)
  have hp' : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have hn : (↑(p^4-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : p^4-1 ≠ 0)
  rw [Fintype.card_fin]
  by_cases he : i = j
  · subst j
    simp [mark,hn]
    positivity
  let s := univ.filter fun x => B x x = 0 ∧ B (i-j) x = 0
  have h₀ : (0:E) ∈ s := by simp [s]
  have hc : (cone B).card = p^4-1 := by
    rw [card_cone,odd_zeros (m := 2) hp hs hb hd]
  have ht : (cone B).filter (fun x => B i x = B j x) = s.erase 0 := by
    simp only [cone,s,filter_erase,filter_filter,map_sub,LinearMap.sub_apply,sub_eq_zero]
  have hsum : (∑ t, mark p (B i (v t).val) (B j (v t).val)) =
      ((p:ℝ)*(↑(s.card-1:ℕ):ℝ) - ↑(p^4-1:ℕ)) / ((p:ℝ)-1) := by
    rw [Equiv.sum_comp v (fun x => mark p (B i x.val) (B j x.val)),
      sum_coe_sort _ (fun x => mark p (B i x) (B j x)),
      mark_sum hp _ (B i) (B j),ht,card_erase_of_mem h₀,hc]
  rw [ite_eq_right he,zero_sub,abs_neg,hsum,Nat.cast_pred (card_pos.mpr ⟨_,h₀⟩),
    Nat.cast_pred (by omega : 0 < p^4),Nat.cast_pow]
  apply centered_bound hp'
  have hh := dist_cast (hyperplane_zeros hp hs hb hd (sub_ne_zero.mpr he))
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pred (by omega : 0 < p)] at hh
  exact hh

end CondensedAnalytic.OperatorIdeals.C3
