import CondensedAnalytic.OperatorIdeals.C3GeoError

/-! The seven-dimensional version of the centered polar estimate. -/
noncomputable section
open Finset Module
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
open CondensedAnalytic.OperatorIdeals.C3.Quad
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E]
    [Module (ZMod p) E] [Fintype E] {B : LinearMap.BilinForm (ZMod p) E}

lemma dist_step (a b p : ℕ) :
    Nat.dist ((p-1)*p^4 + p*a) ((p-1)*p^4+p*b) = p*Nat.dist a b := by
  simp only [Nat.dist,Nat.add_sub_add_left,Nat.mul_sub,Nat.mul_add]

theorem six_zeros (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 6) :
    Nat.dist (univ.filter (fun x => B x x = 0)).card (p^5) ≤ p^2*(p-1) := by
  obtain ⟨e,he,h₀⟩ := initial_zero (p := p) (by omega) B (by omega)
  obtain ⟨f,hf⟩ := partner hb he
  have hh := plane_dimension hs h₀ hf
  have ht : finrank (ZMod p) (plane B e f) = 4 := by omega
  have hx := CondensedAnalytic.OperatorIdeals.C3.four_zeros hp (hs.restrict _) (plane_nondegenerate hs hb h₀ hf) ht
  have heq : p^5 = (p-1)*p^4 + p*p^3 := by
    rw [← pow_succ' p 3,← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    exact pow_succ' p 4
  rw [count_recurrence (CondensedAnalytic.OperatorIdeals.C3.char_ne_two hp) hs h₀ hf,
    Module.card_eq_pow_finrank (K := ZMod p) (V := plane B e f),ZMod.card,ht,heq,dist_step,
    sq,mul_assoc p p]
  exact Nat.mul_le_mul_left _ hx

theorem hyperplane_zeros (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) {u : E} (hu : u ≠ 0) :
    Nat.dist (univ.filter (fun x => B x x = 0 ∧ B u x = 0)).card (p^5) ≤ p^2*(p-1) := by
  by_cases h : B u u = 0
  · rw [CondensedAnalytic.OperatorIdeals.C3.tangent_zeros (m := 2) hp hs hb hd hu h]
    simp [Nat.dist]
  have hd' : finrank (ZMod p) (B.orthogonal (ZMod p ∙ u)) = 6 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hb,hd,finrank_span_singleton hu]
  rw [ortho_count]
  exact six_zeros hp (hs.restrict _) (B.restrict_nondegenerate_orthogonal_spanSingleton
    hb hs.isRefl h) hd'

theorem centered_bound {p z : ℝ} (hp : 3 ≤ p) (hz : |z-p^5| ≤ p^2*(p-1)) :
    |(p^6-1)⁻¹ * ((p*(z-1)-(p^6-1))/(p-1))| ≤ 2/p^3 := by
  have h₁ : 0 < p-1 := by linarith only [hp]
  have h₂ : 0 < p := by linarith only [hp]
  have h₃ : 2 ≤ p^3 := (by linarith only [hp] : 2 ≤ p).trans
    (le_self_pow₀ (by linarith only [hp]) (by decide))
  have h₄ : 0 < p^6-1 := by nlinarith only [h₃]
  have hb : |p*(z-1)-(p^6-1)| ≤ (p^3+1)*(p-1) := by
    rw [show p*(z-1)-(p^6-1) = p*(z-p^5)-(p-1) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos h₂,abs_of_pos h₁]
    linarith only [mul_le_mul_of_nonneg_left hz h₂.le]
  rw [abs_mul,abs_inv,abs_div,abs_of_pos h₄,abs_of_pos h₁,inv_mul_le_iff₀ h₄,div_le_iff₀ h₁]
  apply hb.trans
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (show 0 ≤ (p^3-2) by linarith only [h₃])
    (show 0 ≤ (p^3+1)*(p-1) by positivity)]

open CondensedAnalytic.OperatorIdeals.C3
theorem local_error [DecidableEq E] (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (v : Fin (p^6-1) ≃ ↥(cone B)) (i j : E) :
    |(if i = j then 1 else (0:ℝ)) - (Fintype.card (Fin (p^6-1)):ℝ)⁻¹ *
      ∑ t, mark p (B i (v t).val) (B j (v t).val)| ≤ 2/(p:ℝ)^3 := by
  have h₁ : 1 < p^6 := one_lt_pow₀ (by omega) (by decide)
  have hp' : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have hn : (↑(p^6-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : p^6-1 ≠ 0)
  rw [Fintype.card_fin]
  by_cases he : i = j
  · subst j
    simp [mark,hn]
    positivity
  let s := univ.filter fun x => B x x = 0 ∧ B (i-j) x = 0
  have h₀ : (0:E) ∈ s := by simp [s]
  have hc : (cone B).card = p^6-1 := by
    rw [card_cone,odd_zeros (m := 3) hp hs hb hd]
  have ht : (cone B).filter (fun x => B i x = B j x) = s.erase 0 := by
    simp only [cone,s,filter_erase,filter_filter,map_sub,LinearMap.sub_apply,sub_eq_zero]
  have hsum : (∑ t, mark p (B i (v t).val) (B j (v t).val)) =
      ((p:ℝ)*(↑(s.card-1:ℕ):ℝ) - ↑(p^6-1:ℕ)) / ((p:ℝ)-1) := by
    rw [Equiv.sum_comp v (fun x => mark p (B i x.val) (B j x.val)),
      sum_coe_sort _ (fun x => mark p (B i x) (B j x)),
      mark_sum hp _ (B i) (B j),ht,card_erase_of_mem h₀,hc]
  rw [ite_eq_right he,zero_sub,abs_neg,hsum,Nat.cast_pred (card_pos.mpr ⟨_,h₀⟩),
    Nat.cast_pred (by omega : 0 < p^6),Nat.cast_pow]
  apply centered_bound hp'
  have hh := dist_cast (hyperplane_zeros hp hs hb hd (sub_ne_zero.mpr he))
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pred (by omega : 0 < p)] at hh
  exact hh

end CondensedAnalytic.OperatorIdeals.Further
