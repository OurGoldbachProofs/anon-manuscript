import CondensedDeepExt.PriceBound

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {v : J → ℝ} {z : J → G} {t : Finset J}
  {S T : E →L[ℝ] G} {A B : ℝ} {F H : J → ℝ}

def RandomPack (z : J → G) (t : Finset J) (T : E →L[ℝ] G) (A : ℝ) (F : J → ℝ) :=
  ∃ (α : Type) (s : Finset α) (R : α → J → E →L[ℝ] ℝ) (c : α → ℝ), s.Nonempty ∧
    (∀ x ∈ s, Fits (T - bill z t (R x)) (c x)) ∧ (∑ x ∈ s, c x) ≤ s.card*A ∧
    ∀ j ∈ t, (∑ x ∈ s, ‖R x j‖) ≤ s.card*F j

lemma avg_root {α : Type} {s : Finset α} {f : α → ℝ} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, 0 ≤ f i) (ha : (∑ i ∈ s, f i) ≤ s.card*A) :
    ∑ i ∈ s, root (f i) ≤ s.card*root A := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hn : 0 ≤ A := nonneg_of_mul_nonneg_right ((sum_nonneg hf).trans ha) hp
  rcases hn.eq_or_lt with h|h
  · rw [← h,mul_zero] at ha
    have hz := (sum_eq_zero_iff_of_nonneg hf).mp (le_antisymm ha (sum_nonneg hf))
    rw [← h,root_zero,mul_zero]
    exact (sum_eq_zero (fun i hi => by rw [hz i hi,root_zero])).le
  have he := sum_le_sum (s := s) fun i hi => root_tangent (hf i hi) h.le
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  have hu := root_pos h
  apply le_of_mul_le_mul_left _ (show 0 < 3*(root A)^2 by positivity)
  linarith only [he,ha,congrArg (fun x : ℝ => s.card*x) (root_cube h.le)]

lemma RandomPack.combine (h : RandomPack z t S A F) (h' : RandomPack z t T B H)
    {K : ℝ} {W : J → ℝ} (hk : A+B ≤ K) (hw : ∀ j ∈ t, F j + H j ≤ W j) :
    RandomPack z t (S+T) K W := by
  obtain ⟨α,s,R,c,hs,hc,ha,hf⟩ := h
  obtain ⟨β,l,P,d,hl,hd,hb,hg⟩ := h'
  refine ⟨α × β,s ×ˢ l,fun i => R i.1+P i.2,fun i => c i.1+d i.2,hs.product hl,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    rw [bill_add,add_sub_add_comm]
    exact (hc _ hi).add (hd _ hj)
  · rw [sum_add_distrib,sum_product,sum_product_right,card_product]
    simp only [sum_const,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) l.card),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) s.card),
      mul_le_mul_of_nonneg_left hk (show 0 ≤ (s.card:ℝ)*l.card by positivity)]
  intro j hj
  refine le_trans (sum_le_sum fun i _ => norm_add_le (R i.1 j) (P i.2 j)) ?_
  rw [sum_add_distrib,sum_product,sum_product_right,card_product]
  simp only [sum_const,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left (hf j hj) (Nat.cast_nonneg (α := ℝ) l.card),
    mul_le_mul_of_nonneg_left (hg j hj) (Nat.cast_nonneg (α := ℝ) s.card),
    mul_le_mul_of_nonneg_left (hw j hj) (show 0 ≤ (s.card:ℝ)*l.card by positivity)]

lemma RandomPack.pay (hv : ∀ j, 0 ≤ v j) (hz : ∀ j, ‖z j‖ ≤ v j)
    (h : RandomPack z t T A F) :
    Fits T (A + ∑ j ∈ t, root (v j)*root (F j)) := by
  obtain ⟨α,s,R,c,hs,hc,ha,hf⟩ := h
  have hw (j : J) (hj : j ∈ t) :
      ∑ i ∈ s, root (v j)*root ‖R i j‖ ≤ s.card*(root (v j)*root (F j)) := by
    rw [← mul_sum,mul_left_comm (s.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (avg_root hs (fun _ _ => norm_nonneg _) (hf j hj))
      (root_nn (hv j))
  have he := add_le_add ha (sum_le_sum hw)
  rw [sum_comm (s := t),← sum_add_distrib,← mul_sum,← mul_add,← nsmul_eq_mul,← sum_const] at he
  obtain ⟨i,hi,he'⟩ := exists_le_of_sum_le hs he
  have ht := (hc i hi).add (bill_root hv hz (R i) t)
  rw [sub_add_cancel] at ht
  exact ht.mono he'

lemma merge_roots {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 ≤ k) :
    root x + root (k^2*y) ≤ root ((k+1)^2*(x+y)) := by
  rcases hk.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2 ≠ 0),zero_mul,root_zero,add_zero,zero_add,one_pow,one_mul]
    exact root_mono hx (le_add_of_nonneg_right hy)
  have ha := root_nn hx
  have hb := root_nn (show 0 ≤ k^2*y by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (root_nn (by positivity))
  rw [root_cube (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  linarith only [mul_nonneg (sq_nonneg (k*root x-root (k^2*y)))
    (show 0 ≤ (k^2+2*k)*root x+(2*k+1)*root (k^2*y) by positivity),
    congrArg (fun z => k^2*(k+1)^2*z) (root_cube hx),
    congrArg (fun z => (k+1)^2*z) (root_cube (show 0 ≤ k^2*y by positivity))]

end CondensedFrontier.Price
