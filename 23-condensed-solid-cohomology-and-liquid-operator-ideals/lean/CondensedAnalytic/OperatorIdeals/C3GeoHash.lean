import Mathlib

/-! Simultaneous bounded collisions on sparse masks. Averaging one independent
cell is a finite involution, so the counting argument needs no measure space. -/

noncomputable section
open Finset
namespace CondensedAnalytic.OperatorIdeals.C3
namespace Hash
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def switchAt (a : α) : ((α → β) × β) ≃ ((α → β) × β) where
  toFun u := (Function.update u.1 a u.2,u.1 a)
  invFun u := (Function.update u.1 a u.2,u.1 a)
  left_inv u := by simp
  right_inv u := by simp

def score (g : α → α) (s : Finset α) (f : α → β) :=
  (2:ℝ) ^ (s.filter fun i => f i = f (g i)).card

theorem update_score {s : Finset α} {a : α} {g : α → α}
    (ha : a ∉ s) (hg : ∀ i, g i ∉ insert a s) (f : α → β) (b : β) :
    score g (insert a s) (Function.update f a b) =
    score g s f + if b = f (g a) then score g s f else 0 := by
  have h₁ (i) : g i ≠ a := fun h => hg i (mem_insert.mpr (Or.inl h))
  have h₂ : (s.filter fun i => Function.update f a b i = Function.update f a b (g i)) =
      s.filter fun i => f i = f (g i) := by
    apply filter_congr
    intro i hi
    rw [Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ hi)),
      Function.update_of_ne (h₁ i)]
  have h₃ : a ∉ s.filter (fun i => f i = f (g i)) := fun h => ha (mem_filter.mp h).1
  rw [score,filter_insert,h₂,Function.update_self, Function.update_of_ne (h₁ a)]
  by_cases he : b = f (g a)
  · rw [ite_eq_left he,ite_eq_left he,card_insert_of_notMem h₃,pow_succ,score,mul_two]
  rw [ite_eq_right he,ite_eq_right he,add_zero]
  rfl

variable [Fintype α] [Fintype β]

lemma switch_total {β : Type} [Fintype β] (a : α) (H : (α → β) → ℝ) :
    (∑ f : α → β, ∑ b : β, H (Function.update f a b)) =
      (Fintype.card β:ℝ) * ∑ f : α → β, H f := by
  have he := (switchAt (β := β) a).sum_comp (fun u => H u.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simpa only [switchAt,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using he

theorem score_sum (hb : 0 < (Fintype.card β:ℝ)) (g : α → α)
    (s : Finset α) (hg : ∀ i, g i ∉ s) :
    (∑ f : α → β, score g s f) =
    (Fintype.card (α → β):ℝ) * ((Fintype.card β:ℝ)⁻¹ + 1)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [score]
  | @insert a s ha ih =>
    have hg' i : g i ∉ s := fun h => hg i (mem_insert_of_mem h)
    apply mul_left_cancel₀ hb.ne'
    rw [← switch_total a,card_insert_of_notMem ha]
    have h (f : α → β) :
        ∑ b, score g (insert a s) (Function.update f a b) =
          ((Fintype.card β:ℝ)+1) * score g s f := by
      simp only [update_score ha hg,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
        sum_ite_eq',mem_univ,ite_true,add_mul,one_mul]
    simp_rw [h]
    rw [← mul_sum,ih hg',pow_succ]
    field_simp
    ring

theorem score_bound (hb : 0 < (Fintype.card β:ℝ)) (g : α → α)
    (s : Finset α) (hg : ∀ i, g i ∉ s) (hs : s.card ≤ 64 * Fintype.card β) :
    (∑ f : α → β, score g s f) ≤ (Fintype.card (α → β):ℝ) * 3^64 := by
  rw [score_sum hb g s hg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 64)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,mul_one,mul_inv_le_iff₀ hb]
  exact_mod_cast hs

set_option maxRecDepth 4096 in
theorem all_masks {γ : Type} [Fintype γ] {L : ℕ} (hb : 0 < (Fintype.card β:ℝ))
    (hL : Fintype.card γ * 3^64 < 2^L) (g : γ → α → α) (s : γ → Finset α)
    (hg : ∀ z i, g z i ∉ s z) (hs : ∀ z, (s z).card ≤ 64 * Fintype.card β) :
    ∃ f : α → β, ∀ z, ((s z).filter fun i => f i = f (g z i)).card ≤ L := by
  have hc : 0 < (Fintype.card (α → β):ℝ) := by rw [Fintype.card_fun,Nat.cast_pow]; positivity
  have h : (∑ f : α → β, ∑ z, score (g z) (s z) f) < ∑ _f : α → β, (2:ℝ)^L := by
    rw [sum_comm]
    apply (sum_le_sum (fun z _ => score_bound hb _ _ (hg z) (hs z))).trans_lt
    rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
    have ht := (Nat.cast_lt (α := ℝ)).mpr hL
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
    exact mul_lt_mul_of_pos_left ht hc
  obtain ⟨f,_,hf⟩ := exists_lt_of_sum_lt h
  refine ⟨f,fun z => ?_⟩
  have hz := (single_le_sum (f := fun z => score (g z) (s z) f)
    (fun _ _ => by unfold score; positivity) (mem_univ z)).trans_lt hf
  exact ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hz).le

end Hash

theorem sparse_hash {ι : Type} [Fintype ι] [DecidableEq ι] {p j L : ℕ}
    (hp : 3 ≤ p) (hj : 1 ≤ j) (hj' : j ≤ 3) (hn : Fintype.card ι = p^13)
    (hl : p^26 * 3^64 < 2^L) (S : ι → Finset ι)
    (hs : ∀ i, (S i).card ≤ 64*p^(13-3*j)) :
    ∃ f : Fin (p^j) → ι → Fin (p^(13-2*j)), ∀ i k,
      (Finset.univ.filter (fun z : Fin (p^j) × ι =>
        z.2 ∈ S k ∧ z.2 ≠ i ∧ f z.1 z.2 = f z.1 i)).card ≤ L := by
  let g : ι × ι → Fin (p^j) × ι → Fin (p^j) × ι := fun z x => (x.1,z.1)
  let s : ι × ι → Finset (Fin (p^j) × ι) := fun z =>
    univ.filter fun x => x.2 ∈ S z.2 ∧ x.2 ≠ z.1
  have H (z) (i) : g z i ∉ s z := by simp [s,g]
  have hcard (z) : (s z).card ≤ 64 * Fintype.card (Fin (p^(13-2*j))) := by
    have hsub : s z ⊆ univ ×ˢ S z.2 := by
      intro i hi
      exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
    apply (card_le_card hsub).trans
    rw [card_product,card_univ,Fintype.card_fin,Fintype.card_fin]
    apply (Nat.mul_le_mul_left _ (hs z.2)).trans
    rw [mul_left_comm,← pow_add,show j+(13-3*j) = 13-2*j by omega]
  have hL : Fintype.card (ι × ι) * 3^64 < 2^L := by
    rw [Fintype.card_prod,hn,← pow_add]
    exact hl
  have hb : 0 < (Fintype.card (Fin (p^(13-2*j))):ℝ) := by
    rw [Fintype.card_fin,Nat.cast_pow]
    exact pow_pos (by exact_mod_cast (by omega : 0 < p)) _
  obtain ⟨F,hF⟩ := Hash.all_masks hb hL g s H hcard
  refine ⟨fun x y => F (x,y),fun i k => ?_⟩
  simpa only [s,g,filter_filter,and_assoc] using hF (i,k)

end CondensedAnalytic.OperatorIdeals.C3
