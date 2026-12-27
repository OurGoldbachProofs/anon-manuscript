module
public import InterlacingAndEntropy.EntropyLaw

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

variable {Ω α β γ : Type} [Fintype Ω] (P : Law Ω)

theorem support_elim {X : Ω → α} {x : α} (h : x ∈ support X) : ∃ i, X i = x := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact ⟨i, rfl⟩

theorem marginal (X : Ω → α) (Y : Ω → β) (x : α) :
    ∑ y ∈ support Y, mass P (pair X Y) (x, y) = mass P X x := by
  unfold mass
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun w => X w = x) (g := Y)
    (fun i _ => mem_support Y i) P.prob]
  simp [filter_filter, pair]

theorem cond_le (X : Ω → α) (Y : Ω → β) (q : α → β → ℝ)
    (hn : ∀ x y, 0 ≤ q x y) (hp : ∀ w, 0 < q (X w) (Y w))
    (hs : ∀ x ∈ support X, ∑ y ∈ support Y, q x y ≤ 1) :
    cond P Y X ≤ ∑ w, P.prob w * (-log (q (X w) (Y w))) := by
  let r : α × β → ℝ := fun u => mass P X u.1 * q u.1 u.2
  have hr : ∑ u ∈ support (pair X Y), r u ≤ 1 := calc
    _ ≤ ∑ u ∈ support X ×ˢ support Y, r u := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro u hu
        obtain ⟨w, rfl⟩ := support_elim hu
        exact mem_product.mpr ⟨mem_support X w, mem_support Y w⟩
      · exact fun u _ _ => mul_nonneg (mass_nonneg P X u.1) (hn _ _)
    _ ≤ ∑ x ∈ support X, mass P X x := by
      rw [sum_product]
      apply sum_le_sum
      intro x hx
      dsimp [r]
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mass_nonneg P _ _) (hs x hx)
    _ = 1 := sum_mass P X
  have hg := (gibbs P (pair X Y) r (fun w => mul_pos (mass_pos P X w) (hp w)) hr).1
  rw [chain] at hg
  apply le_of_add_le_add_left (a := H P X)
  apply hg.trans
  unfold H
  rw [← sum_add_distrib]
  exact le_of_eq <| sum_congr rfl fun w _ => by
    dsimp [r, pair]
    rw [log_mul (mass_pos P X w).ne' (hp w).ne']
    ring

theorem conditioning (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h : ∀ i j, X i = X j → Z i = Z j) :
    cond P Y X ≤ cond P Y Z := by
  let q (z : γ) (y : β) := mass P (pair Z Y) (z,y) / mass P Z z
  let f : α → γ := Function.extend X Z (fun _ => by
    have ho : Nonempty Ω := by
      by_contra! h0
      simpa using P.total
    exact Z (Classical.choice ho))
  have hf (w : Ω) : f (X w) = Z w := by
    unfold f Function.extend
    split
    · exact h _ _ (Classical.choose_spec ‹∃ i, X i = X w›)
    · exact False.elim (‹¬∃ i, X i = X w› ⟨w, rfl⟩)
  have hg := cond_le P X Y (fun x y => q (f x) y)
    (fun _ _ => div_nonneg (mass_nonneg P _ _) (mass_nonneg P _ _))
    (fun w => by
      rw [hf]
      exact div_pos (mass_pos P (pair Z Y) w) (mass_pos P Z w))
    (fun x hx => by
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      simp only [q, hf, div_eq_mul_inv, ← sum_mul, marginal, mul_inv_cancel₀ (mass_pos P Z w).ne']
      exact le_rfl)
  simpa only [hf, cond, q, pair] using hg

theorem cond_le_H (X : Ω → α) (Y : Ω → β) : cond P Y X ≤ H P Y := by
  have h := conditioning P X Y (fun _ => ()) (fun _ _ _ => rfl)
  have e := chain P (fun _ => ()) Y
  rw [H_const, zero_add, H_congr P _ Y (by simp [pair])] at e
  exact h.trans_eq e.symm

theorem strong_subadditivity (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    H P (pair (pair X Y) Z) + H P Y ≤ H P (pair X Y) + H P (pair Y Z) := by
  rw [chain P (pair X Y), chain P Y Z]
  linarith [conditioning P (pair X Y) Z Y (fun _ _ h => congrArg Prod.snd h)]

theorem cond_support (X : Ω → α) (Y : Ω → β) (s : α → Finset β)
    (h : ∀ w, Y w ∈ s (X w)) :
    cond P Y X ≤ ∑ w, P.prob w * log #(s (X w)) := by
  let q (x : α) (y : β) := if y ∈ s x then (#(s x) : ℝ)⁻¹ else 0
  have hp (w : Ω) : 0 < (#(s (X w)) : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, h w⟩
  have hg := cond_le P X Y q (fun x y => by unfold q; split <;> positivity)
    (fun w => by simp [q, h w, hp w]) (fun x hx => by
      obtain ⟨w, _, rfl⟩ := mem_image.mp hx
      unfold q
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (hp w)]
      exact_mod_cast card_le_card (show (support Y).filter (fun y => y ∈ s (X w)) ⊆ s (X w)
        from fun y hy => (mem_filter.mp hy).2))
  simpa [q, h, log_inv] using hg

end InterlacingAndEntropy.Entropy
