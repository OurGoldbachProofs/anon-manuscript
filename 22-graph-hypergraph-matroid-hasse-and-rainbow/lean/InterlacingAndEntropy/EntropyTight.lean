module
public import InterlacingAndEntropy.EntropyConditional

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

variable {Ω α β : Type} [Fintype Ω] (P : Law Ω)
  (X : Ω → α) (Y : Ω → β) (s : α → Finset β)

theorem full_choices (h : ∀ w, Y w ∈ s (X w))
    (he : cond P Y X = ∑ w, P.prob w * log #(s (X w))) (w : Ω)
    {y : β} (hy : y ∈ s (X w)) : ∃ v, X v = X w ∧ Y v = y := by
  let t (x : α) := (univ.filter fun v => X v = x).image Y
  have ht (v : Ω) : Y v ∈ t (X v) := mem_image.mpr ⟨v, by simp, rfl⟩
  have hs (v : Ω) : t (X v) ⊆ s (X v) := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    rw [← (mem_filter.mp hu).2]
    exact h u
  have htpos (v : Ω) : 0 < (#(t (X v)) : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, ht v⟩
  have hpos (v : Ω) : 0 < (#(s (X v)) : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, h v⟩
  have hle (v : Ω) (_ : v ∈ univ) :
      P.prob v * log #(t (X v)) ≤ P.prob v * log #(s (X v)) :=
    mul_le_mul_of_nonneg_left (log_le_log (htpos v) (by exact_mod_cast card_le_card (hs v)))
      (P.pos v).le
  have hsum := le_antisymm (sum_le_sum hle) (he ▸ cond_support P X Y t ht)
  have hc := mul_left_cancel₀ (P.pos w).ne' ((sum_eq_sum_iff_of_le hle).mp hsum w (mem_univ w))
  have heq : t (X w) = s (X w) :=
    eq_of_subset_of_card_le (hs w) (by exact_mod_cast (log_injOn_pos (htpos w) (hpos w) hc).symm.le)
  rw [← heq] at hy
  obtain ⟨v, hv, hv'⟩ := mem_image.mp hy
  exact ⟨v, (mem_filter.mp hv).2, hv'⟩

theorem cond_uniform (h : ∀ w, Y w ∈ s (X w))
    (he : ∀ w y, y ∈ s (X w) →
      mass P (pair X Y) (X w, y) = mass P (pair X Y) (X w, Y w)) :
    cond P Y X = ∑ w, P.prob w * log #(s (X w)) := by
  unfold cond
  apply sum_congr rfl
  intro w _
  have hp := (mass_pos P (pair X Y) w).ne'
  have hm : mass P X (X w) = #(s (X w)) * mass P (pair X Y) (pair X Y w) := by
    calc
      _ = ∑ i ∈ univ.filter (fun i => X i = X w), P.prob i := rfl
      _ = ∑ y ∈ s (X w), ∑ i ∈ univ.filter (fun i => X i = X w) with Y i = y, P.prob i := by
        apply Eq.symm
        apply sum_fiberwise_of_maps_to
        intro i hi
        rw [← (mem_filter.mp hi).2]
        exact h i
      _ = ∑ _y ∈ s (X w), mass P (pair X Y) (pair X Y w) := by
        refine sum_congr rfl fun y hy => ?_
        simpa [mass, pair, filter_filter] using he w y hy
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hm, div_mul_eq_div_div_swap, div_self hp, one_div, log_inv, neg_neg]

end InterlacingAndEntropy.Entropy
