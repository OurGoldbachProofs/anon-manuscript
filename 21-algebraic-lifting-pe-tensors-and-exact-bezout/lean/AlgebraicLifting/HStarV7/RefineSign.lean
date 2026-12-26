import AlgebraicLifting.HStarV7.RefineRank

/-! Negative-coordinate counts on the support of an inserted point. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7
open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Classical

namespace Stellar

variable {β : Type} [Fintype β] {z u v : β → ℝ}

def slope (z u : β → ℝ) := fun j => u j / z j

def digit (t : ℝ) : ℕ := if t < 0 then 1 else 0

def signs (z u v : β → ℝ) (i : β) : Prop :=
  v i = slope z u i ∧ ∀ j, j ≠ i → v j = u j - slope z u i * z j

theorem ray_pos {j : β} (hj : j ∈ posRays z) : 0 < z j := (mem_filter.mp hj).2

theorem slope_inj {g : posRays z → β → ℝ}
    (hc : ∀ i, signs z u (g i) i.val) (ht : ∀ i j, g i j ≠ 0) :
    Set.InjOn (slope z u) ↑(posRays z) := by
  intro i hi j hj he
  by_contra h
  apply ht ⟨i,hi⟩ j
  rw [(hc ⟨i,hi⟩).2 j (Ne.symm h),he,slope,div_mul_cancel₀ _ (ray_pos hj).ne',sub_self]

omit [Fintype β] in
theorem sign_out {i j : β} (h : signs z u v i) (hi : 0 < z i) (hj : z j = 0) :
    v j = u j := by
  have hn : j ≠ i := by rintro rfl; exact hi.ne' hj
  rw [h.2 j hn,hj,mul_zero,sub_zero]

theorem parent_sum {E : Finset β} (hE : E ⊆ posRays z) :
    (∑ j ∈ E, digit (u j)) = below E (slope z u) 0 := by
  rw [below,card_filter]
  exact sum_congr rfl fun j hj => by
    simp only [digit,slope,div_lt_iff₀ (ray_pos (hE hj)),zero_mul]

theorem child_sum {i : β} {E : Finset β} (h : signs z u v i)
    (hE : E ⊆ posRays z) (hi : i ∈ E) :
    (∑ j ∈ E, digit (v j)) = score E (slope z u) i := by
  rw [score,below,card_filter,← add_sum_erase _ _ hi,← add_sum_erase E _ hi]
  rw [digit,h.1,ite_eq_right (lt_irrefl _),zero_add,add_comm]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hp := ray_pos (hE (mem_of_mem_erase hj))
  have he : v j < 0 ↔ slope z u j < slope z u i := by
    rw [h.2 j (mem_erase.mp hj).1,sub_neg]
    exact (div_lt_iff₀ hp).symm
  simp only [digit,he]

theorem total_sum {i : β} (h : signs z u v i) (hi : i ∈ posRays z) (hz : ∀ j, 0 ≤ z j) :
    (∑ j, digit (v j)) = outside z u + score (posRays z) (slope z u) i := by
  rw [← sum_filter_add_sum_filter_not univ (fun j => 0 < z j) (fun j => digit (v j))]
  erw [child_sum h (Subset.refl _) hi,add_comm]
  congr 1
  rw [outside,card_filter,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases (hz j).eq_or_lt with he|hp
  · simp [he.symm,sign_out h (ray_pos hi) he.symm,digit]
  simp [hp,hp.ne']

end Stellar

end AlgebraicLifting.HStarV7
