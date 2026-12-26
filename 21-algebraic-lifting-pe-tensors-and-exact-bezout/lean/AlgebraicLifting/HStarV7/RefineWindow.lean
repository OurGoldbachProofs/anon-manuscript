import AlgebraicLifting.HStarV7.RefineSign

/-! Window representatives are uniquely recovered from their fractional parts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7
open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Classical

namespace Stellar

def trim (x : ℝ) := if x = 1 then (0 : ℝ) else x

def move (t x : ℝ) : ℕ := if trim x = 0 then digit t else 0

theorem trim_zero {x : ℝ} : trim x = 0 ↔ x = 0 ∨ x = 1 := by
  unfold trim
  split <;> simp_all

theorem recover {t x : ℝ} (h : window t x) : x - move t x = trim x := by
  by_cases he : trim x = 0
  · rw [move,ite_eq_left he,he]
    rcases trim_zero.mp he with rfl|rfl
    · simp [digit,not_lt_of_ge (h.1.2 rfl).le]
    have hn := h.2.2 (sub_self _)
    simp [digit,neg_pos.mp hn]
  have hn : x ≠ 1 := fun h => he (trim_zero.mpr (Or.inr h))
  rw [move,ite_eq_right he,Nat.cast_zero,sub_zero,trim,ite_eq_right hn]

theorem restore {t x v : ℝ} (h : window t x) (hv : v ≠ 0) :
    window v (trim x + move v x) ∧ trim (trim x + move v x) = trim x := by
  by_cases he : trim x = 0
  · rw [move,ite_eq_left he,he]
    unfold window
    rcases hv.lt_or_gt with hn|hp
    · simp [digit,hn,side,trim]
    simp [digit,hp,not_lt_of_ge hp.le,side,trim]
  have hx : x ≠ 1 := fun h => he (trim_zero.mpr (Or.inr h))
  have hy : x ≠ 0 := fun h => he (trim_zero.mpr (Or.inl h))
  rw [move,ite_eq_right he,Nat.cast_zero,add_zero,trim,ite_eq_right hx]
  exact ⟨⟨⟨h.1.1,fun e => (hy e).elim⟩,h.2.1,fun e => (hx (sub_eq_zero.mp e).symm).elim⟩,
    ite_eq_right hx⟩

theorem trim_inj {t x y : ℝ} (hx : window t x) (hy : window t y)
    (he : trim x = trim y) : x = y := by
  have hn : move t x = move t y := by rw [move,move,he]
  have h := recover hx
  rw [hn,he,← recover hy] at h
  linarith only [h]

theorem window_digit {v : ℝ} (hv : v ≠ 0) :
    window v (digit v : ℝ) ∧ trim (digit v) = 0 := by
  unfold window
  rcases hv.lt_or_gt with hn|hp
  · simp [digit,hn,side,trim]
  simp [digit,hp,not_lt_of_ge hp.le,side,trim]

variable {β : Type} [Fintype β] {z u v : β → ℝ}

def active (z x : β → ℝ) := (posRays z).filter fun j => trim (x j) = 0

theorem active_sub (z x : β → ℝ) : active z x ⊆ posRays z := filter_subset _ _

theorem move_sum {i : β} {x : β → ℝ} (h : signs z u v i)
    (hi : i ∈ active z x) (hz : ∀ j, 0 ≤ z j)
    (hs : score (active z x) (slope z u) i = below (active z x) (slope z u) 0) :
    (∑ j, move (u j) (x j)) = ∑ j, move (v j) (x j) := by
  let E := active z x
  have he : (∑ j ∈ E, move (u j) (x j)) = ∑ j ∈ E, move (v j) (x j) := by
    have hp (w : β → ℝ) : (∑ j ∈ E, move (w j) (x j)) = ∑ j ∈ E, digit (w j) :=
      sum_congr rfl fun j hj => ite_eq_left (mem_filter.mp hj).2
    rw [hp,hp,parent_sum (active_sub z x),child_sum h (active_sub z x) hi,hs]
  rw [← sum_sdiff (f := fun j => move (u j) (x j)) (subset_univ E),
    ← sum_sdiff (f := fun j => move (v j) (x j)) (subset_univ E),he]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  by_cases hx : trim (x j) = 0
  · have hj' : z j = 0 := (hz j).eq_or_lt.resolve_right
      (fun hp => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,hx⟩))
      |>.symm
    rw [sign_out h (ray_pos (active_sub _ _ hi)) hj']
  simp [move,hx]

end Stellar

end AlgebraicLifting.HStarV7
