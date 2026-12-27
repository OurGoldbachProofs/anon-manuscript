module

public import SymmetricTableauxAndCodingBounds.SymHookWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Hooks

open Finset YoungDiagram

variable {D : YoungDiagram} {i j u v : ℕ}

/-- Sum over possible absorbing corners. Each step strictly shortens the hook. -/
theorem absorption (h : (i,j) ∈ D) :
    ∑ c ∈ corners D, probability D i j c = 1 := by
  induction n : moves D i j using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    by_cases hz : moves D i j = 0
    · have hc : (i,j) ∈ corners D := mem_filter.mpr ⟨h,hz⟩
      rw [sum_eq_single_of_mem (i,j) hc]
      · simp [probability, axis_last]
      · rintro ⟨u,v⟩ hg ne
        rw [terminal hc hg, ite_eq_right (Ne.symm ne)]
    have vc (t) (ht : t ∈ Ico (i+1) (D.colLen j)) :
        ∑ c ∈ corners D, probability D t j c = 1 := by
      obtain ⟨l,r⟩ := mem_Ico.mp ht
      have le := D.rowLen_anti i t (by omega)
      apply ih (moves D t j) _ (mem_iff_lt_colLen.mpr r) rfl
      unfold moves at *
      omega
    have hr (t) (ht : t ∈ Ico (j+1) (D.rowLen i)) :
        ∑ c ∈ corners D, probability D i t c = 1 := by
      obtain ⟨l,r⟩ := mem_Ico.mp ht
      have le := D.colLen_anti j t (by omega)
      apply ih (moves D i t) _ (mem_iff_lt_rowLen.mpr r) rfl
      unfold moves at *
      omega
    apply mul_left_cancel₀ (show (moves D i j : ℚ) ≠ 0 by exact_mod_cast hz)
    rw [mul_sum, sum_congr rfl (fun c hc => walk_recursion (u := c.1) (v := c.2) hc i j),
      sum_add_distrib, sum_comm, sum_congr rfl vc, sum_comm, sum_congr rfl hr]
    simp [moves, Nat.card_Ico]
  
def mass (D : YoungDiagram) (c : ℕ × ℕ) :=
  (∏ t ∈ range c.1, ratio (vert D c.2 t)) * ∏ t ∈ range c.2, ratio (horiz D c.1 t)

lemma start_sum (hc : (u,v) ∈ corners D) :
    (∑ z ∈ D.cells, probability D z.1 z.2 (u,v)) = mass D (u,v) := by
  have sub : range (u+1) ×ˢ range (v+1) ⊆ D.cells := by
    rintro ⟨i,j⟩ h
    simp only [mem_product, mem_range] at h
    exact D.up_left_mem (Nat.le_of_lt_succ h.1) (Nat.le_of_lt_succ h.2) (corner_iff.mp hc).1
  rw [← sum_subset sub, sum_product]
  · simp only [probability, ← mul_sum, ← sum_mul, mass]
    simpa [Nat.Ico_zero_eq_range] using congrArg₂ (· * ·)
      (axis_total (vert D v) (Nat.zero_le u)) (axis_total (horiz D u) (Nat.zero_le v))
  · rintro ⟨i,j⟩ _ h
    simp only [mem_product, mem_range] at h
    by_cases g : u < i
    · simp [probability, axis_zero _ g]
    · simp [probability, axis_zero (horiz D u) (show v < j by omega)]

theorem walk_mass (D : YoungDiagram) :
    ∑ c ∈ corners D, mass D c = (D.card : ℚ) := by
  calc
    _ = ∑ c ∈ corners D, ∑ z ∈ D.cells, probability D z.1 z.2 c :=
      sum_congr rfl fun ⟨_,_⟩ h => (start_sum h).symm
    _ = ∑ _ ∈ D.cells, (1 : ℚ) := by
      rw [sum_comm]
      exact sum_congr rfl fun ⟨_,_⟩ h => absorption h
    _ = _ := by simp [YoungDiagram.card]

theorem uniform_walk (D : YoungDiagram) (h : D.card ≠ 0) :
    ∑ c ∈ corners D, mass D c / D.card = 1 := by
  rw [← sum_div, walk_mass, div_self (by exact_mod_cast h)]

end SymmetricTableauxAndCodingBounds.Hooks
