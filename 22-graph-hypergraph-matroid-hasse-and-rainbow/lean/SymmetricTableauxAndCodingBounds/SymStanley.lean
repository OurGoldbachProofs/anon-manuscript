module

public import SymmetricTableauxAndCodingBounds.SymContent
public import SymmetricTableauxAndCodingBounds.TabLattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Hooks

open Tableau YoungDiagram Finset

/-- At the all-ones alphabet the generating function counts tableaux. -/
lemma cardinal_schur (a : Shape) (m : ℕ) :
    Tableau.schur a (fun _ : Fin m => (1 : ℚ)) = Fintype.card (SSYT a m) := by
  simp [Tableau.schur,weight]

/-- The hook-content formula in natural numbers, including the empty alphabet. -/
theorem stanley (D : YoungDiagram) (m : ℕ) :
    Fintype.card (SSYT D.rowLen m) * product D = ∏ z ∈ D.cells, (m + z.2 - z.1) := by
  by_cases h : D.rowLen m = 0
  · have e := specialized_content h
    unfold padRows at e
    rw [lattice_schur (valid_rows D) h, cardinal_schur] at e
    exact_mod_cast e
  · rw [(content_vanish h).1, zero_mul, (content_vanish h).2]

/-- Signed content, in zero-based coordinates. When a column is too tall
the cell (m,0) contributes an actual zero before any negative factors. -/
theorem hook_content (D : YoungDiagram) (m : ℕ) :
    (Fintype.card (SSYT D.rowLen m) : ℤ) * (∏ z ∈ D.cells, (hook D z : ℤ)) =
    ∏ z ∈ D.cells, ((m : ℤ) + z.2 - z.1) := by
  rw [← Nat.cast_prod, ← Nat.cast_mul, ← show product D = ∏ i ∈ D.cells, hook D i from rfl, stanley D m]
  by_cases h : D.rowLen m = 0
  · rw [Nat.cast_prod]
    refine prod_congr rfl fun z hz => ?_
    have l : z.1 < m := finite_height h hz
    rw [Nat.cast_sub (show z.1 ≤ m + z.2 by omega), Nat.cast_add]
  · rw [(content_vanish h).2, Nat.cast_zero]
    exact (prod_eq_zero (i := (m,0)) (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))
      (by simp)).symm

theorem hook_content_shape {a : Shape} (ha : Valid a) (m : ℕ) :
    (Fintype.card (SSYT a m) : ℤ) * (∏ z ∈ (chart ha).cells, (hook (chart ha) z : ℤ)) =
    ∏ z ∈ (chart ha).cells, ((m : ℤ) + z.2 - z.1) := by
  simpa only [chart_rows] using hook_content (chart ha) m

end SymmetricTableauxAndCodingBounds.Hooks
