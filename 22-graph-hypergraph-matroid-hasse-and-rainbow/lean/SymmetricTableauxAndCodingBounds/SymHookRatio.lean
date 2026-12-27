module

public import SymmetricTableauxAndCodingBounds.SymHookMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Hooks

open Finset YoungDiagram

variable {D : YoungDiagram} {i j u v : ℕ}

def eraseCorner (D : YoungDiagram) (c : ℕ × ℕ) (h : c ∈ corners D) : YoungDiagram where
  cells := D.cells.erase c
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨s,t⟩ he hx
    obtain ⟨ne,hy⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨?_, D.isLowerSet he hy⟩
    rintro rfl
    exact ne (Prod.ext (corner_max h hy he.1 he.2).1 (corner_max h hy he.1 he.2).2)

lemma erase_card {c} (hc : c ∈ corners D) :
    (eraseCorner D c hc).card + 1 = D.card :=
  card_erase_add_one (mem_filter.mp hc).1

lemma edge_ext {x y : ℕ} (f : ∀ z, z < x ↔ z < y) : x = y := by
  have := f x
  have := f y
  omega

lemma erased_row (hc : (u,v) ∈ corners D) (i : ℕ) :
    (eraseCorner D (u,v) hc).rowLen i = if i = u then v else D.rowLen i := by
  have g (j) : j < (eraseCorner D (u,v) hc).rowLen i ↔ j < D.rowLen i ∧ (i,j) ≠ (u,v) := by
    simp [← mem_iff_lt_rowLen, eraseCorner, and_comm]
  have h := (corner_iff.mp hc).2.2
  apply edge_ext
  intro j
  simp only [g, ne_eq, Prod.mk.injEq]
  split <;> grind

lemma erased_col (hc : (u,v) ∈ corners D) (j : ℕ) :
    (eraseCorner D (u,v) hc).colLen j = if j = v then u else D.colLen j := by
  have g (i) : i < (eraseCorner D (u,v) hc).colLen j ↔ i < D.colLen j ∧ (i,j) ≠ (u,v) := by
    simp [← mem_iff_lt_colLen, eraseCorner, and_comm]
  have h := (corner_iff.mp hc).2.1
  apply edge_ext
  intro i
  simp only [g, ne_eq, Prod.mk.injEq]
  split <;> grind

def hook (D : YoungDiagram) (z : ℕ × ℕ) := moves D z.1 z.2 + 1

def product (D : YoungDiagram) := ∏ z ∈ D.cells, hook D z

lemma hook_pos (D : YoungDiagram) : 0 < product D :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

lemma ratio_cancel {n : ℕ} (h : 0 < n) : ratio n * n = (n : ℚ) + 1 := by
  have hn : (n : ℚ) ≠ 0 := by positivity
  rw [ratio, add_mul, one_mul, div_mul_cancel₀ _ hn]

lemma cell_ratio (hc : (u,v) ∈ corners D) (i j : ℕ) :
    (hook D (i,j) : ℚ) =
      (if i < u ∧ j = v then ratio (vert D v i) else 1) *
      (if j < v ∧ i = u then ratio (horiz D u j) else 1) *
      hook (eraseCorner D (u,v) hc) (i,j) := by
  obtain ⟨_,c,r⟩ := corner_iff.mp hc
  have h : hook (eraseCorner D (u,v) hc) (i,j) =
      if (i < u ∧ j = v) ∨ (j < v ∧ i = u) then moves D i j else hook D (i,j) := by
    simp only [hook, moves, erased_row hc, erased_col hc]
    split_ifs <;> grind
  rw [h]
  by_cases e : i < u ∧ j = v
  · obtain ⟨l,rfl⟩ := e
    simp [l, l.ne, vert, hook, ratio_cancel (show 0 < moves D i j by unfold moves; omega)]
  by_cases f : j < v ∧ i = u
  · obtain ⟨l,rfl⟩ := f
    simp [l, l.ne, horiz, hook, ratio_cancel (show 0 < moves D i j by unfold moves; omega)]
  simp [e,f]

theorem hook_ratio (hc : (u,v) ∈ corners D) :
    (product D : ℚ) = mass D (u,v) * product (eraseCorner D (u,v) hc) := by
  let E := eraseCorner D (u,v) hc
  have ev : (∏ z ∈ D.cells, (if z.1 < u ∧ z.2 = v then ratio (vert D v z.1) else 1)) =
      ∏ i ∈ range u, ratio (vert D v i) := by
    rw [← prod_filter]
    symm
    refine prod_bij' (fun i _ => (i,v)) (fun z _ => z.1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨D.up_left_mem (mem_range.mp hi).le le_rfl (corner_iff.mp hc).1,
        mem_range.mp hi, rfl⟩
    · exact fun _ h => mem_range.mpr (mem_filter.mp h).2.1
    · exact fun _ _ => rfl
    · exact fun z h => Prod.ext rfl (mem_filter.mp h).2.2.symm
    · exact fun _ _ => rfl
  have eh : (∏ z ∈ D.cells, (if z.2 < v ∧ z.1 = u then ratio (horiz D u z.2) else 1)) =
      ∏ j ∈ range v, ratio (horiz D u j) := by
    rw [← prod_filter]
    symm
    refine prod_bij' (fun j _ => (u,j)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨D.up_left_mem le_rfl (mem_range.mp hj).le (corner_iff.mp hc).1,
        mem_range.mp hj, rfl⟩
    · exact fun _ h => mem_range.mpr (mem_filter.mp h).2.1
    · exact fun _ _ => rfl
    · exact fun z h => Prod.ext (mem_filter.mp h).2.2.symm rfl
    · exact fun _ _ => rfl
  have hlast : hook E (u,v) = 1 := by simp [E, hook, moves, erased_row, erased_col]
  have he : (∏ z ∈ D.cells, (hook E z : ℚ)) = product E := by
    rw [← prod_erase_mul _ _ ((mem_filter.mp hc).1), hlast, Nat.cast_one, mul_one,
      product, Nat.cast_prod]
    rfl
  rw [product, Nat.cast_prod, prod_congr rfl (fun z _ => cell_ratio hc z.1 z.2),
    prod_mul_distrib, prod_mul_distrib, ev, eh, he]
  rfl

end SymmetricTableauxAndCodingBounds.Hooks
