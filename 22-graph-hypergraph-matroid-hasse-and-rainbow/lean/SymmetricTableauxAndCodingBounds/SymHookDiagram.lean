module

public import SymmetricTableauxAndCodingBounds.SymHookRatio
public import SymmetricTableauxAndCodingBounds.TabRS

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Hooks

open Finset YoungDiagram

variable {D : YoungDiagram} {i j u v : ℕ}
open Tableau

def boxes (a : Shape) :=
  (range (height a)).biUnion fun i => ({i} : Finset ℕ) ×ˢ range (a i)

lemma mem_boxes {a : Shape} (ha : Valid a) :
    (i,j) ∈ boxes a ↔ j < a i := by
  simp [boxes]
  exact fun h => by
    by_contra! g
    rw [ha.row_zero ha.height_zero g] at h
    omega

def chart {a : Shape} (ha : Valid a) : YoungDiagram where
  cells := boxes a
  isLowerSet := by
    rintro ⟨s,t⟩ ⟨i,j⟩ he h
    exact (mem_boxes ha).mpr (lt_of_le_of_lt he.2
      (lt_of_lt_of_le ((mem_boxes ha).mp h) (ha.1 he.1)))

theorem chart_size {a : Shape} (ha : Valid a) : (chart ha).card = size a := by
  unfold YoungDiagram.card chart boxes
  dsimp only
  rw [card_biUnion]
  · simp [size]
  · intro i _ j _ h
    exact disjoint_left.mpr fun x hi hj => h
      ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
        (mem_singleton.mp (mem_product.mp hj).1))

theorem chart_rows {a : Shape} (ha : Valid a) : (chart ha).rowLen = a := by
  funext i
  exact edge_ext fun _ => mem_iff_lt_rowLen.symm.trans (mem_boxes ha)

theorem valid_rows (D : YoungDiagram) : Valid D.rowLen := by
  refine ⟨fun _ _ h => D.rowLen_anti _ _ h, D.colLen 0, ?_⟩
  by_contra! h
  have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))
  omega

theorem chart_inverse (D : YoungDiagram) : chart (valid_rows D) = D := by
  ext ⟨i,j⟩
  exact (mem_boxes (valid_rows D)).trans mem_iff_lt_rowLen.symm

theorem size_rows (D : YoungDiagram) : size D.rowLen = D.card := by
  rw [← chart_size (valid_rows D), chart_inverse]

theorem erase_strip {c} (hc : c ∈ corners D) :
    Strip (eraseCorner D c hc).rowLen D.rowLen := by
  obtain ⟨u,v⟩ := c
  intro i
  rw [erased_row hc]
  split
  · next h =>
    subst i
    have hr := (corner_iff.mp hc).2
    refine ⟨by omega, ?_⟩
    by_contra! g
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr g)
    omega
  · exact ⟨le_rfl, D.rowLen_anti _ _ (Nat.le_succ i)⟩

theorem last_corner {E : YoungDiagram} (h : E.cells ⊆ D.cells) (hc : E.card+1 = D.card) :
    ∃ c, ∃ g : c ∈ corners D, E = eraseCorner D c g := by
  obtain ⟨⟨u,v⟩,he⟩ := card_eq_one.mp (show (D.cells \ E.cells).card = 1 by
    rw [card_sdiff_of_subset h]
    unfold YoungDiagram.card at hc
    omega)
  obtain ⟨hu,hv⟩ := mem_sdiff.mp (show (u,v) ∈ D.cells \ E.cells by simp [he])
  have unique (i j) (hi : u ≤ i) (hj : v ≤ j) (hc : (i,j) ∈ D) : i = u ∧ j = v := by
    have g : (i,j) ∈ D.cells \ E.cells :=
      mem_sdiff.mpr ⟨hc, fun f => hv (E.up_left_mem hi hj f)⟩
    simpa [he] using g
  have corner : (u,v) ∈ corners D := by
    have hc := mem_iff_lt_colLen.mp hu
    have hr := mem_iff_lt_rowLen.mp hu
    refine corner_iff.mpr ⟨hu, ?_, ?_⟩
    · by_contra! hn
      have := unique (u+1) v le_self_add le_rfl (mem_iff_lt_colLen.mpr (by omega))
      omega
    · by_contra! hn
      have := unique u (v+1) le_rfl le_self_add (mem_iff_lt_rowLen.mpr (by omega))
      omega
  refine ⟨(u,v),corner,?_⟩
  apply YoungDiagram.ext
  change E.cells = D.cells.erase (u,v)
  ext z
  rw [mem_erase]
  constructor
  · exact fun g => ⟨fun e => hv (e ▸ g), h g⟩
  · rintro ⟨ne,hz⟩
    by_contra e
    exact ne (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨hz,e⟩ : z ∈ {(u,v)}))

lemma erase_injective {b c} (hb : b ∈ corners D) (hc : c ∈ corners D)
    (h : (eraseCorner D b hb).rowLen = (eraseCorner D c hc).rowLen) : b = c := by
  have he : eraseCorner D b hb = eraseCorner D c hc := by
    ext ⟨i,j⟩
    rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, h]
  by_contra ne
  have hm : b ∈ (eraseCorner D c hc).cells := mem_erase.mpr ⟨ne,(mem_filter.mp hb).1⟩
  rw [← he] at hm
  exact notMem_erase _ _ hm

end SymmetricTableauxAndCodingBounds.Hooks
