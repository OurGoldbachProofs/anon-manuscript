module

public import StructuralGraphsAndMatroidFlow.SpecPetersenBridge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

/-- Three parallel labels form a bridgeless cubic graph with a perfect matching. -/
theorem threeCopies :
    let p : Fin 3 → Fin 2 := fun _ => 0
    let q : Fin 3 → Fin 2 := fun _ => 1
    (∀ v, incidences p q v = 3) ∧ noBridge p q ∧ (∃ L, edgeFactor p q L) ∧
      (trees p q).card = 3 := by
  intro p q
  have hc : ∀ v, incidences p q v = 3 := by
    unfold p q
    decide
  have hb : noBridge p q := by
    intro U
    unfold p q boundary
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  refine ⟨hc, hb, petersenMultigraph p q hc hb, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  rw [← kirchhoff p q (0 : Fin 2), cofactor, Matrix.det_eq_elem_of_card_eq_one
    (by rw [puncturedCard]; decide) (⟨1, by decide⟩ : {v : Fin 2 // v ≠ 0})]
  simp [lap, Matrix.mul_apply, p, q, directedInc]

/-- One loop at each endpoint and one joining edge form a cubic graph.
The joining edge is a bridge. -/
theorem twoLoopsAndBridge :
    let p : Fin 3 → Fin 2 := ![0,0,1]
    let q : Fin 3 → Fin 2 := ![0,1,1]
    (∀ v, incidences p q v = 3) ∧ ¬ noBridge p q ∧ (trees p q).card = 1 := by
  intro p q
  have hc : ∀ v, incidences p q v = 3 := by
    unfold p q
    decide
  refine ⟨hc, fun h => cubicLoopless p q hc h 0 rfl, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  rw [← kirchhoff p q (0 : Fin 2), cofactor, Matrix.det_eq_elem_of_card_eq_one
    (by rw [puncturedCard]; decide) (⟨1, by decide⟩ : {v : Fin 2 // v ≠ 0})]
  simp [lap, Matrix.mul_apply, p, q, directedInc, Fin.sum_univ_succ]

/-- A single vertex has one spanning tree even with arbitrarily many loops. -/
theorem oneVertexTrees {E : Type*} [Fintype E] (p q : E → Fin 1) :
    (trees p q).card = 1 := by
  apply Nat.cast_injective (R := ℤ)
  rw [← kirchhoff p q (0 : Fin 1), cofactor, Matrix.det_eq_one_of_card_eq_zero
    (by rw [puncturedCard]; decide), Nat.cast_one]

/-- At least two vertices and no edges give a zero tree count. -/
theorem noEdgeTrees (V : Type*) [Fintype V] [DecidableEq V]
    (h : 2 ≤ Fintype.card V) : (spanningTrees (⊥ : SimpleGraph V)).card = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let r : V := Classical.ofNonempty
  have : Nonempty {v // v ≠ r} := Fintype.card_pos_iff.mp (by rw [puncturedCard]; omega)
  apply Nat.cast_injective (R := ℤ)
  rw [← kirchhoffSimple _ r, cofactor, lapMatrix_bot, Nat.cast_zero]
  change (0 : Matrix {v // v ≠ r} {v // v ≠ r} ℤ).det = 0
  exact Matrix.det_zero

end Spectral
end StructuralGraphsAndMatroidFlow
