import GraphReconstructionDeckAndAlgebraicSystems.GrdBlock
import GraphReconstructionDeckAndAlgebraicSystems.GrdExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem spliceBlocks (hm : dartMass G = dartMass H) (S T U W : Finset V)
    (hst : S ∪ T = Finset.univ) (hd : Disjoint S T)
    (hw : U ∪ W = Finset.univ) (hs : BlockIso G S H U) (ht : BlockIso G T H W)
    (cut : ∀ a ∈ S, ∀ b ∈ T, ¬G.Adj a b) : Nonempty (G ≃g H) := by
  have dis : Disjoint U W := by
    apply Finset.card_union_eq_card_add_card.mp
    rw [hw, blockSize hs, blockSize ht, ← Finset.card_union_of_disjoint hd, hst]
  obtain ⟨p, rfl, hp⟩ := hs
  obtain ⟨q, rfl, hq⟩ := ht
  let g := fun x => if x ∈ S then p x else q x
  have mem (x : V) (hx : x ∉ S) : x ∈ T := by
    have : x ∈ S ∪ T := hst.symm ▸ Finset.mem_univ x
    exact (Finset.mem_union.mp this).resolve_left hx
  have ne (x y : V) (hx : x ∈ S) (hy : y ∉ S) : p x ≠ q y := by
    intro e
    have m := Finset.mem_map_of_mem p.toEmbedding hx
    change p x ∈ _ at m
    rw [e] at m
    exact Finset.disjoint_left.mp dis m (Finset.mem_map_of_mem q.toEmbedding (mem y hy))
  have hi : Function.Injective g := by
    intro x y e
    unfold g at e
    split at e <;> split at e
    · exact p.injective e
    · exact (ne _ _ (by assumption) (by assumption) e).elim
    · exact (ne _ _ (by assumption) (by assumption) e.symm).elim
    · exact q.injective e
  refine fullFromInclusion (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi, rfl⟩)) hm ?_
  intro x y a
  change H.Adj (g x) (g y)
  unfold g
  split <;> split
  · exact (hp _ (by assumption) _ (by assumption)).mp a
  · exact (cut _ (by assumption) _ (mem _ (by assumption)) a).elim
  · exact (cut _ (by assumption) _ (mem _ (by assumption)) a.symm).elim
  · exact (hq _ (mem _ (by assumption)) _ (mem _ (by assumption))).mp a

end GraphReconstructionDeckAndAlgebraicSystems
