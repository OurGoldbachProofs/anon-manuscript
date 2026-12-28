import GraphReconstructionDeckAndAlgebraicSystems.GrdProperWeights
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

def BlockIso (F : SimpleGraph V) (S : Finset V) (A : SimpleGraph V) (T : Finset V) : Prop :=
  ∃ p : Equiv.Perm V, S.map p.toEmbedding = T ∧
    ∀ a ∈ S, ∀ b ∈ S, F.Adj a b ↔ A.Adj (p a) (p b)

theorem blockRefl (F : SimpleGraph V) (S : Finset V) : BlockIso F S F S :=
  ⟨Equiv.refl _, by simp, fun _ _ _ _ => Iff.rfl⟩

theorem blockSize {F A : SimpleGraph V} {S T : Finset V}
    (h : BlockIso F S A T) : T.card = S.card := by
  obtain ⟨p, rfl, _⟩ := h
  exact Finset.card_map _

theorem blockMove {F A B : SimpleGraph V} {S T : Finset V} (p : Equiv.Perm V)
    (e : ∀ a ∈ T, ∀ b ∈ T, A.Adj a b ↔ B.Adj (p a) (p b)) :
    BlockIso F S A T ↔ BlockIso F S B (T.map p.toEmbedding) := by
  constructor
  · rintro ⟨q, rfl, h⟩
    exact ⟨q.trans p, (Finset.map_map q.toEmbedding p.toEmbedding S).symm,
      fun a ha b hb => (h a ha b hb).trans
        (e _ (Finset.mem_map_of_mem q.toEmbedding ha) _ (Finset.mem_map_of_mem q.toEmbedding hb))⟩
  · rintro ⟨q, hq, h⟩
    let r := q.trans p.symm
    have hm : S.map r.toEmbedding = T := by
      apply (Finset.map_inj (f := p.toEmbedding)).mp
      rw [Finset.map_map, ← hq]
      congr 1
      exact Function.Embedding.ext fun a => p.apply_symm_apply (q a)
    refine ⟨r, hm, fun a ha b hb => ?_⟩
    have hr (x) (hx : x ∈ S) : r x ∈ T := hm ▸ Finset.mem_map_of_mem r.toEmbedding hx
    simpa [r] using (h a ha b hb).trans (by
      simpa [r] using (e _ (hr a ha) _ (hr b hb)).symm :
      B.Adj (q a) (q b) ↔ A.Adj (r a) (r b))

noncomputable def blockWeight (F : SimpleGraph V) (S : Finset V)
    (A : SimpleGraph V) (T : Finset V) : ℕ := by
  classical
  exact if BlockIso F S A T then 1 else 0

theorem blockLocal (F : SimpleGraph V) (S : Finset V) : LocalWeight (blockWeight F S) := by
  intro A B p T e
  classical
  simp only [blockWeight, blockMove (F := F) (S := S) p e]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem pairedBlocks (h : SameVDeck G H) (S T : Finset V) (hs : S ≠ Finset.univ)
    (ht : T ≠ Finset.univ) (hu : S ∪ T = Finset.univ) :
    ∃ U W, U ∪ W = Finset.univ ∧ BlockIso G S H U ∧ BlockIso G T H W := by
  classical
  let a : Bool → Finset V := fun i => if i then S else T
  let f := fun i => blockWeight G (a i)
  have u (z : Bool → Finset V) : Finset.univ.biUnion z = z true ∪ z false := by
    ext x
    simp [or_comm]
  have p := properKocay h f (fun i => blockLocal G (a i)) (by
    intro i A
    have he : ¬ BlockIso G (a i) A Finset.univ := by
      intro b
      have e := (Finset.card_eq_iff_eq_univ (a i)).mp
        ((blockSize b).symm.trans Finset.card_univ)
      cases i
      · exact ht e
      · exact hs e
    simp [f, blockWeight, he])
  have hpos : coverWeight f G Finset.univ ≠ 0 := by
    apply Nat.ne_of_gt
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨a, Finset.mem_univ _, ?_⟩
    have hU : Finset.univ.biUnion a = Finset.univ := (u a).trans hu
    simp only [hU, ↓reduceIte, f, blockWeight, blockRefl, Finset.prod_const_one,
      Nat.zero_lt_one]
  rw [p] at hpos
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  rw [u, Fintype.prod_bool] at hz
  have e : z true ∪ z false = Finset.univ := by
    by_contra hh
    simp [hh] at hz
  refine ⟨z true, z false, e, ?_⟩
  apply And.symm
  simpa [f, blockWeight, a, e] using hz

end GraphReconstructionDeckAndAlgebraicSystems
