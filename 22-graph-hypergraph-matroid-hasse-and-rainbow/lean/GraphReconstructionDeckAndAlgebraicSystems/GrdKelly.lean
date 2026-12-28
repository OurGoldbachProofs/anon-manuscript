import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

def layer (f : Finset V → ℕ) (k : ℕ) : ℕ :=
  ∑ S : Finset V, if S.card = k then f S else 0

def deletedLayer (f : Finset V → ℕ) (k : ℕ) (v : V) : ℕ :=
  ∑ S : Finset V, if v ∉ S ∧ S.card = k then f S else 0

theorem kellyExact (f : Finset V → ℕ) (k : ℕ) :
    ∑ v : V, deletedLayer f k v = (Fintype.card V - k) * layer f k := by
  unfold deletedLayer layer
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases e : S.card = k
  · simp only [e, and_true, ↓reduceIte]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, e]
  · simp [e]

theorem kellyNat (f : Finset V → ℕ) {k : ℕ} (h : k < Fintype.card V) :
    layer f k = (∑ v : V, deletedLayer f k v) / (Fintype.card V - k) := by
  rw [kellyExact, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt h)]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

def LocalWeight (f : SimpleGraph V → Finset V → ℕ) : Prop :=
  ∀ (A B : SimpleGraph V) (p : Equiv.Perm V) (S : Finset V),
    (∀ a ∈ S, ∀ b ∈ S, A.Adj a b ↔ B.Adj (p a) (p b)) →
    f A S = f B (S.map p.toEmbedding)

theorem kellyLayer (h : SameVDeck G H) (f : SimpleGraph V → Finset V → ℕ)
    (hf : LocalWeight f) {k : ℕ} (hk : k < Fintype.card V) :
    layer (f G) k = layer (f H) k := by
  obtain ⟨q, hq⟩ := h
  rw [kellyNat _ hk, kellyNat (f H) hk]
  congr 1
  refine Fintype.sum_equiv q _ _ ?_
  intro v
  obtain ⟨p, hp, e⟩ := hq v
  unfold deletedLayer
  refine Fintype.sum_equiv p.finsetCongr _ _ ?_
  intro S
  change _ = if q v ∉ S.map p.toEmbedding ∧ (S.map p.toEmbedding).card = k then
    f H (S.map p.toEmbedding) else 0
  rw [← hp, Finset.card_map]
  have m : p v ∈ S.map p.toEmbedding ↔ v ∈ S := Finset.mem_map' _
  simp only [m]
  split
  · rename_i hs
    exact hf G H p S fun a ha b hb =>
      e a b (fun he => hs.1 (he ▸ ha)) (fun he => hs.1 (he ▸ hb))
  · rfl

theorem properSum (f : Finset V → ℕ) (h : f Finset.univ = 0) :
    (∑ S : Finset V, f S) = ∑ k ∈ Finset.range (Fintype.card V), layer f k := by
  unfold layer
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases e : S = Finset.univ
  · simp [e, h]
  · have ht : S.card < Fintype.card V := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr e)
    simp [ht]

theorem kellyRecover (h : SameVDeck G H) (f : SimpleGraph V → Finset V → ℕ)
    (hf : ∀ (A B : SimpleGraph V) (p : Equiv.Perm V) (S : Finset V),
      (∀ a ∈ S, ∀ b ∈ S, A.Adj a b ↔ B.Adj (p a) (p b)) →
      f A S = f B (S.map p.toEmbedding))
    (hg : f G Finset.univ = 0) (hh : f H Finset.univ = 0) :
    (∑ S : Finset V, f G S) = ∑ S : Finset V, f H S := by
  rw [properSum _ hg, properSum _ hh]
  exact Finset.sum_congr rfl fun _ hk => kellyLayer h f hf (Finset.mem_range.mp hk)

end GraphReconstructionDeckAndAlgebraicSystems
