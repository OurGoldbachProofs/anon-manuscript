import GraphReconstructionDeckAndAlgebraicSystems.GrdKelly
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem weightTransfer (h : SameVDeck G H) (f : SimpleGraph V → Finset V → ℕ)
    (hf : LocalWeight f) :
    (∑ S : Finset V, f G S) = ∑ S : Finset V, f H S ↔
      f G Finset.univ = f H Finset.univ := by
  let w (A : SimpleGraph V) (S : Finset V) := if S = Finset.univ then 0 else f A S
  have hw : LocalWeight w := by
    intro A B p S e
    have hm : S.map p.toEmbedding = Finset.univ ↔ S = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Finset.card_map, Finset.card_eq_iff_eq_univ]
    simp only [w, hm, hf A B p S e]
  have hs := kellyRecover h w hw (by simp [w]) (by simp [w])
  have key (A : SimpleGraph V) :
      (∑ S, w A S) + f A Finset.univ = ∑ S, f A S := by
    conv_lhs => rhs; rw [← Fintype.sum_ite_eq' Finset.univ (f A)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases ht : S = Finset.univ <;> simp [w, ht]
  rw [← key G, ← key H, hs, Nat.add_left_cancel_iff]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def coverWeight (f : I → SimpleGraph V → Finset V → ℕ)
    (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ T : I → Finset V, if Finset.univ.biUnion T = S then ∏ i, f i G (T i) else 0

theorem coverProduct (f : I → SimpleGraph V → Finset V → ℕ) (G : SimpleGraph V) :
    (∏ i, ∑ S : Finset V, f i G S) = ∑ S, coverWeight f G S := by
  unfold coverWeight
  rw [Fintype.prod_sum, Finset.sum_comm]
  simp

theorem coverLocal (f : I → SimpleGraph V → Finset V → ℕ) (hf : ∀ i, LocalWeight (f i)) :
    LocalWeight (coverWeight f) := by
  intro A B p S e
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl I) p.finsetCongr)
  intro T
  change _ = if Finset.univ.biUnion (fun i => (T i).map p.toEmbedding) =
      S.map p.toEmbedding then ∏ i, f i B ((T i).map p.toEmbedding) else 0
  have ht : Finset.univ.biUnion (fun i => (T i).map p.toEmbedding) =
      (Finset.univ.biUnion T).map p.toEmbedding := by
    ext x
    obtain ⟨a, rfl⟩ := p.surjective x
    simp
  simp only [ht, Finset.map_inj]
  split
  · rename_i eq
    apply Finset.prod_congr rfl
    intro i _
    have sub : T i ⊆ S := eq ▸ Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
    exact hf i A B p _ fun a ha b hb => e a (sub ha) b (sub hb)
  · rfl

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {G H : SimpleGraph V}

theorem kocayLemma (h : SameVDeck G H) (f : I → SimpleGraph V → Finset V → ℕ)
    (hf : ∀ i, LocalWeight (f i)) (ht : ∀ i, f i G Finset.univ = f i H Finset.univ) :
    coverWeight f G Finset.univ = coverWeight f H Finset.univ := by
  apply (weightTransfer h _ (coverLocal f hf)).mp
  rw [← coverProduct, ← coverProduct]
  exact Finset.prod_congr rfl fun i _ => (weightTransfer h _ (hf i)).mpr (ht i)

theorem properKocay (h : SameVDeck G H) (f : I → SimpleGraph V → Finset V → ℕ)
    (hf : ∀ i, LocalWeight (f i)) (ht : ∀ i A, f i A Finset.univ = 0) :
    coverWeight f G Finset.univ = coverWeight f H Finset.univ :=
  kocayLemma h f hf fun i => (ht i G).trans (ht i H).symm

end GraphReconstructionDeckAndAlgebraicSystems
