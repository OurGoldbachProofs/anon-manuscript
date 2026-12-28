import ErdosHajnalBlockadesAndSixVertexSystems.EhbBSparseTree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- A completely explicit loss, independent of the requested leaf size p. -/
def treeCost (h d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => splitCost h d (treeCost h d n)

theorem treeCost_pos (h d n : ℕ) : 0 < treeCost h d n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ _ ih => exact splitCost_pos h d ih

theorem tree_leaf_in (F : SimpleGraph V) {p : ℕ} (d : ℕ) {S : Finset V}
    (hs : p ≤ S.card) : ∃ T ⊆ S, SparseTree F p d 0 T := by
  obtain ⟨T,ht,hT⟩ := Finset.exists_subset_card_eq hs
  exact ⟨T,ht,.leaf hT⟩

/-- Two-color recursion. A split in the first color costs one level of
the first target, and a split in the other color costs one level of the second. -/
theorem free_tree_dichotomy [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {d p : ℕ} (hp : 0 < p) {S : Finset V} {n i j : ℕ}
    (hc : i+j ≤ n) (hs : treeCost (Fintype.card U) d n * p ≤ S.card) :
    (∃ T ⊆ S, SparseTree G p d i T) ∨ (∃ T ⊆ S, SparseTree Gᶜ p d j T) := by
  have h₀ : ∀ n S, treeCost (Fintype.card U) d n * p ≤ (S : Finset V).card → p ≤ S.card :=
    fun m _ h => (Nat.le_mul_of_pos_left _ (treeCost_pos _ _ m)).trans h
  induction n generalizing S i j with
  | zero =>
    have e : i = 0 := by omega
    exact Or.inl (e.symm ▸ tree_leaf_in G d (h₀ _ _ hs))
  | succ n ih =>
    cases i with
    | zero => exact Or.inl (tree_leaf_in G d (h₀ _ _ hs))
    | succ i =>
      cases j with
      | zero => exact Or.inr (tree_leaf_in Gᶜ d (h₀ _ _ hs))
      | succ j =>
        rw [treeCost] at hs
        obtain ⟨F,hF,A,ha,B,hb,ca,cb,dis,back⟩ := split_rows hf hp (treeCost_pos _ _ n) hs
        rcases hF with rfl | rfl
        · rcases ih (i := i) (j := j+1) (by omega) ca.ge with hA | ⟨T,ht,hT⟩
          · rcases ih (i := i) (j := j+1) (by omega) cb.ge with hB | ⟨T,ht,hT⟩
            · exact Or.inl (tree_combine ha hb dis back hA hB)
            · exact Or.inr ⟨T,ht.trans hb,hT⟩
          · exact Or.inr ⟨T,ht.trans ha,hT⟩
        · rcases ih (i := i+1) (j := j) (by omega) ca.ge with ⟨T,ht,hT⟩ | hA
          · exact Or.inl ⟨T,ht.trans ha,hT⟩
          · rcases ih (i := i+1) (j := j) (by omega) cb.ge with ⟨T,ht,hT⟩ | hB
            · exact Or.inl ⟨T,ht.trans hb,hT⟩
            · exact Or.inr (tree_combine ha hb dis back hA hB)

theorem free_sparse_tree [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {d p k : ℕ} (hp : 0 < p) {S : Finset V}
    (hs : treeCost (Fintype.card U) d (2*k) * p ≤ S.card) :
    ∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ T ⊆ S, SparseTree F p d k T := by
  rcases free_tree_dichotomy hf hp (i := k) (j := k) (by omega) hs with t | t
  · exact ⟨G,Or.inl rfl,t⟩
  · exact ⟨Gᶜ,Or.inr rfl,t⟩

end Ehb
