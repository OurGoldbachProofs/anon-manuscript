import ErdosHajnalBlockadesAndSixVertexSystems.EhbBTreeExtraction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Later blocks see few neighbors in each earlier block. -/
def SparseBlockade (F : SimpleGraph V) (S : Finset V) (p d : ℕ)
    (L : List (Finset V)) : Prop :=
  (∀ A ∈ L, A ⊆ S ∧ A.card = p) ∧
    L.Pairwise (fun A B => Disjoint A B ∧ SparseRows F B A d)

theorem tree_blockade {F : SimpleGraph V} {p d k : ℕ} {T : Finset V}
    (h : SparseTree F p d k T) :
    ∃ L, L.length = 2^k ∧ SparseBlockade F T p d L := by
  induction h with
  | @leaf T e =>
    exact ⟨[T],by simp,by simp [SparseBlockade,e]⟩
  | @fork k A B T _ _ sep cover back ih ih' =>
    obtain ⟨L,hl,hL,pL⟩ := ih
    obtain ⟨R,hr,hR,pR⟩ := ih'
    have ha : A ⊆ T := fun x hx => (cover x).mpr (Or.inl hx)
    have hb : B ⊆ T := fun x hx => (cover x).mpr (Or.inr hx)
    refine ⟨L ++ R,by rw [List.length_append,hl,hr,pow_succ,mul_two],?_,
      List.pairwise_append.mpr ⟨pL,pR,?_⟩⟩
    · intro X hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ⟨(hL X hx).1.trans ha,(hL X hx).2⟩
      · exact ⟨(hR X hx).1.trans hb,(hR X hx).2⟩
    · intro X hx Y hy
      obtain ⟨h₁,h₂⟩ := hL X hx
      have h₃ := (hR Y hy).1
      refine ⟨Disjoint.mono h₁ h₃ sep,?_⟩
      intro y hY
      rw [h₂]
      exact (Nat.mul_le_mul_left d (Finset.card_le_card (rowIn_mono F y h₁))).trans_lt
        (back y (h₃ hY))

theorem blockade_restrict {F : SimpleGraph V} {S T : Finset V} {d p : ℕ}
    {L R : List (Finset V)} (h : SparseBlockade F T p d L) (hr : R.Sublist L) (ht : T ⊆ S) :
    SparseBlockade F S p d R := by
  refine ⟨?_,h.2.sublist hr⟩
  intro A ha
  exact ⟨(h.1 _ (hr.subset ha)).1.trans ht,(h.1 _ (hr.subset ha)).2⟩

/-- For any fixed length and sparsity parameter the width is linear in the order.
The scale factor is the explicit recursive value treeCost. -/
theorem free_blockade [Fintype U] {H : SimpleGraph U} {G : SimpleGraph V}
    (hf : InducedFree H G) {d p k n : ℕ} (hp : 0 < p) (hn : n ≤ 2^k) {S : Finset V}
    (hs : treeCost (Fintype.card U) d (2*k) * p ≤ S.card) :
    ∃ F, (F = G ∨ F = Gᶜ) ∧ ∃ L, L.length = n ∧ SparseBlockade F S p d L := by
  obtain ⟨F,hF,T,ht,hT⟩ := free_sparse_tree hf hp hs
  obtain ⟨L,hl,hL⟩ := tree_blockade hT
  exact ⟨F,hF,L.take n,by rw [List.length_take,hl,min_eq_left hn],
    blockade_restrict hL (List.take_sublist _ _) ht⟩

theorem blockade_indices {F : SimpleGraph V} {S : Finset V} {d p : ℕ}
    {L : List (Finset V)} (h : SparseBlockade F S p d L) :
    ∃ B : Fin L.length → Finset V, (∀ i, B i ⊆ S ∧ (B i).card = p) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        ∀ i j, i < j → SparseRows F (B j) (B i) d := by
  refine ⟨L.get,fun i => h.1 _ (L.get_mem i),?_,fun _ _ hij => (h.2.rel_get_of_lt hij).2⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with e|e
  · exact (h.2.rel_get_of_lt e).1
  · exact (h.2.rel_get_of_lt e).1.symm

end Ehb
