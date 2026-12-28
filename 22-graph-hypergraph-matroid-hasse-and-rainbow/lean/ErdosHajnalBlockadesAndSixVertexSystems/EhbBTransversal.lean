import ErdosHajnalBlockadesAndSixVertexSystems.EhbBBlockade

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Removing the neighbors of all selected later vertices costs at most half
of a block, provided the reciprocal sparsity is twice their number. -/
theorem blockade_clean {F : SimpleGraph V} {A Y : Finset V} {d : ℕ}
    (hd : 0 < d) (h : 2 * Y.card ≤ d) (dis : Disjoint A Y)
    (hs : SparseRows F Y A d) :
    ∃ T ⊆ A, A.card ≤ 2*T.card ∧ FullCross Fᶜ T Y := by
  classical
  let D := Y.biUnion (fun y => rowIn F y A)
  have hD : D.card ≤ links F Y A := Finset.card_biUnion_le
  have h₁ : 2 * D.card ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    have e : d * links F Y A ≤ Y.card * A.card := links_upper (fun x hx => (hs x hx).le)
    calc
      _ = 2 * (d * D.card) := by ring
      _ ≤ 2 * (Y.card * A.card) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left d hD).trans e)
      _ ≤ d * A.card := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h
  have h₂ := Finset.card_le_card_sdiff_add_card (s := A) (t := D)
  refine ⟨A \ D,Finset.sdiff_subset,by omega,?_⟩
  intro x hx y hy
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hx
  rw [SimpleGraph.compl_adj]
  refine ⟨?_,fun e => hn (Finset.mem_biUnion.mpr ⟨y,hy,rowIn_spec.mpr ⟨ha,e.symm⟩⟩)⟩
  rintro rfl
  exact Finset.disjoint_left.mp dis ha hy

/-- A stable set with exactly t vertices per block. Each block needs only a
local guarantee on its subsets of at least half size. -/
theorem blockade_stable [DecidableEq V] {F : SimpleGraph V} {S : Finset V} {d p t : ℕ}
    {L : List (Finset V)} (h : SparseBlockade F S p d L) (hd : 0 < d)
    (hn : 2 * (L.length*t) ≤ d)
    (localBound : ∀ A ∈ L, ∀ T ⊆ A, p ≤ 2*T.card →
      ∃ X ⊆ T, X.card = t ∧ Fᶜ.IsClique X) :
    ∃ W : Finset V, Fᶜ.IsClique W ∧ W.card = L.length*t ∧
      (∀ x ∈ W, ∃ A ∈ L, x ∈ A) ∧ ∀ A ∈ L, (W ∩ A).card = t := by
  classical
  induction L with
  | nil => exact ⟨∅,by simp [SimpleGraph.IsClique]⟩
  | cons A L ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h.2
    have h' : SparseBlockade F S p d L := ⟨fun _ e => h.1 _ (List.mem_cons_of_mem _ e),tail⟩
    have hn' : 2 * (L.length*t) ≤ d := by
      rw [List.length_cons,add_mul,one_mul] at hn
      omega
    obtain ⟨Y,hy,cy,hY,hm⟩ := ih h' hn'
      (fun _ e => localBound _ (List.mem_cons_of_mem _ e))
    have dis : Disjoint A Y := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hx'
      obtain ⟨B,hb,hB⟩ := hY x hx'
      exact Finset.disjoint_left.mp (head B hb).1 hx hB
    have sp : SparseRows F Y A d := by
      intro y hy'
      obtain ⟨B,hb,hB⟩ := hY y hy'
      exact (head B hb).2 y hB
    obtain ⟨T,ht,ct,cross⟩ := blockade_clean hd (by rwa [cy]) dis sp
    have hA : A ∈ A :: L := List.mem_cons_self
    rw [(h.1 A hA).2] at ct
    obtain ⟨X,hx,cx,hX⟩ := localBound A hA T ht ct
    have hxa := hx.trans ht
    refine ⟨X ∪ Y,fullCross_union (fun _ h₁ => cross _ (hx h₁)) hX hy,?_,?_,?_⟩
    · rw [Finset.card_union_of_disjoint (Disjoint.mono_left hxa dis),cy,cx,
        List.length_cons,add_mul,one_mul,add_comm]
    · intro x e
      rcases Finset.mem_union.mp e with h₁|h₂
      · exact ⟨A,hA,hxa h₁⟩
      obtain ⟨B,hb,hB⟩ := hY x h₂
      exact ⟨B,List.mem_cons_of_mem _ hb,hB⟩
    · intro B hb
      rcases List.mem_cons.mp hb with rfl|e
      · rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hxa,
          Finset.disjoint_iff_inter_eq_empty.mp dis.symm,Finset.union_empty,cx]
      · have hxb := Disjoint.mono_left hxa (head B e).1
        rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp hxb,
          Finset.empty_union,hm B e]

end Ehb
