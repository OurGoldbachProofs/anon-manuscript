import ErdosHajnalBlockadesAndSixVertexSystems.EhbBPureGrowth
import ErdosHajnalBlockadesAndSixVertexSystems.EhbBGyarfasStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Products add across a blockade whose pairs have the same color.
The ambient set may be larger than the union of the blocks. -/
theorem product_pure_list {G : SimpleGraph V} {S : Finset V} {L : List (Finset V)} {m : ℕ}
    (hs : ∀ A ∈ L, A ⊆ S) (hp : ∀ A ∈ L, ProductAtLeast G A m)
    (h : L.Pairwise (FullCross G) ∨ L.Pairwise (FullCross Gᶜ)) :
    ProductAtLeast G S (L.length*m) := by
  classical
  induction L generalizing S with
  | nil =>
    exact ⟨∅,Finset.empty_subset _,∅,Finset.empty_subset _,by simp [SimpleGraph.IsClique]⟩
  | cons A L ih =>
    let B := S.filter (fun v => ∃ X ∈ L, v ∈ X)
    have hb : B ⊆ S := Finset.filter_subset _ _
    have h₁ : ∀ X ∈ L, X ⊆ B := fun X hx v hv =>
      Finset.mem_filter.mpr ⟨hs X (List.mem_cons_of_mem _ hx) hv,X,hx,hv⟩
    have h₂ : ∀ X ∈ L, ProductAtLeast G X m := fun _ e => hp _ (List.mem_cons_of_mem _ e)
    have step : ∀ F : SimpleGraph V, (A :: L).Pairwise (FullCross F) →
        FullCross F A B ∧ L.Pairwise (FullCross F) := by
      intro F hf
      obtain ⟨e₁,e₂⟩ := List.pairwise_cons.mp hf
      refine ⟨?_,e₂⟩
      intro x hx v hv
      obtain ⟨X,hx',hv'⟩ := (Finset.mem_filter.mp hv).2
      exact e₁ X hx' _ hx _ hv'
    rw [List.length_cons,add_mul,one_mul,add_comm]
    refine product_pure_add (hs A List.mem_cons_self) hb (hp A List.mem_cons_self)
      (ih h₁ h₂ (h.imp (fun e => (step G e).2) (fun e => (step Gᶜ e).2))) ?_
    exact h.imp (fun e => (step G e).1) (fun e => (step Gᶜ e).1)

/-- Greedy independent set with the closed-neighborhood cost accounted for. -/
theorem independent_by_degree {G : SimpleGraph V} {A : Finset V} {m d : ℕ}
    (hd : 0 < d) (h : ∀ x ∈ A, (rowIn G x A).card < d) (hn : d*m ≤ A.card) :
    ∃ Y ⊆ A, Gᶜ.IsClique Y ∧ Y.card = m := by
  classical
  induction m generalizing A with
  | zero => exact ⟨∅,Finset.empty_subset _,by simp [SimpleGraph.IsClique]⟩
  | succ m ih =>
    rw [mul_add,mul_one] at hn
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hs : farSide G x A ⊆ A := fun _ e => (farSide_spec.mp e).1
    have hc := farSide_card G x A
    have hx' := h x hx
    obtain ⟨Y,hy,hY,cY⟩ := ih
      (fun y e => (Finset.card_le_card (rowIn_mono G y hs)).trans_lt (h y (hs e))) (by omega)
    have cross : FullCross Gᶜ {x} Y := by
      intro z hz y e
      rw [Finset.mem_singleton] at hz
      rw [hz]
      exact (farSide_spec.mp (hy e)).2
    refine ⟨{x} ∪ Y,Finset.union_subset (Finset.singleton_subset_iff.mpr hx) (hy.trans hs),
      fullCross_union cross (by simp [SimpleGraph.IsClique]) hY,?_⟩
    rw [Finset.card_union_of_disjoint (fullCross_disjoint cross),Finset.card_singleton,cY,add_comm]

theorem product_by_degree {G : SimpleGraph V} {S A : Finset V} {m d : ℕ}
    (ha : A ⊆ S) (hd : 0 < d) (h : ∀ x ∈ A, (rowIn G x A).card < d)
    (hn : d*m ≤ A.card) (hs : S.Nonempty) : ProductAtLeast G S m := by
  obtain ⟨Y,hy,hY,cY⟩ := independent_by_degree hd h hn
  obtain ⟨x,hx⟩ := hs
  exact ⟨{x},Finset.singleton_subset_iff.mpr hx,Y,hy.trans ha,
    by simp [SimpleGraph.IsClique],hY,by simp [cY]⟩

end Ehb
