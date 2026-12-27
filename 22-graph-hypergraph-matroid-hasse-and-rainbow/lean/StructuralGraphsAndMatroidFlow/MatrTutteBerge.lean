module

public import StructuralGraphsAndMatroidFlow.MatrTutteJoin

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace TutteBerge
variable {V W : Type*} {G : SimpleGraph V} {d : ℕ}

def trim (M : (pad G d).Subgraph) : G.Subgraph where
  verts := {v | ∃ w : V, M.Adj (.inl v) (.inl w)}
  Adj v w := M.Adj (.inl v) (.inl w)
  adj_sub h := M.adj_sub h
  edge_vert h := ⟨_, h⟩
  symm.symm _ _ h := M.adj_symm h

lemma trimMatching {M : (pad G d).Subgraph} (hm : M.IsMatching) :
    (trim M).IsMatching := by
  rintro v ⟨w, h⟩
  exact ⟨w, h, fun _ h' => Sum.inl_injective (hm.eq_of_adj_left h' h)⟩

variable [Finite V]

omit [Finite V] in
lemma trimUncovered {M : (pad G d).Subgraph} (hm : M.IsPerfectMatching) :
    (trim M).vertsᶜ.ncard ≤ d := by
  have h (v : ↥((trim M).vertsᶜ)) : ∃ i : Fin d, M.Adj (.inl v.val) (.inr i) := by
    obtain ⟨w | i, hw, _⟩ := Subgraph.isPerfectMatching_iff.mp hm (.inl v.val)
    · exact (v.prop ⟨w, hw⟩).elim
    exact ⟨i, hw⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro u v he
    have h' := hf u
    rw [he] at h'
    exact Subtype.ext (Sum.inl_injective (hm.1.eq_of_adj_right h' (hf v)))
  simpa only [Nat.card_coe_set_eq, Nat.card_fin] using Nat.card_le_card_of_injective f hinj

lemma extendPerfect {M : G.Subgraph} (hm : M.IsMatching) (h : M.vertsᶜ.ncard = d) :
    ∃ N : (pad G d).Subgraph, N.IsPerfectMatching := by
  let f : G →g pad G d := ⟨Sum.inl, fun h => h⟩
  let S := (Sum.inl : V → V ⊕ Fin d) '' M.vertsᶜ
  let T := range (Sum.inr : Fin d → V ⊕ Fin d)
  have hd : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, _, rfl⟩ ⟨i, h'⟩
    cases h'
  have he : Nat.card S = Nat.card T := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, show S = Sum.inl '' M.vertsᶜ from rfl,
      ncard_image_of_injective _ Sum.inl_injective, h, show T = range Sum.inr from rfl,
      ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  obtain ⟨e⟩ := Finite.card_eq.mp he
  have hadj (v : S) : (pad G d).Adj v.val (e v).val := by
    obtain ⟨x, _, hx⟩ := v.prop
    obtain ⟨i, hi⟩ := (e v).prop
    rw [← hx, ← hi]
    trivial
  obtain ⟨P, hp, hmP⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hd e hadj
  have hm' := hm.map f Sum.inl_injective
  have heq : (M.map f).vertsᶜ = S ∪ T := by
    rw [Subgraph.map_verts]
    change ((Sum.inl : V → V ⊕ Fin d) '' M.verts)ᶜ = _
    ext (x | i) <;> simp [S,T]
  refine ⟨M.map f ⊔ P, hm'.sup hmP ?_, ?_⟩
  · rw [hm'.support_eq_verts, hmP.support_eq_verts, hp, ← heq]
    exact disjoint_compl_right
  rw [Subgraph.isSpanning_iff, Subgraph.verts_sup, hp, ← heq, union_compl_self]

lemma matchedVertices {M : G.Subgraph} (hm : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  rw [← M.image_coe_edgeSet_coe,
    ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← M.coe.coe_edgeFinset, ncard_coe_finset, ← M.coe.sum_degrees_eq_twice_card_edges,
    ← Nat.card_coe_set_eq M.verts, Nat.card_eq_fintype_card]
  rw [Finset.sum_const_nat (m := 1), mul_one, Finset.card_univ]
  intro x _
  apply (@SimpleGraph.degree_eq_one_iff_existsUnique_adj _ M.coe x (Subtype.fintype _)).mpr
  obtain ⟨v, hv, hu⟩ := hm x.prop
  exact ⟨⟨v, M.edge_vert hv.symm⟩, hv, fun _ ha => Subtype.ext (hu _ ha)⟩

/-- Every matching leaves at least o(G − S) − |S| vertices exposed. -/
lemma deficiencyLower {M : G.Subgraph} (hm : M.IsMatching) (S : Set V) :
    oddAfter G S ≤ S.ncard + M.vertsᶜ.ncard := by
  have he : Even (Nat.card V + M.vertsᶜ.ncard) := by
    rw [← ncard_add_ncard_compl M.verts, matchedVertices hm, Nat.even_iff]
    omega
  exact (perfectPad _ _ he).mp (extendPerfect hm rfl) S

/-- A maximizing deletion set with nonnegative defect.
The empty set is a competitor, even in odd order. -/
lemma maximizingSet (G : SimpleGraph V) :
    ∃ S : Set V, S.ncard ≤ oddAfter G S ∧
      ∀ T, oddAfter G T ≤ T.ncard + (oddAfter G S - S.ncard) := by
  obtain ⟨S, hs, hmax⟩ := (Set.toFinite {S : Set V | S.ncard ≤ oddAfter G S}).exists_maximalFor
    (fun S => oddAfter G S - S.ncard) _ ⟨∅, by simp⟩
  refine ⟨S, hs, ?_⟩
  intro T
  by_cases h : T.ncard ≤ oddAfter G T
  · have h1 : oddAfter G T - T.ncard ≤ oddAfter G S - S.ncard :=
      le_of_not_gt (fun h' => h'.not_ge (hmax (j := T) h h'.le))
    omega
  omega

lemma defectParity {S : Set V} (h : S.ncard ≤ oddAfter G S) :
    Even (Nat.card V + (oddAfter G S - S.ncard)) := by
  have h1 := oddParity G S
  rw [Nat.odd_iff, Nat.odd_iff] at h1
  have := ncard_add_ncard_compl S
  rw [Nat.even_iff]
  omega

/-- Tutte–Berge with both optimizers. The last identity verifies that
the subtraction in the minimum never truncates. -/
theorem tutteBerge (G : SimpleGraph V) :
    ∃ M : G.Subgraph, ∃ S : Set V, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      2 * M.edgeSet.ncard = Nat.card V + S.ncard - oddAfter G S ∧
      (∀ T, 2 * M.edgeSet.ncard + oddAfter G T ≤ Nat.card V + T.ncard) ∧
      2 * M.edgeSet.ncard + oddAfter G S = Nat.card V + S.ncard := by
  obtain ⟨S, hs, hmax⟩ := maximizingSet G
  obtain ⟨P, hp⟩ := (perfectPad G _ (defectParity hs)).mpr hmax
  have ht := trimMatching hp.1
  have hm := trimUncovered hp
  have hcard {N : G.Subgraph} (hn : N.IsMatching) :
      2 * N.edgeSet.ncard + N.vertsᶜ.ncard = Nat.card V := by
    rw [← matchedVertices hn, ncard_add_ncard_compl]
  have h1 := hcard ht
  have h2 := deficiencyLower ht S
  refine ⟨trim P, S, ht, ?_, by omega, ?_, by omega⟩
  · intro N hn
    have := hcard hn
    have := deficiencyLower hn S
    omega
  intro T
  have := deficiencyLower ht T
  omega

end TutteBerge
end StructuralGraphsAndMatroidFlow

